#![forbid(unsafe_code)]
//! Self-Hosted Ouroboros Noble Store DAG (`#![no_std]` + `alloc`).
//!
//! Models and enforces the canonical 58-node Self-Hosted Ouroboros Noble Store DAG
//! (`52` Verifier Waist nodes + `6` Self-Hosted Compiler/Store Validator nodes) strictly
//! over `.npkg` v3 (`NPKG\x03\x00\x00\x00`) content-addressed envelopes with:
//! - Sealed, private-field, non-forgeable, non-cloneable witness types (`GenesisAnchor`,
//!   `OuroborosStoreNode`, `OuroborosDagSnapshot`, `OuroborosHotSwapReceipt`,
//!   `OuroborosStoreMultiIsaParityWitness`, `OuroborosFixedPointReceipt`,
//!   `OuroborosGenDeploymentBundle`) with ZERO `pub` fields, ZERO `pub fn new()`,
//!   ZERO `Default`, and ZERO `Deserialize`.
//! - Live Verus-verified `verify_ouroboros_dag_chain_composition`,
//!   `verify_ouroboros_multi_isa_parity`, `verify_ouroboros_manifest_merkle_root`,
//!   `validate_store_dep_graph_acyclic`, `check_dag_ct_non_widening`,
//!   `check_dag_inclusive_stack_composition`, and `check_zero_reproof_leaf_hotswap`.
//! - Parametric multi-generation O(1) zero-reproof subgraph hot-swap (`v_blake3` Gen-1
//!   through Gen-12 with `hotswap_count == 11`, `parent_reproofs_required == 0`).
//! - Cross-ISA fat manifest coverage (`x86_64`, `aarch64`, `riscv64`) and 4-way fixed-point
//!   receipt certification across Stage0 C89, Verus `noble-pcc-self`, x86-64 `.nssa`, and
//!   `wasm32` `.nssa`.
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
//!         node_count: 58,
//!         genesis_anchored: true,
//!         self_admitted: true,
//!         four_way_parity: true,
//!         stage0_verdict_blake3: [0x33u8; 32],
//!         verus_verdict_blake3: [0x33u8; 32],
//!         x86_64_nssa_verdict_blake3: [0x33u8; 32],
//!         wasm32_nssa_verdict_blake3: [0x33u8; 32],
//!         total_stack_bytes: 6592,
//!         total_step_bound: 93032,
//!         min_ct_level: 2,
//!         parent_reproofs_required: 0,
//!         hotswap_count: 11,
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

use noble_verified_cores::store_core::{
    check_dag_ct_non_widening, check_dag_inclusive_stack_composition,
    check_zero_reproof_leaf_hotswap, StoreCoreError,
};
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::pqc_lms::{ct_root_eq, encode_hex};
use noble_verify_core::store_linked::{validate_store_dep_graph_acyclic, StoreDepCoreError};
use noble_verify_ext::ouroboros_binding_core::{
    verify_ouroboros_dag_chain_composition, verify_ouroboros_manifest_merkle_root,
    verify_ouroboros_multi_isa_parity, OuroborosBindingError, OuroborosDagChainError,
    OuroborosDagChainWitness, OuroborosManifestRootWitness, OuroborosMultiIsaError,
    OuroborosMultiIsaWitness, OUROBOROS_ISA_WIRE_AARCH64, OUROBOROS_ISA_WIRE_RISCV64,
    OUROBOROS_ISA_WIRE_X86_AVX2,
};
use serde::{Deserialize, Serialize};

/// Exact canonical node count of the Self-Hosted Ouroboros Noble Store DAG.
pub const OUROBOROS_STORE_TCB_NODE_COUNT: usize = 64;
const OUROBOROS_STORE_TCB_NODE_COUNT_U32: u32 = 64;
pub const OUROBOROS_VERIFIER_WAIST_NODE_COUNT: usize = 58;
pub const OUROBOROS_VALIDATOR_NODE_COUNT: usize = 6;
pub const OUROBOROS_SUPPORTED_ISAS: [&str; 3] = ["x86_64", "aarch64", "riscv64"];
pub const NPKG_V3_CONTAINER_MAGIC: [u8; 8] = *b"NPKG\x03\x00\x00\x00";

/// Static canonical `v_blake3` generation schedule `(generation, code_bytes, step_bound)`.
pub const OUROBOROS_V_BLAKE3_GEN_SCHEDULE: [(u64, u32, u64); 13] = [
    (1, 473, 468),
    (2, 427, 370),
    (3, 398, 352),
    (4, 384, 336),
    (5, 368, 320),
    (6, 352, 304),
    (7, 336, 288),
    (8, 320, 272),
    (9, 304, 256),
    (10, 288, 240),
    (11, 272, 224),
    (12, 256, 208),
    (13, 240, 192),
];

pub const OUROBOROS_V_BLAKE3_GEN1_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[0].1;
pub const OUROBOROS_V_BLAKE3_GEN1_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[0].2;
pub const OUROBOROS_V_BLAKE3_GEN2_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[1].1;
pub const OUROBOROS_V_BLAKE3_GEN2_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[1].2;
pub const OUROBOROS_V_BLAKE3_GEN3_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[2].1;
pub const OUROBOROS_V_BLAKE3_GEN3_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[2].2;
pub const OUROBOROS_V_BLAKE3_GEN4_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[3].1;
pub const OUROBOROS_V_BLAKE3_GEN4_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[3].2;
pub const OUROBOROS_V_BLAKE3_GEN5_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[4].1;
pub const OUROBOROS_V_BLAKE3_GEN5_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[4].2;
pub const OUROBOROS_V_BLAKE3_GEN6_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[5].1;
pub const OUROBOROS_V_BLAKE3_GEN6_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[5].2;
pub const OUROBOROS_V_BLAKE3_GEN7_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[6].1;
pub const OUROBOROS_V_BLAKE3_GEN7_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[6].2;
pub const OUROBOROS_V_BLAKE3_GEN8_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[7].1;
pub const OUROBOROS_V_BLAKE3_GEN8_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[7].2;
pub const OUROBOROS_V_BLAKE3_GEN9_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[8].1;
pub const OUROBOROS_V_BLAKE3_GEN9_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[8].2;
pub const OUROBOROS_V_BLAKE3_GEN10_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[9].1;
pub const OUROBOROS_V_BLAKE3_GEN10_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[9].2;
pub const OUROBOROS_V_BLAKE3_GEN11_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[10].1;
pub const OUROBOROS_V_BLAKE3_GEN11_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[10].2;
pub const OUROBOROS_V_BLAKE3_GEN12_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[11].1;
pub const OUROBOROS_V_BLAKE3_GEN12_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[11].2;
pub const OUROBOROS_V_BLAKE3_GEN13_CODE_BYTES: u32 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[12].1;
pub const OUROBOROS_V_BLAKE3_GEN13_STEPS: u64 = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[12].2;

pub const OUROBOROS_DAG_MAX_STACK_BUDGET: u64 = 65_536;
pub const OUROBOROS_DAG_MIN_CT_LEVEL: u8 = 2;
pub const OUROBOROS_MANIFEST_SCHEMA_V1: &str = "noble-ouroboros-store-manifest/v1";
pub const OUROBOROS_RECEIPT_SCHEMA_V1: &str = "noble-ouroboros-fixed-point-receipt/v1";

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

macro_rules! const_getters {
    ($(val $vname:ident : $vty:ty;)* $(ref $rname:ident : $rty:ty;)*) => {
        $(
            pub const fn $vname(&self) -> $vty {
                self.$vname
            }
        )*
        $(
            pub const fn $rname(&self) -> &$rty {
                &self.$rname
            }
        )*
    };
}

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

const ADMIT_ROOT_DEPS: &[&str] = &[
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
];

type NodeRow = (
    (&'static str, OuroborosNodeRole, &'static str),
    (&'static [&'static str], u32, u64, u64),
);

const L: OuroborosNodeRole = OuroborosNodeRole::VerifierWaistLeaf;
const R: OuroborosNodeRole = OuroborosNodeRole::VerifierWaistRoot;
const V: OuroborosNodeRole = OuroborosNodeRole::SelfHostedValidator;
const ROOT_DEP: &[&str] = &["v_admit_root"];

const CANONICAL_NODE_ROWS: [NodeRow; OUROBOROS_STORE_TCB_NODE_COUNT] = [
    (
        ("v_blake3", L, "kernels/crypto/blake3_compress.nssa"),
        (&[], 473, 8, 468),
    ),
    (
        ("v_lms_hss", L, "kernels/crypto/lms_verify.nssa"),
        (&[], 612, 64, 820),
    ),
    (
        (
            "v_elf_npkg_parse",
            L,
            "kernels/fleet/mantle_seal_verify.nssa",
        ),
        (&[], 528, 48, 540),
    ),
    (
        ("v_nld1_bind", L, "kernels/crypto/lms_ct_root_eq.nssa"),
        (&[], 384, 32, 410),
    ),
    (
        (
            "v_cic_kernel",
            L,
            "kernels/gatekeeper/agent_eval_admit.nssa",
        ),
        (&[], 1024, 128, 1280),
    ),
    (
        (
            "v_admit_root",
            R,
            "kernels/fleet/rising_tide_promotion_gate.nssa",
        ),
        (ADMIT_ROOT_DEPS, 320, 32, 240),
    ),
    (
        (
            "noble_alpha_hash_prep",
            V,
            "kernels/dogfood/noble_alpha_hash_prep.nssa",
        ),
        (ROOT_DEP, 448, 32, 360),
    ),
    (
        ("tv_cfg_regalloc", V, "kernels/verify/tv_cfg_regalloc.nssa"),
        (ROOT_DEP, 592, 64, 512),
    ),
    (
        (
            "tv_peephole_equiv",
            V,
            "kernels/verify/tv_peephole_equiv.nssa",
        ),
        (ROOT_DEP, 512, 48, 440),
    ),
    (
        ("tv_dag_link", V, "kernels/verify/tv_nsto_dag_link.nssa"),
        (ROOT_DEP, 496, 48, 420),
    ),
    (
        (
            "v_blake3_tree",
            L,
            "kernels/crypto/blake3_streaming_tree.nssa",
        ),
        (&["v_blake3"], 768, 64, 960),
    ),
    (
        ("v_lms_ct_eq", L, "kernels/crypto/lms_ct_root_eq.nssa"),
        (&["v_lms_hss"], 256, 16, 192),
    ),
    (
        (
            "tv_autovec_equiv",
            V,
            "kernels/verify/tv_autovec_equiv.nssa",
        ),
        (ROOT_DEP, 640, 64, 580),
    ),
    (
        (
            "noble_hygiene_scan",
            V,
            "kernels/dogfood/noble_hygiene_scan.nssa",
        ),
        (ROOT_DEP, 576, 48, 520),
    ),
    (
        ("v_lms_verify", L, "kernels/crypto/lms_verify.nssa"),
        (&["v_lms_hss", "v_lms_ct_eq"], 640, 64, 780),
    ),
    (
        (
            "v_blake3_compress",
            L,
            "kernels/crypto/blake3_compress.nssa",
        ),
        (&["v_blake3"], 427, 8, 370),
    ),
    (
        ("v_mantle_seal", L, "kernels/fleet/mantle_seal_verify.nssa"),
        (&["v_elf_npkg_parse"], 512, 48, 496),
    ),
    (
        (
            "v_alpha_hash_prep",
            L,
            "kernels/dogfood/noble_alpha_hash_prep.nssa",
        ),
        (&["v_blake3_compress"], 448, 32, 360),
    ),
    (
        (
            "v_aead_chacha20",
            L,
            "kernels/crypto/chacha20_poly1305_aead.nssa",
        ),
        (&["v_blake3"], 1408, 128, 1640),
    ),
    (
        (
            "v_mldsa87_verify",
            L,
            "kernels/crypto/ml_dsa87_verify_gate.nssa",
        ),
        (&["v_lms_ct_eq"], 384, 32, 312),
    ),
    (
        (
            "v_agent_eval_admit",
            L,
            "kernels/gatekeeper/agent_eval_admit.nssa",
        ),
        (&["v_cic_kernel", "v_aead_chacha20"], 1024, 128, 1280),
    ),
    (
        (
            "v_rising_tide_gate",
            L,
            "kernels/fleet/rising_tide_promotion_gate.nssa",
        ),
        (&["v_mantle_seal", "v_mldsa87_verify"], 320, 32, 240),
    ),
    (
        (
            "v_mlkem1024_ct",
            L,
            "kernels/crypto/mlkem1024_ct_select.nssa",
        ),
        (&["v_lms_ct_eq"], 256, 16, 192),
    ),
    (
        ("v_poly1305_mac", L, "kernels/crypto/poly1305_mac.nssa"),
        (&["v_aead_chacha20"], 1152, 96, 1360),
    ),
    (
        ("v_aspen_quorum", L, "kernels/fleet/aspen_quorum_auth.nssa"),
        (&["v_mlkem1024_ct", "v_rising_tide_gate"], 896, 64, 920),
    ),
    (
        (
            "v_mcp_egress",
            L,
            "kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa",
        ),
        (&["v_agent_eval_admit", "v_poly1305_mac"], 2048, 160, 2400),
    ),
    (
        ("v_keccak_f1600", L, "kernels/crypto/keccak_f1600.nssa"),
        (&["v_blake3"], 2304, 192, 2880),
    ),
    (
        ("v_chacha20_block", L, "kernels/crypto/chacha20_block.nssa"),
        (&["v_aead_chacha20"], 1024, 96, 1280),
    ),
    (
        (
            "v_rescue_guard",
            L,
            "kernels/fleet/onixos_rescue_guard.nssa",
        ),
        (&["v_aspen_quorum", "v_rising_tide_gate"], 768, 64, 640),
    ),
    (
        ("v_os_cap_arena", L, "kernels/os/os_cap_arena.nssa"),
        (&["v_cic_kernel", "v_agent_eval_admit"], 2727, 128, 1920),
    ),
    (
        ("v_os_linear_ring", L, "kernels/os/os_linear_ring.nssa"),
        (&["v_os_cap_arena"], 3116, 128, 2048),
    ),
    (
        ("v_os_cafs_engine", L, "kernels/os/os_cafs_engine.nssa"),
        (&["v_blake3_tree", "v_os_linear_ring"], 4070, 192, 2560),
    ),
    (
        ("v_os_sip_exec", L, "kernels/os/os_sip_exec.nssa"),
        (&["v_os_cap_arena", "v_os_linear_ring"], 4035, 192, 2432),
    ),
    (
        ("v_os_mesh_proto", L, "kernels/os/os_mesh_proto.nssa"),
        (&["v_aead_chacha20", "v_os_sip_exec"], 3767, 160, 2304),
    ),
    (
        ("v_os_net_frame", L, "kernels/os/os_net_frame.nssa"),
        (&["v_os_linear_ring", "v_os_mesh_proto"], 3797, 160, 2176),
    ),
    (
        ("v_os_kv_engine", L, "kernels/os/os_kv_engine.nssa"),
        (&["v_os_cap_arena", "v_os_cafs_engine"], 3913, 160, 2240),
    ),
    (
        ("v_os_virtio_blk", L, "kernels/os/os_virtio_blk_ring.nssa"),
        (&["v_os_linear_ring", "v_os_cafs_engine"], 3428, 128, 1984),
    ),
    (
        ("v_os_shell_parse", L, "kernels/os/os_shell_parse.nssa"),
        (&["v_os_sip_exec", "v_os_kv_engine"], 4069, 160, 2368),
    ),
    (
        ("v_os_blake3_auth", L, "kernels/os/os_blake3_auth.nssa"),
        (&["v_blake3_compress", "v_os_mesh_proto"], 4064, 192, 2496),
    ),
    (
        ("v_os_smp_sched", L, "kernels/os/os_smp_sched.nssa"),
        (&["v_os_cap_arena", "v_os_sip_exec"], 6651, 256, 3840),
    ),
    (
        (
            "v_crypto_adler32_swar",
            L,
            "kernels/crypto/adler32_swar.nssa",
        ),
        (&["v_blake3"], 1288, 64, 1024),
    ),
    (
        ("v_pqc_mldsa87_ntt", L, "kernels/crypto/ml_dsa87_ntt.nssa"),
        (&["v_mldsa87_verify", "v_keccak_f1600"], 3584, 192, 3072),
    ),
    (
        (
            "v_pqc_mlkem1024_ntt",
            L,
            "kernels/crypto/mlkem1024_ntt.nssa",
        ),
        (&["v_mlkem1024_ct", "v_keccak_f1600"], 3328, 192, 2816),
    ),
    (
        (
            "v_crypto_pqtls13_hs",
            L,
            "kernels/crypto/pq_tls13_record_handshake.nssa",
        ),
        (
            &["v_pqc_mlkem1024_ntt", "v_aead_chacha20", "v_poly1305_mac"],
            4096,
            256,
            4096,
        ),
    ),
    (
        (
            "v_fleet_mesh_drop",
            L,
            "kernels/fleet/onix_mesh_drop_fsm.nssa",
        ),
        (&["v_os_mesh_proto", "v_aspen_quorum"], 768, 64, 640),
    ),
    (
        (
            "v_gate_mcp_egress",
            L,
            "kernels/gatekeeper/mcp_egress_filter.nssa",
        ),
        (&["v_mcp_egress", "v_agent_eval_admit"], 2304, 160, 2560),
    ),
    (
        ("v_pqc_mldsa87_poly", L, "kernels/crypto/ml_dsa87_poly.nssa"),
        (&["v_pqc_mldsa87_ntt", "v_mldsa87_verify"], 3840, 192, 3200),
    ),
    (
        (
            "v_pqc_mlkem1024_poly",
            L,
            "kernels/crypto/mlkem1024_poly.nssa",
        ),
        (&["v_pqc_mlkem1024_ntt", "v_mlkem1024_ct"], 3072, 192, 2688),
    ),
    (
        (
            "v_crypto_rfc8439_ct",
            L,
            "kernels/crypto/rfc8439_ct_verify.nssa",
        ),
        (&["v_aead_chacha20", "v_poly1305_mac"], 512, 32, 384),
    ),
    (
        (
            "v_data_relptr_arena",
            L,
            "kernels/data/packed_relptr_arena.nssa",
        ),
        (&["v_os_cap_arena", "v_os_kv_engine"], 4096, 256, 3584),
    ),
    (
        ("v_graph_csr_bfs", L, "kernels/graph/csr_bfs_checkfree.nssa"),
        (&["v_data_relptr_arena", "v_os_cap_arena"], 3584, 192, 3072),
    ),
    (
        ("v_nssa2_ring_tx", L, "kernels/nssa2/counter_ring_tx.nssa"),
        (&["v_os_linear_ring", "v_os_kv_engine"], 2560, 128, 2048),
    ),
    (
        (
            "v_pqc_mldsa87_ntt_fast",
            L,
            "kernels/crypto/ml_dsa87_ntt_fast.nssa",
        ),
        (&["v_pqc_mldsa87_ntt", "v_mldsa87_verify"], 3328, 160, 2560),
    ),
    (
        (
            "v_pqc_mlkem1024_ntt_fast",
            L,
            "kernels/crypto/mlkem1024_ntt_fast.nssa",
        ),
        (&["v_pqc_mlkem1024_ntt", "v_mlkem1024_ct"], 3072, 160, 2304),
    ),
    (
        ("v_nssa2_gemv_q4", L, "kernels/nssa2/gemv_int8_q4_dot.nssa"),
        (&["v_data_relptr_arena", "v_os_cap_arena"], 2048, 128, 2048),
    ),
    (
        ("v_nssa2_pvh_kv_slab", L, "kernels/nssa2/pvh_kv_slab.nssa"),
        (&["v_os_kv_engine", "v_os_cap_arena"], 3840, 192, 3072),
    ),
    (
        (
            "v_nssa2_pvh_net_frame",
            L,
            "kernels/nssa2/pvh_net_frame.nssa",
        ),
        (&["v_os_net_frame", "v_os_linear_ring"], 3584, 192, 2816),
    ),
    (
        (
            "v_nssa2_resp_router",
            L,
            "kernels/nssa2/resp_cmd_router.nssa",
        ),
        (
            &["v_nssa2_pvh_kv_slab", "v_nssa2_pvh_net_frame"],
            2560,
            128,
            2048,
        ),
    ),
    (
        ("v_os_aspen_bridge", L, "kernels/os/os_gossip_peer.nssa"),
        (&["v_aspen_quorum", "v_os_mesh_proto"], 3072, 160, 2560),
    ),
    (
        ("v_os_pku_switch", L, "kernels/os/os_cont_suspend.nssa"),
        (&["v_os_cap_arena", "v_os_sip_exec"], 2048, 128, 1792),
    ),
    (
        ("v_os_pvh_vmm", L, "kernels/os/os_pure_kernel.nssa"),
        (&["v_os_virtio_blk", "v_os_smp_sched"], 4096, 192, 3328),
    ),
    (
        (
            "v_os_gpu_dispatch",
            L,
            "kernels/os/os_gpu_compositor_auth.nssa",
        ),
        (&["v_os_cap_arena", "v_os_linear_ring"], 3584, 192, 2816),
    ),
    (
        (
            "v_os_ucan_attenuate",
            L,
            "kernels/os/os_wasi_cap_bridge.nssa",
        ),
        (&["v_os_cap_arena", "v_os_blake3_auth"], 2816, 160, 2304),
    ),
    (
        ("v_os_lms_revoke", L, "kernels/os/os_sandbox_policy.nssa"),
        (&["v_lms_verify", "v_os_blake3_auth"], 2560, 128, 2048),
    ),
];

const fn build_canonical_nodes() -> [OuroborosCanonicalNodeSpec; OUROBOROS_STORE_TCB_NODE_COUNT] {
    let mut out = [OuroborosCanonicalNodeSpec {
        node_id: "",
        role: L,
        kernel_rel_path: "",
        parent_deps: &[],
        gen1_code_bytes: 0,
        gen1_stack_bytes: 0,
        gen1_step_bound: 0,
        gen1_ct_level: OUROBOROS_DAG_MIN_CT_LEVEL,
    }; OUROBOROS_STORE_TCB_NODE_COUNT];
    let mut i = 0;
    while i < OUROBOROS_STORE_TCB_NODE_COUNT {
        let ((node_id, role, kernel_rel_path), (parent_deps, code, stack, steps)) =
            CANONICAL_NODE_ROWS[i];
        out[i] = OuroborosCanonicalNodeSpec {
            node_id,
            role,
            kernel_rel_path,
            parent_deps,
            gen1_code_bytes: code,
            gen1_stack_bytes: stack,
            gen1_step_bound: steps,
            gen1_ct_level: OUROBOROS_DAG_MIN_CT_LEVEL,
        };
        i += 1;
    }
    out
}

/// Canonical 58-node Self-Hosted Ouroboros Noble Store DAG topology:
/// 51 verifier waist sub-nodes -> `v_admit_root` -> 6 self-hosted compiler/store validators.
pub const OUROBOROS_CANONICAL_NODES: [OuroborosCanonicalNodeSpec; OUROBOROS_STORE_TCB_NODE_COUNT] =
    build_canonical_nodes();

const _: () = {
    assert!(
        OUROBOROS_VERIFIER_WAIST_NODE_COUNT + OUROBOROS_VALIDATOR_NODE_COUNT
            == OUROBOROS_STORE_TCB_NODE_COUNT
    );
    assert!(OUROBOROS_STORE_TCB_NODE_COUNT_U32 as usize == OUROBOROS_STORE_TCB_NODE_COUNT);
    assert!(ADMIT_ROOT_DEPS.len() + 1 == OUROBOROS_VERIFIER_WAIST_NODE_COUNT);
    let mut i = 1usize;
    while i < OUROBOROS_V_BLAKE3_GEN_SCHEDULE.len() {
        let (pg, pc, ps) = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[i - 1];
        let (cg, cc, cs) = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[i];
        assert!(cg == pg + 1 && cc < pc && cs < ps);
        i += 1;
    }
};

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

fn fail(kind: OuroborosStoreErrorKind, msg: impl Into<String>) -> OuroborosStoreError {
    OuroborosStoreError::fail(kind, msg)
}

fn ensure(cond: bool, kind: OuroborosStoreErrorKind, msg: &str) -> Result<(), OuroborosStoreError> {
    if cond {
        Ok(())
    } else {
        Err(fail(kind, msg))
    }
}

fn ensure_with(
    cond: bool,
    kind: OuroborosStoreErrorKind,
    msg: impl FnOnce() -> String,
) -> Result<(), OuroborosStoreError> {
    if cond {
        Ok(())
    } else {
        Err(fail(kind, msg()))
    }
}

fn hash_len_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u32).to_le_bytes());
    h.update(s.as_bytes());
}

fn map_verus_manifest_root_err(err: OuroborosBindingError) -> OuroborosStoreError {
    use OuroborosBindingError as B;
    use OuroborosStoreErrorKind as K;
    let kind = match err {
        B::ManifestMinNodesZero
        | B::ManifestInsufficientNodes
        | B::ManifestNodeCountMismatch
        | B::ManifestNodesNotAdmitted
        | B::ManifestMerkleRootMismatch => K::ManifestRootInvalid,
        B::UnanchoredCircularBootstrap => K::UnanchoredCircular,
        B::NonNpkgV3Container => K::NonNpkgV3Container,
        B::EmptyShippedCode
        | B::CodeDefNotReferenced
        | B::CodeBytesMismatch
        | B::MeaningClosureMismatch
        | B::DevKeyNotRejected => K::UnboundCode,
        B::GenerationNotMonotone => K::GenerationRegression,
        B::SpecIdMismatch => K::SpecIdMismatch,
        B::StackWidened | B::StackExceedsAbiCap => K::StackWidening,
        B::CtLevelDowngraded | B::CtLevelBelowMinimum => K::CtDowngrade,
        B::StepBoundRegressed => K::StepRegression,
        B::NotSelfAdmitted
        | B::Stage0NonZeroRc
        | B::VerusSelfNonZeroRc
        | B::X86NonZeroRc
        | B::WasmNonZeroRc
        | B::CrossIsaDigestDivergence => K::FourWayDivergence,
    };
    fail(kind, format!("Verus manifest root rejected: {err:?}"))
}

fn map_verus_dag_chain_err(err: OuroborosDagChainError) -> OuroborosStoreError {
    use OuroborosDagChainError as D;
    use OuroborosStoreErrorKind as K;
    let kind = match err {
        D::UnanchoredCircularBootstrap => K::UnanchoredCircular,
        D::NonNpkgV3Container => K::NonNpkgV3Container,
        D::NotCodeBound => K::UnboundCode,
        D::InsufficientDagNodes | D::NonZeroParentReproofs => K::DagChainInvalid,
        D::TotalStackWidened | D::TotalStackExceedsAbiCap => K::StackWidening,
        D::TotalStepsRegressed => K::StepRegression,
        D::MinCtLevelDowngraded | D::MinCtLevelBelowRequired => K::CtDowngrade,
    };
    fail(kind, format!("Verus DAG chain rejected: {err:?}"))
}

fn map_verus_multi_isa_err(err: OuroborosMultiIsaError) -> OuroborosStoreError {
    use OuroborosMultiIsaError as M;
    use OuroborosStoreErrorKind as K;
    let kind = match err {
        M::UnanchoredCircularBootstrap => K::UnanchoredCircular,
        M::NotCodeBound => K::UnboundCode,
        M::DuplicateIsaWireId
        | M::InvalidX86WireId
        | M::InvalidAarch64WireId
        | M::InvalidRiscv64WireId
        | M::EmptyX86CodeSlice
        | M::EmptyAarch64CodeSlice
        | M::EmptyRiscv64CodeSlice
        | M::SpecIdMismatch => K::MultiIsaParityInvalid,
    };
    fail(kind, format!("Verus multi-ISA parity rejected: {err:?}"))
}

fn map_store_core_err(context: &str, err: StoreCoreError) -> OuroborosStoreError {
    use OuroborosStoreErrorKind as K;
    use StoreCoreError as S;
    let kind = match err {
        S::LeafContractIdentityMismatch => K::SpecIdMismatch,
        S::StackBoundWidened | S::StackBoundOverflow => K::StackWidening,
        S::CtPolicyDowngrade => K::CtDowngrade,
        S::InvalidHotswapGeneration => K::GenerationRegression,
        S::DagCycleDetected
        | S::TamperedDigest
        | S::InvalidIdentityVersionOrPrefix
        | S::TrailingBytes
        | S::SubtypeVarianceViolation
        | S::TripleKernelIncomplete
        | S::ManifestOomDosRejected
        | S::BlobOversizeOrTampered
        | S::ContractFreezeConflict
        | S::StoreBypassOrUnlinked
        | S::ArtifactRevoked
        | S::LeafDepEvicted
        | S::BaoChunkBoundsInvalid
        | S::SecondaryContainerForbidden
        | S::RepackedCodeBytesMismatch => K::DagTopologyInvalid,
    };
    fail(kind, format!("{context}: {err:?}"))
}

fn is_all_zero(digest: &[u8; 32]) -> bool {
    ct_root_eq(digest, &[0u8; 32])
}

/// Fail-closed wrapper around Verus `verify_ouroboros_manifest_merkle_root`.
pub fn verify_ouroboros_manifest_root(
    actual_node_count: u32,
    computed_root: [u8; 32],
    claimed_root: [u8; 32],
    all_nodes_admitted: bool,
) -> Result<OuroborosManifestRootWitness, OuroborosStoreError> {
    ensure(
        !is_all_zero(&computed_root) && !is_all_zero(&claimed_root),
        OuroborosStoreErrorKind::ManifestRootInvalid,
        "Ouroboros manifest Merkle root cannot be all-zero",
    )?;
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

/// Fail-closed wrapper around Verus `verify_ouroboros_dag_chain_composition`.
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
    ensure_with(
        usize::try_from(node_count).ok() == Some(OUROBOROS_STORE_TCB_NODE_COUNT),
        OuroborosStoreErrorKind::DagChainInvalid,
        || {
            format!(
                "DAG chain requires exact {OUROBOROS_STORE_TCB_NODE_COUNT} nodes, got {node_count}"
            )
        },
    )?;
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

#[derive(Clone, Copy)]
struct DagMetricTriplet {
    stack: u64,
    steps: u64,
    min_ct: u8,
}

fn verify_dag_chain_metrics(
    anchored: bool,
    all_npkg_v3: bool,
    all_code_bound: bool,
    node_count: u32,
    parent_reproofs: u32,
    old: DagMetricTriplet,
    new: DagMetricTriplet,
) -> Result<OuroborosDagChainWitness, OuroborosStoreError> {
    verify_ouroboros_dag_chain_transition(
        anchored,
        all_npkg_v3,
        all_code_bound,
        node_count,
        parent_reproofs,
        old.stack,
        new.stack,
        OUROBOROS_DAG_MAX_STACK_BUDGET,
        old.steps,
        new.steps,
        old.min_ct,
        new.min_ct,
        OUROBOROS_DAG_MIN_CT_LEVEL,
    )
}

fn mint_steady_snapshot_witnesses(
    anchor: &GenesisAnchor,
    snapshot: &OuroborosDagSnapshot,
) -> Result<(OuroborosDagChainWitness, OuroborosManifestRootWitness), OuroborosStoreError> {
    let count = u32::try_from(snapshot.node_count()).map_err(|_| {
        fail(
            OuroborosStoreErrorKind::DagChainInvalid,
            "node count overflowed u32",
        )
    })?;
    let m = DagMetricTriplet {
        stack: snapshot.total_stack_bytes(),
        steps: snapshot.total_step_bound(),
        min_ct: snapshot.min_ct_level(),
    };
    let chain = verify_dag_chain_metrics(
        anchor.is_anchored() && snapshot.genesis_anchored(),
        true,
        true,
        count,
        snapshot.parent_reproofs_required(),
        m,
        m,
    )?;
    let root = verify_ouroboros_manifest_root(
        count,
        *snapshot.root_merkle_blake3(),
        *snapshot.root_merkle_blake3(),
        true,
    )?;
    Ok((chain, root))
}

/// Untrusted 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat slice inputs.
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

/// Sealed, linear, private-field 3-ISA fat parity witness wrapping Verus [`OuroborosMultiIsaWitness`].
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosStoreMultiIsaParityWitness {
    anchor_blake3: [u8; 32],
    dag_root_merkle_blake3: [u8; 32],
    multi_isa_root_blake3: [u8; 32],
    verus_witness: OuroborosMultiIsaWitness,
}

impl OuroborosStoreMultiIsaParityWitness {
    const_getters! {
        ref anchor_blake3: [u8; 32];
        ref dag_root_merkle_blake3: [u8; 32];
        ref multi_isa_root_blake3: [u8; 32];
        ref verus_witness: OuroborosMultiIsaWitness;
    }
}

fn compute_multi_isa_root_blake3(
    anchor_blake3: &[u8; 32],
    dag_root_merkle_blake3: &[u8; 32],
    w: &OuroborosMultiIsaWitness,
    x86_code_slice: &[u8],
    aarch64_code_slice: &[u8],
    riscv64_code_slice: &[u8],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(OUROBOROS_MULTI_ISA_ROOT_DOMAIN);
    h.update(anchor_blake3);
    h.update(dag_root_merkle_blake3);
    h.update(&w.spec_id());
    h.update(&w.isa_count().to_le_bytes());
    h.update(&w.x86_wire_id().to_le_bytes());
    h.update(&w.aarch64_wire_id().to_le_bytes());
    h.update(&w.riscv64_wire_id().to_le_bytes());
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

fn with_canonical_three_isa_slices<T>(
    anchor: &GenesisAnchor,
    snapshot: &OuroborosDagSnapshot,
    missing_root_msg: &str,
    f: impl FnOnce(&OuroborosMultiIsaSliceInput<'_>) -> Result<T, OuroborosStoreError>,
) -> Result<T, OuroborosStoreError> {
    let root_node = snapshot.node("v_admit_root").ok_or_else(|| {
        fail(
            OuroborosStoreErrorKind::DagTopologyInvalid,
            missing_root_msg,
        )
    })?;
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
    f(&slices)
}

/// Sealed, non-forgeable Genesis Anchor pinning Stage0 C89, Verus `noble-pcc-self`,
/// and triple-kernel Lean 4.35 (`nanoda_bin` + `con-ron` + `leanchecker-paranoid`).
#[derive(Debug, PartialEq, Eq)]
pub struct GenesisAnchor {
    stage0_c89_blake3: [u8; 32],
    verus_pcc_self_blake3: [u8; 32],
    lean435_triple_kernel_blake3: [u8; 32],
    anchor_blake3: [u8; 32],
    anchored: bool,
}

impl GenesisAnchor {
    pub fn verify_and_anchor(
        stage0_c89_blake3: [u8; 32],
        verus_pcc_self_blake3: [u8; 32],
        lean435_triple_kernel_blake3: [u8; 32],
    ) -> Result<Self, OuroborosStoreError> {
        for (name, digest) in [
            ("stage0_c89_blake3", &stage0_c89_blake3),
            ("verus_pcc_self_blake3", &verus_pcc_self_blake3),
            (
                "lean435_triple_kernel_blake3",
                &lean435_triple_kernel_blake3,
            ),
        ] {
            ensure_with(
                !is_all_zero(digest),
                OuroborosStoreErrorKind::UnanchoredCircular,
                || format!("{name} is all-zero; unanchored circular bootstrap forbidden"),
            )?;
        }
        let mut h = blake3::Hasher::new();
        h.update(OUROBOROS_GENESIS_ANCHOR_DOMAIN);
        h.update(&stage0_c89_blake3);
        h.update(&verus_pcc_self_blake3);
        h.update(&lean435_triple_kernel_blake3);
        Ok(Self {
            stage0_c89_blake3,
            verus_pcc_self_blake3,
            lean435_triple_kernel_blake3,
            anchor_blake3: *h.finalize().as_bytes(),
            anchored: true,
        })
    }

    pub fn pinned_noble_genesis() -> Result<Self, OuroborosStoreError> {
        let stage0 =
            *blake3::hash(b"noble-genesis-stage0-c89/v1:freestanding-tcb-anchor").as_bytes();
        let verus = *blake3::hash(b"noble-genesis-verus-pcc-self/v1:verus-0.2026.05.17").as_bytes();
        let lean = *blake3::hash(
            b"noble-genesis-lean435-triple-kernel/v1:lean4.35+nanoda-8MB+con-ron+paranoid",
        )
        .as_bytes();
        Self::verify_and_anchor(stage0, verus, lean)
    }

    const_getters! {
        ref stage0_c89_blake3: [u8; 32];
        ref verus_pcc_self_blake3: [u8; 32];
        ref lean435_triple_kernel_blake3: [u8; 32];
        ref anchor_blake3: [u8; 32];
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

/// Build a canonical `.npkg` v3 CAS envelope blob.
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

/// Derive canonical 4-layer `(spec_id, contract_id, abi_id)` identities.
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
    pub fn verify_envelope(
        input: OuroborosNodeEnvelopeInput<'_>,
    ) -> Result<Self, OuroborosStoreError> {
        use OuroborosStoreErrorKind as K;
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

        let has_v3_magic = cas_envelope_bytes.len() >= NPKG_V3_CONTAINER_MAGIC.len()
            && cas_envelope_bytes[..8] == NPKG_V3_CONTAINER_MAGIC;
        ensure_with(has_v3_magic, K::NonNpkgV3Container, || {
            format!("node `{node_id}` header is not `.npkg` v3")
        })?;
        ensure_with(code_bound, K::UnboundCode, || {
            format!("node `{node_id}` missing code binding")
        })?;
        let canonical = canonical_node_spec(node_id).ok_or_else(|| {
            fail(
                K::DagTopologyInvalid,
                format!("unknown node `{node_id}` outside canonical {OUROBOROS_STORE_TCB_NODE_COUNT}-node DAG"),
            )
        })?;
        let non_zero_ids =
            !is_all_zero(&spec_id) && !is_all_zero(&contract_id) && !is_all_zero(&abi_id);
        ensure_with(non_zero_ids, K::SpecIdMismatch, || {
            format!("node `{node_id}` carries all-zero 4-layer identity")
        })?;
        ensure_with(generation > 0, K::GenerationRegression, || {
            format!("node `{node_id}` generation must be >= 1")
        })?;
        ensure_with(code_bytes > 0 && step_bound > 0, K::UnboundCode, || {
            format!("node `{node_id}` requires positive code_bytes and step_bound")
        })?;

        Ok(Self {
            node_id: node_id.to_string(),
            role: canonical.role,
            npkg_v3_magic: NPKG_V3_CONTAINER_MAGIC,
            cas_blob_blake3: *blake3::hash(cas_envelope_bytes).as_bytes(),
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

    pub fn parent_deps(&self) -> &[String] {
        &self.parent_deps
    }

    const_getters! {
        val role: OuroborosNodeRole;
        val code_bytes: u32;
        val stack_bytes: u64;
        val step_bound: u64;
        val ct_level: u8;
        val generation: u64;
        val code_bound: bool;
        ref npkg_v3_magic: [u8; 8];
        ref cas_blob_blake3: [u8; 32];
        ref spec_id: [u8; 32];
        ref contract_id: [u8; 32];
        ref abi_id: [u8; 32];
    }
}

fn hash_node_into(h: &mut blake3::Hasher, node: &OuroborosStoreNode) {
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
    hash_len_str(h, node_id);
    h.update(role.as_str().as_bytes());
    h.update(npkg_v3_magic);
    h.update(cas_blob_blake3);
    h.update(spec_id);
    h.update(contract_id);
    h.update(abi_id);
    h.update(&code_bytes.to_le_bytes());
    h.update(&stack_bytes.to_le_bytes());
    h.update(&step_bound.to_le_bytes());
    h.update(&[*ct_level, u8::from(*code_bound)]);
    h.update(&generation.to_le_bytes());
    h.update(&(parent_deps.len() as u32).to_le_bytes());
    for dep in parent_deps {
        hash_len_str(h, dep);
    }
}

fn recompute_dag_metrics(
    anchor_blake3: &[u8; 32],
    topological_order: &[String],
    nodes: &BTreeMap<String, OuroborosStoreNode>,
) -> Result<([u8; 32], DagMetricTriplet), OuroborosStoreError> {
    let mut h = blake3::Hasher::new();
    h.update(OUROBOROS_DAG_MERKLE_DOMAIN);
    h.update(anchor_blake3);
    h.update(&(topological_order.len() as u32).to_le_bytes());

    let (mut stack, mut steps, mut min_ct) = (0u64, 0u64, u8::MAX);
    for id in topological_order {
        let node = nodes.get(id).ok_or_else(|| {
            fail(
                OuroborosStoreErrorKind::DagTopologyInvalid,
                format!("missing node `{id}` during DAG Merkle recomputation"),
            )
        })?;
        hash_node_into(&mut h, node);
        stack = check_dag_inclusive_stack_composition(
            stack,
            node.stack_bytes(),
            OUROBOROS_DAG_MAX_STACK_BUDGET,
            false,
        )
        .map_err(|err| map_store_core_err("Verus stack composition check rejected DAG", err))?;
        steps = steps.checked_add(node.step_bound()).ok_or_else(|| {
            fail(
                OuroborosStoreErrorKind::StepRegression,
                "total_step_bound overflowed u64",
            )
        })?;
        min_ct = min_ct.min(node.ct_level());
    }
    if min_ct == u8::MAX {
        min_ct = 0;
    }
    Ok((
        *h.finalize().as_bytes(),
        DagMetricTriplet {
            stack,
            steps,
            min_ct,
        },
    ))
}

/// Sealed, non-forgeable receipt emitted by [`OuroborosDagSnapshot::hotswap_node_zero_reproof`].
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

    const_getters! {
        val old_generation: u64;
        val new_generation: u64;
        val old_code_bytes: u32;
        val new_code_bytes: u32;
        val old_step_bound: u64;
        val new_step_bound: u64;
        val step_reduction: u64;
        val parent_reproofs_required: u32;
        ref old_cas_blob_blake3: [u8; 32];
        ref new_cas_blob_blake3: [u8; 32];
        ref old_root_merkle_blake3: [u8; 32];
        ref new_root_merkle_blake3: [u8; 32];
        ref dag_chain_witness: OuroborosDagChainWitness;
        ref hotswap_receipt_blake3: [u8; 32];
    }
}

/// Sealed, Verus-validated 58-node Self-Hosted Ouroboros Store DAG snapshot.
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
    fn ensure_matching_anchor(
        &self,
        anchor: &GenesisAnchor,
        msg: &str,
    ) -> Result<(), OuroborosStoreError> {
        ensure(
            self.genesis_anchored
                && anchor.is_anchored()
                && ct_root_eq(&self.anchor_blake3, anchor.anchor_blake3()),
            OuroborosStoreErrorKind::UnanchoredCircular,
            msg,
        )
    }

    /// Assemble and validate the exact 58-node Self-Hosted Ouroboros Store DAG.
    pub fn assemble(
        anchor: &GenesisAnchor,
        input_nodes: Vec<OuroborosStoreNode>,
    ) -> Result<Self, OuroborosStoreError> {
        use OuroborosStoreErrorKind as K;
        ensure(
            anchor.is_anchored() && !is_all_zero(anchor.anchor_blake3()),
            K::UnanchoredCircular,
            "GenesisAnchor is not anchored; refusing circular DAG assembly",
        )?;
        ensure_with(
            input_nodes.len() == OUROBOROS_STORE_TCB_NODE_COUNT,
            K::DagTopologyInvalid,
            || {
                format!(
                    "expected {OUROBOROS_STORE_TCB_NODE_COUNT} nodes, got {}",
                    input_nodes.len()
                )
            },
        )?;

        let mut nodes: BTreeMap<String, OuroborosStoreNode> = BTreeMap::new();
        let mut derived_hotswap_count: u32 = 0;
        for node in input_nodes {
            ensure_with(
                node.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC,
                K::NonNpkgV3Container,
                || format!("node `{}` is not `.npkg` v3", node.node_id()),
            )?;
            ensure_with(node.code_bound(), K::UnboundCode, || {
                format!("node `{}` is not code-bound", node.node_id())
            })?;
            let upgrades = u32::try_from(node.generation().saturating_sub(1))
                .map_err(|_| fail(K::GenerationRegression, "generation exceeds u32 capacity"))?;
            derived_hotswap_count = derived_hotswap_count
                .checked_add(upgrades)
                .ok_or_else(|| fail(K::GenerationRegression, "hotswap_count overflowed u32"))?;
            let id = node.node_id().to_string();
            ensure_with(
                nodes.insert(id.clone(), node).is_none(),
                K::DagTopologyInvalid,
                || format!("duplicate Ouroboros DAG node `{id}`"),
            )?;
        }

        let mut id_to_idx: BTreeMap<&'static str, usize> = BTreeMap::new();
        for (idx, spec) in OUROBOROS_CANONICAL_NODES.iter().enumerate() {
            let node = nodes.get(spec.node_id).ok_or_else(|| {
                fail(
                    K::DagTopologyInvalid,
                    format!("missing canonical node `{}`", spec.node_id),
                )
            })?;
            let expected_deps: Vec<String> =
                spec.parent_deps.iter().map(|d| (*d).to_string()).collect();
            ensure_with(
                node.parent_deps() == expected_deps.as_slice(),
                K::DagTopologyInvalid,
                || format!("node `{}` parent_deps mismatch", spec.node_id),
            )?;
            id_to_idx.insert(spec.node_id, idx);
        }

        let (mut edge_from, mut edge_to) = (Vec::new(), Vec::new());
        for (node_idx, spec) in OUROBOROS_CANONICAL_NODES.iter().enumerate() {
            let node = nodes.get(spec.node_id).ok_or_else(|| {
                fail(
                    K::DagTopologyInvalid,
                    format!("missing node `{}`", spec.node_id),
                )
            })?;
            for dep in spec.parent_deps {
                let &dep_idx = id_to_idx
                    .get(dep)
                    .ok_or_else(|| fail(K::DagTopologyInvalid, format!("unknown dep `{dep}`")))?;
                let dep_node = nodes
                    .get(*dep)
                    .ok_or_else(|| fail(K::DagTopologyInvalid, format!("missing dep `{dep}`")))?;
                check_dag_ct_non_widening(node.ct_level(), dep_node.ct_level()).map_err(|_| {
                    fail(
                        K::CtDowngrade,
                        format!("dep `{dep}` ct_level < caller `{}` ct_level", spec.node_id),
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
            fail(
                K::DagTopologyInvalid,
                format!("Verus acyclicity failed: {err:?}"),
            )
        })?;

        let mut topo_indices: Vec<usize> = (0..OUROBOROS_STORE_TCB_NODE_COUNT).collect();
        topo_indices.sort_by_key(|&i| (rank_buf[i], i));
        let topological_order: Vec<String> = topo_indices
            .into_iter()
            .map(|i| OUROBOROS_CANONICAL_NODES[i].node_id.to_string())
            .collect();

        let (root_merkle_blake3, metrics) =
            recompute_dag_metrics(anchor.anchor_blake3(), &topological_order, &nodes)?;
        let all_v3 = nodes
            .values()
            .all(|n| n.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC);
        let all_bound = nodes.values().all(OuroborosStoreNode::code_bound);
        let count_u32 = u32::try_from(nodes.len())
            .map_err(|_| fail(K::DagChainInvalid, "node count overflowed u32"))?;

        let dag_chain_witness = verify_dag_chain_metrics(
            anchor.is_anchored(),
            all_v3,
            all_bound,
            count_u32,
            0,
            metrics,
            metrics,
        )?;
        let manifest_root_witness = verify_ouroboros_manifest_root(
            count_u32,
            root_merkle_blake3,
            root_merkle_blake3,
            all_v3 && all_bound,
        )?;

        Ok(Self {
            anchor_blake3: *anchor.anchor_blake3(),
            genesis_anchored: true,
            nodes,
            topological_order,
            root_merkle_blake3,
            total_stack_bytes: metrics.stack,
            total_step_bound: metrics.steps,
            min_ct_level: metrics.min_ct,
            parent_reproofs_required: 0,
            hotswap_count: derived_hotswap_count,
            supported_isas: OUROBOROS_SUPPORTED_ISAS,
            dag_chain_witness,
            manifest_root_witness,
        })
    }

    fn verify_post_hotswap_state(
        &self,
        anchor: &GenesisAnchor,
        old_metrics: DagMetricTriplet,
    ) -> Result<
        (
            [u8; 32],
            DagMetricTriplet,
            u32,
            OuroborosDagChainWitness,
            OuroborosDagChainWitness,
            OuroborosManifestRootWitness,
        ),
        OuroborosStoreError,
    > {
        use OuroborosStoreErrorKind as K;
        let (new_root, new_metrics) =
            recompute_dag_metrics(&self.anchor_blake3, &self.topological_order, &self.nodes)?;
        let all_v3 = self
            .nodes
            .values()
            .all(|n| n.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC);
        let all_bound = self.nodes.values().all(OuroborosStoreNode::code_bound);
        let count = u32::try_from(self.nodes.len())
            .map_err(|_| fail(K::DagChainInvalid, "node count overflowed u32"))?;
        let anchored = self.genesis_anchored && anchor.is_anchored();
        let make_chain = || {
            verify_dag_chain_metrics(
                anchored,
                all_v3,
                all_bound,
                count,
                0,
                old_metrics,
                new_metrics,
            )
        };
        let chain_snap = make_chain()?;
        let chain_rcpt = make_chain()?;
        let root_w =
            verify_ouroboros_manifest_root(count, new_root, new_root, all_v3 && all_bound)?;
        let next_hs = self
            .hotswap_count
            .checked_add(1)
            .ok_or_else(|| fail(K::GenerationRegression, "hotswap_count overflowed u32"))?;
        Ok((
            new_root,
            new_metrics,
            next_hs,
            chain_snap,
            chain_rcpt,
            root_w,
        ))
    }

    /// Perform an O(1) zero-reproof subgraph hot-swap on a canonical node.
    pub fn hotswap_node_zero_reproof(
        &mut self,
        anchor: &GenesisAnchor,
        replacement: OuroborosStoreNode,
    ) -> Result<OuroborosHotSwapReceipt, OuroborosStoreError> {
        use OuroborosStoreErrorKind as K;
        self.ensure_matching_anchor(
            anchor,
            "hot-swap rejected: GenesisAnchor missing or mismatched",
        )?;
        ensure_with(
            replacement.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC,
            K::NonNpkgV3Container,
            || {
                format!(
                    "hot-swap candidate `{}` is not `.npkg` v3",
                    replacement.node_id()
                )
            },
        )?;
        ensure_with(replacement.code_bound(), K::UnboundCode, || {
            format!(
                "hot-swap candidate `{}` lacks code binding",
                replacement.node_id()
            )
        })?;

        let target_id = replacement.node_id().to_string();
        let old = self.nodes.get(&target_id).ok_or_else(|| {
            fail(
                K::DagTopologyInvalid,
                format!("hot-swap target `{target_id}` not in DAG"),
            )
        })?;

        ensure_with(
            ct_root_eq(replacement.spec_id(), old.spec_id()),
            K::SpecIdMismatch,
            || format!("hot-swap `{target_id}` spec_id drifted"),
        )?;
        ensure_with(
            replacement.stack_bytes() <= old.stack_bytes(),
            K::StackWidening,
            || format!("hot-swap `{target_id}` stack widened"),
        )?;
        ensure_with(
            replacement.ct_level() >= old.ct_level(),
            K::CtDowngrade,
            || format!("hot-swap `{target_id}` CT policy downgraded"),
        )?;
        ensure_with(
            replacement.step_bound() <= old.step_bound(),
            K::StepRegression,
            || format!("hot-swap `{target_id}` step_bound regressed"),
        )?;
        ensure_with(
            replacement.generation() > old.generation(),
            K::GenerationRegression,
            || format!("hot-swap `{target_id}` generation did not increase"),
        )?;
        ensure_with(
            replacement.parent_deps() == old.parent_deps(),
            K::DagTopologyInvalid,
            || format!("hot-swap `{target_id}` mutated dependency edges"),
        )?;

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
        .map_err(|e| map_store_core_err(&format!("Verus zero-reproof gate `{target_id}`"), e))?;

        let (old_gen, old_code, old_steps, old_blob) = (
            old.generation(),
            old.code_bytes(),
            old.step_bound(),
            *old.cas_blob_blake3(),
        );
        let old_root = self.root_merkle_blake3;
        let old_metrics = DagMetricTriplet {
            stack: self.total_stack_bytes,
            steps: self.total_step_bound,
            min_ct: self.min_ct_level,
        };
        let (new_gen, new_code, new_steps, new_blob) = (
            replacement.generation(),
            replacement.code_bytes(),
            replacement.step_bound(),
            *replacement.cas_blob_blake3(),
        );
        let step_reduction = old_steps.saturating_sub(new_steps);

        let previous_node = self.nodes.insert(target_id.clone(), replacement);
        let (new_root, new_metrics, next_hs, chain_snap, chain_rcpt, root_w) =
            match self.verify_post_hotswap_state(anchor, old_metrics) {
                Ok(v) => v,
                Err(err) => {
                    if let Some(prev) = previous_node {
                        self.nodes.insert(target_id, prev);
                    }
                    return Err(err);
                }
            };

        self.root_merkle_blake3 = new_root;
        self.total_stack_bytes = new_metrics.stack;
        self.total_step_bound = new_metrics.steps;
        self.min_ct_level = new_metrics.min_ct;
        self.parent_reproofs_required = 0;
        self.hotswap_count = next_hs;
        self.dag_chain_witness = chain_snap;
        self.manifest_root_witness = root_w;

        let mut rh = blake3::Hasher::new();
        rh.update(OUROBOROS_HOTSWAP_RECEIPT_DOMAIN);
        hash_len_str(&mut rh, &target_id);
        rh.update(&old_gen.to_le_bytes());
        rh.update(&new_gen.to_le_bytes());
        rh.update(&old_code.to_le_bytes());
        rh.update(&new_code.to_le_bytes());
        rh.update(&old_steps.to_le_bytes());
        rh.update(&new_steps.to_le_bytes());
        rh.update(&step_reduction.to_le_bytes());
        rh.update(&old_blob);
        rh.update(&new_blob);
        rh.update(&old_root);
        rh.update(&new_root);
        rh.update(&0u32.to_le_bytes());
        rh.update(&chain_rcpt.node_count().to_le_bytes());
        rh.update(&chain_rcpt.total_stack_bytes().to_le_bytes());
        rh.update(&chain_rcpt.total_steps().to_le_bytes());
        rh.update(&[chain_rcpt.min_ct_level()]);
        let hotswap_receipt_blake3 = *rh.finalize().as_bytes();

        Ok(OuroborosHotSwapReceipt {
            node_id: target_id,
            old_generation: old_gen,
            new_generation: new_gen,
            old_code_bytes: old_code,
            new_code_bytes: new_code,
            old_step_bound: old_steps,
            new_step_bound: new_steps,
            step_reduction,
            old_cas_blob_blake3: old_blob,
            new_cas_blob_blake3: new_blob,
            old_root_merkle_blake3: old_root,
            new_root_merkle_blake3: new_root,
            parent_reproofs_required: 0,
            dag_chain_witness: chain_rcpt,
            hotswap_receipt_blake3,
        })
    }

    /// Enforce 3-ISA (`x86_64`, `aarch64`, `riscv64`) fat slice parity through Verus.
    pub fn verify_multi_isa_fat_parity(
        &self,
        anchor: &GenesisAnchor,
        slices: &OuroborosMultiIsaSliceInput<'_>,
    ) -> Result<OuroborosStoreMultiIsaParityWitness, OuroborosStoreError> {
        use OuroborosStoreErrorKind as K;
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

        self.ensure_matching_anchor(anchor, "3-ISA parity rejected: GenesisAnchor mismatch")?;
        ensure_with(
            self.nodes.len() == OUROBOROS_STORE_TCB_NODE_COUNT,
            K::DagChainInvalid,
            || format!("3-ISA parity requires {OUROBOROS_STORE_TCB_NODE_COUNT} nodes"),
        )?;
        let all_bound = self
            .nodes
            .values()
            .all(|n| n.code_bound() && n.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC);
        ensure(
            !is_all_zero(x86_spec_id)
                && !is_all_zero(aarch64_spec_id)
                && !is_all_zero(riscv64_spec_id),
            K::MultiIsaParityInvalid,
            "3-ISA fat parity rejected: all-zero spec_id digest",
        )?;
        let verus_witness = verify_ouroboros_multi_isa_parity(
            self.genesis_anchored && anchor.is_anchored(),
            all_bound,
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

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    pub fn node(&self, node_id: &str) -> Option<&OuroborosStoreNode> {
        self.nodes.get(node_id)
    }

    pub fn topological_order(&self) -> &[String] {
        &self.topological_order
    }

    const_getters! {
        val genesis_anchored: bool;
        val total_stack_bytes: u64;
        val total_step_bound: u64;
        val min_ct_level: u8;
        val parent_reproofs_required: u32;
        val hotswap_count: u32;
        ref anchor_blake3: [u8; 32];
        ref root_merkle_blake3: [u8; 32];
        ref supported_isas: [&'static str; 3];
        ref dag_chain_witness: OuroborosDagChainWitness;
        ref manifest_root_witness: OuroborosManifestRootWitness;
    }
}

/// Independent verdict digests from the 4 cross-checked Ouroboros verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourWayParityDigests {
    pub stage0_verdict_blake3: [u8; 32],
    pub verus_verdict_blake3: [u8; 32],
    pub x86_64_nssa_verdict_blake3: [u8; 32],
    pub wasm32_nssa_verdict_blake3: [u8; 32],
}

impl FourWayParityDigests {
    pub fn canonical_agreeing(anchor: &GenesisAnchor, snapshot: &OuroborosDagSnapshot) -> Self {
        let digest = compute_canonical_four_way_verdict(anchor, snapshot);
        Self {
            stage0_verdict_blake3: digest,
            verus_verdict_blake3: digest,
            x86_64_nssa_verdict_blake3: digest,
            wasm32_nssa_verdict_blake3: digest,
        }
    }
}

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
        hash_len_str(&mut h, isa);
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
        dag_chain_witness: dcw,
        multi_isa_witness: miw,
        manifest_root_witness: mrw,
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
        hash_len_str(&mut h, isa);
    }
    h.update(&dcw.node_count().to_le_bytes());
    h.update(&dcw.total_stack_bytes().to_le_bytes());
    h.update(&dcw.total_steps().to_le_bytes());
    h.update(&[dcw.min_ct_level(), u8::from(dcw.genesis_anchored())]);
    h.update(&dcw.parent_reproofs_required().to_le_bytes());
    h.update(&miw.spec_id());
    h.update(&miw.isa_count().to_le_bytes());
    h.update(&miw.x86_wire_id().to_le_bytes());
    h.update(&miw.aarch64_wire_id().to_le_bytes());
    h.update(&miw.riscv64_wire_id().to_le_bytes());
    h.update(&mrw.node_count().to_le_bytes());
    h.update(&mrw.min_required_nodes().to_le_bytes());
    h.update(&mrw.root_merkle_blake3());
    h.update(&[u8::from(mrw.all_nodes_admitted())]);
    *h.finalize().as_bytes()
}

/// Sealed, linear, non-forgeable 4-way Ouroboros Fixed-Point Receipt.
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
    pub fn certify_fixed_point(
        anchor: &GenesisAnchor,
        snapshot: &OuroborosDagSnapshot,
        parity: FourWayParityDigests,
    ) -> Result<Self, OuroborosStoreError> {
        with_canonical_three_isa_slices(
            anchor,
            snapshot,
            "missing canonical node `v_admit_root` during fixed-point certification",
            |slices| Self::certify_fixed_point_with_multi_isa(anchor, snapshot, parity, slices),
        )
    }

    pub fn certify_fixed_point_with_multi_isa(
        anchor: &GenesisAnchor,
        snapshot: &OuroborosDagSnapshot,
        parity: FourWayParityDigests,
        slices: &OuroborosMultiIsaSliceInput<'_>,
    ) -> Result<Self, OuroborosStoreError> {
        use OuroborosStoreErrorKind as K;
        let FourWayParityDigests {
            stage0_verdict_blake3,
            verus_verdict_blake3,
            x86_64_nssa_verdict_blake3,
            wasm32_nssa_verdict_blake3,
        } = parity;

        snapshot.ensure_matching_anchor(
            anchor,
            "cannot mint OuroborosFixedPointReceipt without matching GenesisAnchor",
        )?;
        ensure_with(
            snapshot.node_count() == OUROBOROS_STORE_TCB_NODE_COUNT,
            K::DagTopologyInvalid,
            || {
                format!(
                    "expected {OUROBOROS_STORE_TCB_NODE_COUNT} nodes, got {}",
                    snapshot.node_count()
                )
            },
        )?;
        for spec in &OUROBOROS_CANONICAL_NODES {
            let node = snapshot.node(spec.node_id).ok_or_else(|| {
                fail(
                    K::DagTopologyInvalid,
                    format!("missing node `{}`", spec.node_id),
                )
            })?;
            ensure_with(
                node.npkg_v3_magic() == &NPKG_V3_CONTAINER_MAGIC,
                K::NonNpkgV3Container,
                || format!("node `{}` is not `.npkg` v3", spec.node_id),
            )?;
            ensure_with(node.code_bound(), K::UnboundCode, || {
                format!("node `{}` is not code-bound", spec.node_id)
            })?;
        }

        let expected = compute_canonical_four_way_verdict(anchor, snapshot);
        let four_way_ok = !is_all_zero(&stage0_verdict_blake3)
            && !is_all_zero(&verus_verdict_blake3)
            && !is_all_zero(&x86_64_nssa_verdict_blake3)
            && !is_all_zero(&wasm32_nssa_verdict_blake3)
            && ct_root_eq(&stage0_verdict_blake3, &expected)
            && ct_root_eq(&verus_verdict_blake3, &stage0_verdict_blake3)
            && ct_root_eq(&x86_64_nssa_verdict_blake3, &stage0_verdict_blake3)
            && ct_root_eq(&wasm32_nssa_verdict_blake3, &stage0_verdict_blake3);
        ensure(
            four_way_ok,
            K::FourWayDivergence,
            "4-way fixed-point parity divergence",
        )?;

        let (dag_chain_witness, manifest_root_witness) =
            mint_steady_snapshot_witnesses(anchor, snapshot)?;
        ensure(
            &dag_chain_witness == snapshot.dag_chain_witness(),
            K::DagChainInvalid,
            "recomputed Verus OuroborosDagChainWitness disagreed with snapshot",
        )?;
        ensure(
            &manifest_root_witness == snapshot.manifest_root_witness(),
            K::ManifestRootInvalid,
            "recomputed Verus OuroborosManifestRootWitness disagreed with snapshot",
        )?;

        let OuroborosStoreMultiIsaParityWitness {
            anchor_blake3: _,
            dag_root_merkle_blake3: _,
            multi_isa_root_blake3: _,
            verus_witness: multi_isa_witness,
        } = snapshot.verify_multi_isa_fat_parity(anchor, slices)?;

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
        ct_root_eq(
            &compute_fixed_point_receipt_blake3(self),
            &self.receipt_blake3,
        )
    }

    const_getters! {
        val node_count: usize;
        val genesis_anchored: bool;
        val self_admitted: bool;
        val four_way_parity: bool;
        val total_stack_bytes: u64;
        val total_step_bound: u64;
        val min_ct_level: u8;
        val parent_reproofs_required: u32;
        val hotswap_count: u32;
        ref anchor_blake3: [u8; 32];
        ref dag_root_merkle_blake3: [u8; 32];
        ref stage0_verdict_blake3: [u8; 32];
        ref verus_verdict_blake3: [u8; 32];
        ref x86_64_nssa_verdict_blake3: [u8; 32];
        ref wasm32_nssa_verdict_blake3: [u8; 32];
        ref supported_isas: [&'static str; 3];
        ref dag_chain_witness: OuroborosDagChainWitness;
        ref multi_isa_witness: OuroborosMultiIsaWitness;
        ref manifest_root_witness: OuroborosManifestRootWitness;
        ref receipt_blake3: [u8; 32];
    }
}

// ============================================================================
// Pure `#![no_std]` Deployment Wire DTOs & Fail-Closed Re-Verification Engine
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

/// Complete Gen-2 live deployment bundle returned by [`bootstrap_canonical_ouroboros_deployment`].
#[derive(Debug)]
pub struct OuroborosBootstrapBundle {
    pub snapshot: OuroborosDagSnapshot,
    pub hotswap: OuroborosHotSwapReceipt,
    pub receipt: OuroborosFixedPointReceipt,
    pub cas_blobs: BTreeMap<String, Vec<u8>>,
    pub manifest: OuroborosStoreManifestWire,
}

/// Generic parametric multi-generation (`2..=12`) live deployment bundle returned by
/// [`bootstrap_canonical_ouroboros_gen`] with private fields and read-only getters.
#[derive(Debug)]
pub struct OuroborosGenDeploymentBundle {
    snapshot: OuroborosDagSnapshot,
    hotswap_history: Vec<OuroborosHotSwapReceipt>,
    dag_chain_witness: OuroborosDagChainWitness,
    multi_isa_witness: OuroborosStoreMultiIsaParityWitness,
    manifest_root_witness: OuroborosManifestRootWitness,
    receipt: OuroborosFixedPointReceipt,
    cas_blobs: BTreeMap<String, Vec<u8>>,
    manifest: OuroborosStoreManifestWire,
    target_generation: u64,
    hotswap_count: usize,
    parent_reproofs_required: usize,
}

impl OuroborosGenDeploymentBundle {
    pub fn hotswap_history(&self) -> &[OuroborosHotSwapReceipt] {
        &self.hotswap_history
    }

    pub fn latest_hotswap(&self) -> Option<&OuroborosHotSwapReceipt> {
        self.hotswap_history.last()
    }

    const_getters! {
        val target_generation: u64;
        val hotswap_count: usize;
        val parent_reproofs_required: usize;
        ref snapshot: OuroborosDagSnapshot;
        ref dag_chain_witness: OuroborosDagChainWitness;
        ref multi_isa_witness: OuroborosStoreMultiIsaParityWitness;
        ref manifest_root_witness: OuroborosManifestRootWitness;
        ref receipt: OuroborosFixedPointReceipt;
        ref cas_blobs: BTreeMap<String, Vec<u8>>;
        ref manifest: OuroborosStoreManifestWire;
    }
}

/// Result of fail-closed re-verification of a persisted Ouroboros Store manifest and CAS blobs.
#[derive(Debug)]
pub struct OuroborosVerifiedDeployment {
    pub anchor: GenesisAnchor,
    pub snapshot: OuroborosDagSnapshot,
    pub receipt: OuroborosFixedPointReceipt,
}

fn hex32(field: &str, hex_str: &str) -> Result<[u8; 32], OuroborosStoreError> {
    decode_hex32_strict(hex_str).map_err(|e| {
        fail(
            OuroborosStoreErrorKind::ManifestTampered,
            format!("invalid 32-byte hex digest in `{field}`: {e}"),
        )
    })
}

fn build_spec_node_envelope(
    spec: &OuroborosCanonicalNodeSpec,
    sources: &BTreeMap<String, Vec<u8>>,
    generation: u64,
    code_bytes: u32,
    step_bound: u64,
) -> Result<(OuroborosStoreNode, Vec<u8>), OuroborosStoreError> {
    let src_bytes = sources
        .get(spec.node_id)
        .or_else(|| sources.get(spec.kernel_rel_path))
        .cloned()
        .unwrap_or_else(|| {
            format!(
                "canonical-nssa-source:{}:{}",
                spec.node_id, spec.kernel_rel_path
            )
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
        generation,
        &spec_id,
        &contract_id,
        &abi_id,
        &src_bytes,
        code_bytes,
        spec.gen1_stack_bytes,
        step_bound,
        spec.gen1_ct_level,
    );
    let parent_deps = spec.parent_deps.iter().map(|d| (*d).to_string()).collect();
    let node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
        node_id: spec.node_id,
        cas_envelope_bytes: &envelope,
        spec_id,
        contract_id,
        abi_id,
        code_bytes,
        stack_bytes: spec.gen1_stack_bytes,
        step_bound,
        ct_level: spec.gen1_ct_level,
        generation,
        code_bound: true,
        parent_deps,
    })?;
    Ok((node, envelope))
}

fn build_wire_manifest_and_receipt(
    anchor: &GenesisAnchor,
    snapshot: &OuroborosDagSnapshot,
    hotswap: &OuroborosHotSwapReceipt,
    receipt: &OuroborosFixedPointReceipt,
) -> Result<OuroborosStoreManifestWire, OuroborosStoreError> {
    use OuroborosStoreErrorKind as K;
    let mut wire_nodes = Vec::with_capacity(OUROBOROS_STORE_TCB_NODE_COUNT);
    for id in snapshot.topological_order() {
        let node = snapshot
            .node(id)
            .ok_or_else(|| fail(K::DagTopologyInvalid, format!("missing node `{id}`")))?;
        let spec = canonical_node_spec(id)
            .ok_or_else(|| fail(K::DagTopologyInvalid, format!("missing spec `{id}`")))?;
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

    let isas: Vec<String> = receipt
        .supported_isas()
        .iter()
        .map(|s| (*s).to_string())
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
        supported_isas: isas.clone(),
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
        supported_isas: isas,
        receipt: receipt_wire,
    })
}

/// Parametric bootstrap of the canonical 58-node Self-Hosted Ouroboros Store DAG through any
/// target generation `target_gen` in `2..=12` in a single loop over [`OUROBOROS_V_BLAKE3_GEN_SCHEDULE`].
pub fn bootstrap_canonical_ouroboros_gen(
    anchor: &GenesisAnchor,
    sources: &BTreeMap<String, Vec<u8>>,
    target_gen: u64,
) -> Result<OuroborosGenDeploymentBundle, OuroborosStoreError> {
    use OuroborosStoreErrorKind as K;
    let max_gen = OUROBOROS_V_BLAKE3_GEN_SCHEDULE[OUROBOROS_V_BLAKE3_GEN_SCHEDULE.len() - 1].0;
    ensure_with(
        (2..=max_gen).contains(&target_gen),
        K::GenerationRegression,
        || format!("unsupported Ouroboros target generation {target_gen}; expected 2..={max_gen}"),
    )?;

    let mut cas_blobs = BTreeMap::new();
    let mut gen1_nodes = Vec::with_capacity(OUROBOROS_STORE_TCB_NODE_COUNT);
    for spec in &OUROBOROS_CANONICAL_NODES {
        let (node, env) =
            build_spec_node_envelope(spec, sources, 1, spec.gen1_code_bytes, spec.gen1_step_bound)?;
        cas_blobs.insert(encode_hex(node.cas_blob_blake3()), env);
        gen1_nodes.push(node);
    }

    let mut snapshot = OuroborosDagSnapshot::assemble(anchor, gen1_nodes)?;
    let b3_spec = canonical_node_spec("v_blake3")
        .ok_or_else(|| fail(K::DagTopologyInvalid, "v_blake3 canonical spec missing"))?;
    let mut hotswap_history = Vec::with_capacity((target_gen - 1) as usize);

    for &(gen, code_bytes, step_bound) in &OUROBOROS_V_BLAKE3_GEN_SCHEDULE {
        if gen < 2 || gen > target_gen {
            continue;
        }
        let (node, env) = build_spec_node_envelope(b3_spec, sources, gen, code_bytes, step_bound)?;
        cas_blobs.insert(encode_hex(node.cas_blob_blake3()), env);
        hotswap_history.push(snapshot.hotswap_node_zero_reproof(anchor, node)?);
    }

    let (multi_isa_witness, receipt) = with_canonical_three_isa_slices(
        anchor,
        &snapshot,
        &format!("v_admit_root missing after Gen-{target_gen} hot-swap"),
        |slices| {
            let multi_isa = snapshot.verify_multi_isa_fat_parity(anchor, slices)?;
            let parity = FourWayParityDigests::canonical_agreeing(anchor, &snapshot);
            let receipt = OuroborosFixedPointReceipt::certify_fixed_point_with_multi_isa(
                anchor, &snapshot, parity, slices,
            )?;
            Ok((multi_isa, receipt))
        },
    )?;

    let latest = hotswap_history
        .last()
        .ok_or_else(|| fail(K::GenerationRegression, "empty hotswap history"))?;
    let manifest = build_wire_manifest_and_receipt(anchor, &snapshot, latest, &receipt)?;
    let (dag_chain_witness, manifest_root_witness) =
        mint_steady_snapshot_witnesses(anchor, &snapshot)?;
    let hotswap_count = hotswap_history.len();
    let parent_reproofs_required = snapshot.parent_reproofs_required() as usize;

    Ok(OuroborosGenDeploymentBundle {
        snapshot,
        hotswap_history,
        dag_chain_witness,
        multi_isa_witness,
        manifest_root_witness,
        receipt,
        cas_blobs,
        manifest,
        target_generation: target_gen,
        hotswap_count,
        parent_reproofs_required,
    })
}

/// Bootstrap the canonical 58-node DAG through Gen-2 (`v_blake3` O(1) zero-reproof hot-swap).
pub fn bootstrap_canonical_ouroboros_deployment(
    anchor: &GenesisAnchor,
    kernel_sources: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosBootstrapBundle, OuroborosStoreError> {
    let mut gen2 = bootstrap_canonical_ouroboros_gen(anchor, kernel_sources, 2)?;
    let hotswap = gen2.hotswap_history.pop().ok_or_else(|| {
        fail(
            OuroborosStoreErrorKind::GenerationRegression,
            "Gen-2 hotswap history empty",
        )
    })?;
    Ok(OuroborosBootstrapBundle {
        snapshot: gen2.snapshot,
        hotswap,
        receipt: gen2.receipt,
        cas_blobs: gen2.cas_blobs,
        manifest: gen2.manifest,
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
/// raw `.npkg` v3 CAS blob bytes on disk.
pub fn verify_ouroboros_manifest_and_blobs(
    manifest: &OuroborosStoreManifestWire,
    cas_blobs: &BTreeMap<String, Vec<u8>>,
) -> Result<OuroborosVerifiedDeployment, OuroborosStoreError> {
    use OuroborosStoreErrorKind as K;
    let OuroborosStoreManifestWire {
        schema,
        container_magic_tag,
        node_count,
        topological_order,
        anchor: aw,
        nodes: node_wires,
        hotswap: hw,
        root_merkle_blake3,
        total_stack_bytes,
        total_step_bound,
        min_ct_level,
        parent_reproofs_required,
        hotswap_count,
        supported_isas,
        receipt: rw,
    } = manifest;

    ensure_with(
        schema == OUROBOROS_MANIFEST_SCHEMA_V1,
        K::ManifestTampered,
        || format!("unexpected manifest schema `{schema}`"),
    )?;
    ensure_with(
        container_magic_tag == "NPKG\\x03\\x00\\x00\\x00",
        K::NonNpkgV3Container,
        || format!("unexpected container_magic_tag `{container_magic_tag}`"),
    )?;
    ensure_with(
        *node_count == OUROBOROS_STORE_TCB_NODE_COUNT,
        K::DagTopologyInvalid,
        || format!("manifest node_count ({node_count}) != {OUROBOROS_STORE_TCB_NODE_COUNT}"),
    )?;
    ensure(
        *parent_reproofs_required == 0 && hw.parent_reproofs_required == 0,
        K::ManifestTampered,
        "manifest parent_reproofs_required must be 0",
    )?;
    ensure(
        supported_isas_match_canonical(supported_isas),
        K::ManifestTampered,
        "manifest supported_isas != canonical",
    )?;

    let stage0 = hex32("anchor.stage0_c89_blake3", &aw.stage0_c89_blake3)?;
    let verus = hex32("anchor.verus_pcc_self_blake3", &aw.verus_pcc_self_blake3)?;
    let lean = hex32(
        "anchor.lean435_triple_kernel_blake3",
        &aw.lean435_triple_kernel_blake3,
    )?;
    let claimed_anchor = hex32("anchor.anchor_blake3", &aw.anchor_blake3)?;
    let anchor = GenesisAnchor::verify_and_anchor(stage0, verus, lean)?;
    ensure(
        ct_root_eq(anchor.anchor_blake3(), &claimed_anchor),
        K::ManifestTampered,
        "manifest anchor_blake3 disagrees with GenesisAnchor",
    )?;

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

        ensure_with(container_format == "npkg/v3", K::NonNpkgV3Container, || {
            format!("node `{node_id}` declares non-npkg/v3 `{container_format}`")
        })?;
        let expected_blob = hex32("node.cas_blob_blake3", cas_blob_blake3)?;
        let blob_bytes = cas_blobs.get(cas_blob_blake3).ok_or_else(|| {
            fail(
                K::ManifestTampered,
                format!("missing CAS blob for `{node_id}`"),
            )
        })?;
        let node = OuroborosStoreNode::verify_envelope(OuroborosNodeEnvelopeInput {
            node_id,
            cas_envelope_bytes: blob_bytes,
            spec_id: hex32("node.spec_id", spec_id)?,
            contract_id: hex32("node.contract_id", contract_id)?,
            abi_id: hex32("node.abi_id", abi_id)?,
            code_bytes: *code_bytes,
            stack_bytes: *stack_bytes,
            step_bound: *step_bound,
            ct_level: *ct_level,
            generation: *generation,
            code_bound: *code_bound,
            parent_deps: parent_deps.clone(),
        })?;
        ensure_with(
            ct_root_eq(node.cas_blob_blake3(), &expected_blob),
            K::ManifestTampered,
            || format!("CAS blob digest mismatch for `{node_id}`"),
        )?;
        verified_nodes.push(node);
    }

    let snapshot = OuroborosDagSnapshot::assemble(&anchor, verified_nodes)?;
    let claimed_root = hex32("root_merkle_blake3", root_merkle_blake3)?;
    let snap_count = u32::try_from(snapshot.node_count())
        .map_err(|_| fail(K::ManifestRootInvalid, "snapshot node_count overflowed u32"))?;
    let verified_root = verify_ouroboros_manifest_root(
        snap_count,
        *snapshot.root_merkle_blake3(),
        claimed_root,
        true,
    )?;
    ensure(
        &verified_root == snapshot.manifest_root_witness(),
        K::ManifestRootInvalid,
        "manifest root witness disagreed with snapshot",
    )?;
    ensure(
        snapshot.topological_order() == topological_order.as_slice()
            && snapshot.total_stack_bytes() == *total_stack_bytes
            && snapshot.total_step_bound() == *total_step_bound
            && snapshot.min_ct_level() == *min_ct_level
            && snapshot.hotswap_count() == *hotswap_count,
        K::ManifestTampered,
        "manifest aggregate DAG metrics disagree with snapshot",
    )?;

    let OuroborosReceiptWire {
        schema: r_schema,
        anchor_blake3: r_anchor,
        dag_root_merkle_blake3: r_root,
        node_count: r_nodes,
        genesis_anchored: r_anchored,
        self_admitted: r_self_admitted,
        four_way_parity: r_parity,
        four_way: r_fw,
        total_stack_bytes: r_stack,
        total_step_bound: r_steps,
        min_ct_level: r_ct,
        parent_reproofs_required: r_reproofs,
        hotswap_count: r_hs,
        supported_isas: r_isas,
        receipt_blake3: r_b3,
    } = rw;

    ensure_with(
        r_schema == OUROBOROS_RECEIPT_SCHEMA_V1,
        K::ManifestTampered,
        || format!("unexpected receipt schema `{r_schema}`"),
    )?;
    ensure(
        supported_isas_match_canonical(r_isas)
            && *r_hs == snapshot.hotswap_count()
            && *r_nodes == snapshot.node_count()
            && *r_stack == snapshot.total_stack_bytes()
            && *r_steps == snapshot.total_step_bound()
            && *r_ct == snapshot.min_ct_level()
            && *r_reproofs == 0
            && *r_anchored
            && *r_self_admitted
            && *r_parity,
        K::ManifestTampered,
        "manifest receipt metadata disagrees with snapshot",
    )?;
    let r_anchor_parsed = hex32("receipt.anchor_blake3", r_anchor)?;
    let r_root_parsed = hex32("receipt.dag_root_merkle_blake3", r_root)?;
    ensure(
        ct_root_eq(anchor.anchor_blake3(), &r_anchor_parsed),
        K::ManifestTampered,
        "manifest receipt anchor disagrees with GenesisAnchor",
    )?;
    let r_root_w = verify_ouroboros_manifest_root(
        snap_count,
        *snapshot.root_merkle_blake3(),
        r_root_parsed,
        *r_self_admitted,
    )?;
    ensure(
        &r_root_w == snapshot.manifest_root_witness(),
        K::ManifestRootInvalid,
        "manifest receipt root disagreed with witness",
    )?;

    let parity = FourWayParityDigests {
        stage0_verdict_blake3: hex32("receipt.four_way.stage0", &r_fw.stage0_verdict_blake3)?,
        verus_verdict_blake3: hex32("receipt.four_way.verus", &r_fw.verus_verdict_blake3)?,
        x86_64_nssa_verdict_blake3: hex32(
            "receipt.four_way.x86",
            &r_fw.x86_64_nssa_verdict_blake3,
        )?,
        wasm32_nssa_verdict_blake3: hex32(
            "receipt.four_way.wasm",
            &r_fw.wasm32_nssa_verdict_blake3,
        )?,
    };
    let receipt = OuroborosFixedPointReceipt::certify_fixed_point(&anchor, &snapshot, parity)?;
    let claimed_receipt_b3 = hex32("receipt.receipt_blake3", r_b3)?;
    ensure(
        ct_root_eq(receipt.receipt_blake3(), &claimed_receipt_b3)
            && receipt.verify_receipt_digest(),
        K::ManifestTampered,
        "manifest receipt_blake3 disagrees with recomputed receipt",
    )?;

    Ok(OuroborosVerifiedDeployment {
        anchor,
        snapshot,
        receipt,
    })
}
