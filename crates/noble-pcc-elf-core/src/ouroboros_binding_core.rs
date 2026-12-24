//! Verus-verified `#![no_std]` Genesis `.npkg` v3 Delta-Code-Binding (C1/C2) and
//! Well-Founded Ouroboros Generation-Monotonicity & 4-Way Fixed-Point Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` for bare-metal targets with zero code duplication,
//! zero raw pointers, zero `unsafe`, zero proof bypasses, zero `..` struct
//! wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::npkg_header_core::v3::validate_single_executable_container_magic;
#[cfg(verus_keep_ghost)]
use crate::npkg_header_core::v3::spec_npkg_v3_magic_ok;
use crate::pqc_lms_core::ct_eq_32;

/// Closed fail-closed error enum for Genesis C1/C2 code-binding, Ouroboros step
/// refinement, and 4-way fixed-point verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuroborosBindingError {
    NonNpkgV3Container,
    EmptyShippedCode,
    CodeDefNotReferenced,
    CodeBytesMismatch,
    MeaningClosureMismatch,
    DevKeyNotRejected,
    UnanchoredCircularBootstrap,
    GenerationNotMonotone,
    SpecIdMismatch,
    StackWidened,
    StackExceedsAbiCap,
    CtLevelDowngraded,
    CtLevelBelowMinimum,
    StepBoundRegressed,
    NotSelfAdmitted,
    Stage0NonZeroRc,
    VerusSelfNonZeroRc,
    X86NonZeroRc,
    WasmNonZeroRc,
    CrossIsaDigestDivergence,
    ManifestMinNodesZero,
    ManifestInsufficientNodes,
    ManifestNodeCountMismatch,
    ManifestNodesNotAdmitted,
    ManifestMerkleRootMismatch,
}

/// Minimum node count required for a complete Ouroboros Store DAG chain (`14` nodes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OUROBOROS_DAG_MIN_NODES: u32 = 14u32;

/// Exact ISA count enforced by cross-ISA multi-ISA parity (`3`: x86_64, aarch64, riscv64).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OUROBOROS_MULTI_ISA_COUNT: u32 = 3u32;

/// Canonical `.npkg` wire IDs for x86_64, AArch64, and RISC-V 64 slices.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OUROBOROS_ISA_WIRE_X86_AVX512VL: u32 = 1u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OUROBOROS_ISA_WIRE_X86_AVX2: u32 = 2u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OUROBOROS_ISA_WIRE_X86_BASELINE: u32 = 3u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OUROBOROS_ISA_WIRE_AARCH64: u32 = 4u32;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OUROBOROS_ISA_WIRE_RISCV64: u32 = 6u32;

/// Closed fail-closed error enum for 14-node Ouroboros Store DAG chain composition verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuroborosDagChainError {
    UnanchoredCircularBootstrap,
    NonNpkgV3Container,
    NotCodeBound,
    InsufficientDagNodes,
    NonZeroParentReproofs,
    TotalStackWidened,
    TotalStackExceedsAbiCap,
    TotalStepsRegressed,
    MinCtLevelDowngraded,
    MinCtLevelBelowRequired,
}

/// Closed fail-closed error enum for cross-ISA (`x86_64`/`aarch64`/`riscv64`) multi-ISA parity
/// verification.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OuroborosMultiIsaError {
    UnanchoredCircularBootstrap,
    NotCodeBound,
    DuplicateIsaWireId,
    InvalidX86WireId,
    InvalidAarch64WireId,
    InvalidRiscv64WireId,
    EmptyX86CodeSlice,
    EmptyAarch64CodeSlice,
    EmptyRiscv64CodeSlice,
    SpecIdMismatch,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_genesis_delta_code_binding`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::ouroboros_binding_core::GenesisCodeBoundWitness;
/// let _forged = GenesisCodeBoundWitness {
///     code_len: 4,
///     meaning_closure_blake3: [0u8; 32],
///     thm_references_code_def: true,
///     dev_key_rejected: true,
///     single_container_npkg_v3: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct GenesisCodeBoundWitness {
    code_len: usize,
    meaning_closure_blake3: [u8; 32],
    thm_references_code_def: bool,
    dev_key_rejected: bool,
    single_container_npkg_v3: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl GenesisCodeBoundWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_genesis_witness_code_len(*self)))]
    pub const fn code_len(&self) -> usize {
        self.code_len
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_genesis_witness_meaning_closure(*self)))]
    pub const fn meaning_closure_blake3(&self) -> [u8; 32] {
        self.meaning_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_genesis_witness_thm_refs_code(*self)))]
    pub const fn thm_references_code_def(&self) -> bool {
        self.thm_references_code_def
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_genesis_witness_dev_key_rejected(*self)))]
    pub const fn dev_key_rejected(&self) -> bool {
        self.dev_key_rejected
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_genesis_witness_single_container(*self)))]
    pub const fn single_container_npkg_v3(&self) -> bool {
        self.single_container_npkg_v3
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ouroboros_step_refinement`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::ouroboros_binding_core::OuroborosStepWitness;
/// let _forged = OuroborosStepWitness {
///     gen_old: 1,
///     gen_new: 2,
///     spec_id: [0u8; 32],
///     stack_bytes: 0,
///     ct_level: 2,
///     step_bound: 10,
///     genesis_anchored: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosStepWitness {
    gen_old: u64,
    gen_new: u64,
    spec_id: [u8; 32],
    stack_bytes: u64,
    ct_level: u8,
    step_bound: u64,
    genesis_anchored: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OuroborosStepWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_step_witness_gen_old(*self)))]
    pub const fn gen_old(&self) -> u64 {
        self.gen_old
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_step_witness_gen_new(*self)))]
    pub const fn gen_new(&self) -> u64 {
        self.gen_new
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_step_witness_spec_id(*self)))]
    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_step_witness_stack_bytes(*self)))]
    pub const fn stack_bytes(&self) -> u64 {
        self.stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_step_witness_ct_level(*self)))]
    pub const fn ct_level(&self) -> u8 {
        self.ct_level
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_step_witness_step_bound(*self)))]
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_step_witness_genesis_anchored(*self)))]
    pub const fn genesis_anchored(&self) -> bool {
        self.genesis_anchored
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ouroboros_four_way_fixedpoint`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::ouroboros_binding_core::OuroborosFixedPointWitness;
/// let _forged = OuroborosFixedPointWitness {
///     genesis_anchored: true,
///     self_admitted: true,
///     fixedpoint_digest: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosFixedPointWitness {
    genesis_anchored: bool,
    self_admitted: bool,
    fixedpoint_digest: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OuroborosFixedPointWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_fp_witness_genesis_anchored(*self)))]
    pub const fn genesis_anchored(&self) -> bool {
        self.genesis_anchored
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_fp_witness_self_admitted(*self)))]
    pub const fn self_admitted(&self) -> bool {
        self.self_admitted
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_fp_witness_digest(*self)))]
    pub const fn fixedpoint_digest(&self) -> u64 {
        self.fixedpoint_digest
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ouroboros_dag_chain_composition`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::ouroboros_binding_core::OuroborosDagChainWitness;
/// let _forged = OuroborosDagChainWitness {
///     node_count: 14,
///     total_stack_bytes: 256,
///     total_steps: 1000,
///     min_ct_level: 2,
///     parent_reproofs_required: 0,
///     genesis_anchored: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosDagChainWitness {
    node_count: u32,
    total_stack_bytes: u64,
    total_steps: u64,
    min_ct_level: u8,
    parent_reproofs_required: u32,
    genesis_anchored: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OuroborosDagChainWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_chain_witness_node_count(*self)))]
    pub const fn node_count(&self) -> u32 {
        self.node_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_chain_witness_total_stack_bytes(*self)))]
    pub const fn total_stack_bytes(&self) -> u64 {
        self.total_stack_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_chain_witness_total_steps(*self)))]
    pub const fn total_steps(&self) -> u64 {
        self.total_steps
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_chain_witness_min_ct_level(*self)))]
    pub const fn min_ct_level(&self) -> u8 {
        self.min_ct_level
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_chain_witness_parent_reproofs_required(*self)))]
    pub const fn parent_reproofs_required(&self) -> u32 {
        self.parent_reproofs_required
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dag_chain_witness_genesis_anchored(*self)))]
    pub const fn genesis_anchored(&self) -> bool {
        self.genesis_anchored
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ouroboros_multi_isa_parity`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::ouroboros_binding_core::OuroborosMultiIsaWitness;
/// let _forged = OuroborosMultiIsaWitness {
///     spec_id: [0u8; 32],
///     isa_count: 3,
///     x86_wire_id: 1,
///     aarch64_wire_id: 4,
///     riscv64_wire_id: 6,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosMultiIsaWitness {
    spec_id: [u8; 32],
    isa_count: u32,
    x86_wire_id: u32,
    aarch64_wire_id: u32,
    riscv64_wire_id: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OuroborosMultiIsaWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_multi_isa_witness_spec_id(*self)))]
    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_multi_isa_witness_isa_count(*self)))]
    pub const fn isa_count(&self) -> u32 {
        self.isa_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_multi_isa_witness_x86_wire_id(*self)))]
    pub const fn x86_wire_id(&self) -> u32 {
        self.x86_wire_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_multi_isa_witness_aarch64_wire_id(*self)))]
    pub const fn aarch64_wire_id(&self) -> u32 {
        self.aarch64_wire_id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_multi_isa_witness_riscv64_wire_id(*self)))]
    pub const fn riscv64_wire_id(&self) -> u32 {
        self.riscv64_wire_id
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_ouroboros_manifest_merkle_root`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::ouroboros_binding_core::OuroborosManifestRootWitness;
/// let _forged = OuroborosManifestRootWitness {
///     node_count: 22,
///     min_required_nodes: 14,
///     root_merkle_blake3: [0u8; 32],
///     all_nodes_admitted: true,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct OuroborosManifestRootWitness {
    node_count: u32,
    min_required_nodes: u32,
    root_merkle_blake3: [u8; 32],
    all_nodes_admitted: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OuroborosManifestRootWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_root_witness_node_count(*self)))]
    pub const fn node_count(&self) -> u32 {
        self.node_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_root_witness_min_required_nodes(*self)))]
    pub const fn min_required_nodes(&self) -> u32 {
        self.min_required_nodes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_root_witness_root(*self)))]
    pub const fn root_merkle_blake3(&self) -> [u8; 32] {
        self.root_merkle_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_manifest_root_witness_all_nodes_admitted(*self)))]
    pub const fn all_nodes_admitted(&self) -> bool {
        self.all_nodes_admitted
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_genesis_witness_code_len(w: GenesisCodeBoundWitness) -> usize {
    w.code_len
}

pub closed spec fn spec_genesis_witness_meaning_closure(w: GenesisCodeBoundWitness) -> [u8; 32] {
    w.meaning_closure_blake3
}

pub closed spec fn spec_genesis_witness_thm_refs_code(w: GenesisCodeBoundWitness) -> bool {
    w.thm_references_code_def
}

pub closed spec fn spec_genesis_witness_dev_key_rejected(w: GenesisCodeBoundWitness) -> bool {
    w.dev_key_rejected
}

pub closed spec fn spec_genesis_witness_single_container(w: GenesisCodeBoundWitness) -> bool {
    w.single_container_npkg_v3
}

pub closed spec fn spec_step_witness_gen_old(w: OuroborosStepWitness) -> u64 {
    w.gen_old
}

pub closed spec fn spec_step_witness_gen_new(w: OuroborosStepWitness) -> u64 {
    w.gen_new
}

pub closed spec fn spec_step_witness_spec_id(w: OuroborosStepWitness) -> [u8; 32] {
    w.spec_id
}

pub closed spec fn spec_step_witness_stack_bytes(w: OuroborosStepWitness) -> u64 {
    w.stack_bytes
}

pub closed spec fn spec_step_witness_ct_level(w: OuroborosStepWitness) -> u8 {
    w.ct_level
}

pub closed spec fn spec_step_witness_step_bound(w: OuroborosStepWitness) -> u64 {
    w.step_bound
}

pub closed spec fn spec_step_witness_genesis_anchored(w: OuroborosStepWitness) -> bool {
    w.genesis_anchored
}

pub closed spec fn spec_fp_witness_genesis_anchored(w: OuroborosFixedPointWitness) -> bool {
    w.genesis_anchored
}

pub closed spec fn spec_fp_witness_self_admitted(w: OuroborosFixedPointWitness) -> bool {
    w.self_admitted
}

pub closed spec fn spec_fp_witness_digest(w: OuroborosFixedPointWitness) -> u64 {
    w.fixedpoint_digest
}

/// Bitwise constant-time XOR/OR accumulator lemma for [`ct_bytes_eq`].
proof fn lemma_ct_bytes_or_xor_zero_iff(acc: u8, x: u8, y: u8)
    ensures
        ((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y),
{
    assert((((acc | (x ^ y)) == 0u8) <==> (acc == 0u8 && x == y))) by (bit_vector);
}

/// Exact Genesis C1/C2 delta code-binding predicate:
/// 1. Single-container `.npkg` v3 magic (`NPKG\x03\x00\x00\x00`),
/// 2. Non-empty shipped symbol code bytes,
/// 3. Dev-CI key rejected,
/// 4. Target theorem statement reaches the code definition,
/// 5. Exact byte-for-byte equality between decoded `List UInt8` code def and shipped RX bytes,
/// 6. Exact 32-byte equality between observed and expected meaning-closure BLAKE3 digests.
pub open spec fn spec_genesis_delta_code_binding_ok(
    container_header: Seq<u8>,
    shipped_symbol_bytes: Seq<u8>,
    decoded_def_code_bytes: Seq<u8>,
    thm_references_code_def: bool,
    observed_meaning_closure_blake3: Seq<u8>,
    expected_meaning_closure_blake3: Seq<u8>,
    dev_key_rejected: bool,
) -> bool {
    spec_npkg_v3_magic_ok(container_header)
        && shipped_symbol_bytes.len() > 0
        && dev_key_rejected
        && thm_references_code_def
        && decoded_def_code_bytes == shipped_symbol_bytes
        && observed_meaning_closure_blake3 == expected_meaning_closure_blake3
}

/// Exact well-founded Ouroboros step-refinement predicate:
/// Genesis anchor, strict generation monotonicity, invariant `spec_id`, non-widening stack
/// within ABI cap, non-weakening CT level at or above `min_ct`, and non-increasing step bound.
pub open spec fn spec_ouroboros_step_refinement_ok(
    genesis_anchored: bool,
    gen_old: u64,
    gen_new: u64,
    spec_id_old: Seq<u8>,
    spec_id_new: Seq<u8>,
    stack_old: u64,
    stack_new: u64,
    abi_stack_cap: u64,
    ct_old: u8,
    ct_new: u8,
    min_ct: u8,
    steps_old: u64,
    steps_new: u64,
) -> bool {
    genesis_anchored
        && gen_new > gen_old
        && spec_id_new == spec_id_old
        && stack_new <= stack_old
        && stack_new <= abi_stack_cap
        && ct_new >= ct_old
        && ct_new >= min_ct
        && steps_new <= steps_old
}

/// Exact 4-way Ouroboros fixed-point predicate:
/// Genesis-anchored, self-admitted, zero exit code across all 4 engines
/// (Stage0 C89, Verus `noble-pcc-self`, self-hosted x86-64 `.nssa`, self-hosted `wasm32` `.nssa`),
/// and exact cross-ISA digest parity (`x86_digest == wasm_digest`).
pub open spec fn spec_ouroboros_four_way_fixedpoint_ok(
    genesis_anchored: bool,
    self_admitted: bool,
    stage0_rc: i64,
    verus_self_rc: i64,
    x86_rc: i64,
    wasm_rc: i64,
    x86_digest: u64,
    wasm_digest: u64,
) -> bool {
    genesis_anchored
        && self_admitted
        && stage0_rc == 0i64
        && verus_self_rc == 0i64
        && x86_rc == 0i64
        && wasm_rc == 0i64
        && x86_digest == wasm_digest
}

/// Constructive refutation: a theorem that does not reference the code def NEVER satisfies
/// Genesis delta code-binding.
pub proof fn lemma_refute_missing_code_reference(
    container_header: Seq<u8>,
    shipped_symbol_bytes: Seq<u8>,
    decoded_def_code_bytes: Seq<u8>,
    observed_meaning_closure_blake3: Seq<u8>,
    expected_meaning_closure_blake3: Seq<u8>,
    dev_key_rejected: bool,
)
    ensures
        !spec_genesis_delta_code_binding_ok(
            container_header,
            shipped_symbol_bytes,
            decoded_def_code_bytes,
            false,
            observed_meaning_closure_blake3,
            expected_meaning_closure_blake3,
            dev_key_rejected,
        ),
{
}

/// Constructive refutation: any byte-level disagreement between decoded code-def bytes and
/// shipped symbol RX bytes NEVER satisfies Genesis delta code-binding.
pub proof fn lemma_refute_code_byte_mismatch(
    container_header: Seq<u8>,
    shipped_symbol_bytes: Seq<u8>,
    decoded_def_code_bytes: Seq<u8>,
    thm_references_code_def: bool,
    observed_meaning_closure_blake3: Seq<u8>,
    expected_meaning_closure_blake3: Seq<u8>,
    dev_key_rejected: bool,
    mismatch_idx: int,
)
    requires
        0 <= mismatch_idx < shipped_symbol_bytes.len(),
        mismatch_idx < decoded_def_code_bytes.len(),
        decoded_def_code_bytes[mismatch_idx] != shipped_symbol_bytes[mismatch_idx],
    ensures
        !spec_genesis_delta_code_binding_ok(
            container_header,
            shipped_symbol_bytes,
            decoded_def_code_bytes,
            thm_references_code_def,
            observed_meaning_closure_blake3,
            expected_meaning_closure_blake3,
            dev_key_rejected,
        ),
{
}

/// Constructive refutation: any mismatch in the 32-byte meaning-closure BLAKE3 digest NEVER
/// satisfies Genesis delta code-binding.
pub proof fn lemma_refute_meaning_closure_mismatch(
    container_header: Seq<u8>,
    shipped_symbol_bytes: Seq<u8>,
    decoded_def_code_bytes: Seq<u8>,
    thm_references_code_def: bool,
    observed_meaning_closure_blake3: Seq<u8>,
    expected_meaning_closure_blake3: Seq<u8>,
    dev_key_rejected: bool,
    mismatch_idx: int,
)
    requires
        0 <= mismatch_idx < observed_meaning_closure_blake3.len(),
        mismatch_idx < expected_meaning_closure_blake3.len(),
        observed_meaning_closure_blake3[mismatch_idx] != expected_meaning_closure_blake3[mismatch_idx],
    ensures
        !spec_genesis_delta_code_binding_ok(
            container_header,
            shipped_symbol_bytes,
            decoded_def_code_bytes,
            thm_references_code_def,
            observed_meaning_closure_blake3,
            expected_meaning_closure_blake3,
            dev_key_rejected,
        ),
{
}

/// Constructive refutation: widening stack usage (`stack_new > stack_old`) NEVER satisfies
/// Ouroboros step refinement.
pub proof fn lemma_refute_stack_widening(
    genesis_anchored: bool,
    gen_old: u64,
    gen_new: u64,
    spec_id_old: Seq<u8>,
    spec_id_new: Seq<u8>,
    stack_old: u64,
    stack_new: u64,
    abi_stack_cap: u64,
    ct_old: u8,
    ct_new: u8,
    min_ct: u8,
    steps_old: u64,
    steps_new: u64,
)
    requires
        stack_new > stack_old,
    ensures
        !spec_ouroboros_step_refinement_ok(
            genesis_anchored,
            gen_old,
            gen_new,
            spec_id_old,
            spec_id_new,
            stack_old,
            stack_new,
            abi_stack_cap,
            ct_old,
            ct_new,
            min_ct,
            steps_old,
            steps_new,
        ),
{
}

/// Constructive refutation: downgrading constant-time level (`ct_new < ct_old`) NEVER satisfies
/// Ouroboros step refinement.
pub proof fn lemma_refute_ct_downgrade(
    genesis_anchored: bool,
    gen_old: u64,
    gen_new: u64,
    spec_id_old: Seq<u8>,
    spec_id_new: Seq<u8>,
    stack_old: u64,
    stack_new: u64,
    abi_stack_cap: u64,
    ct_old: u8,
    ct_new: u8,
    min_ct: u8,
    steps_old: u64,
    steps_new: u64,
)
    requires
        ct_new < ct_old,
    ensures
        !spec_ouroboros_step_refinement_ok(
            genesis_anchored,
            gen_old,
            gen_new,
            spec_id_old,
            spec_id_new,
            stack_old,
            stack_new,
            abi_stack_cap,
            ct_old,
            ct_new,
            min_ct,
            steps_old,
            steps_new,
        ),
{
}

/// Constructive refutation: unanchored circular bootstrap (`genesis_anchored == false`) is
/// unconditionally rejected by BOTH step refinement and 4-way fixed-point verification.
pub proof fn lemma_refute_unanchored_circular_bootstrap(
    gen_old: u64,
    gen_new: u64,
    spec_id_old: Seq<u8>,
    spec_id_new: Seq<u8>,
    stack_old: u64,
    stack_new: u64,
    abi_stack_cap: u64,
    ct_old: u8,
    ct_new: u8,
    min_ct: u8,
    steps_old: u64,
    steps_new: u64,
    self_admitted: bool,
    stage0_rc: i64,
    verus_self_rc: i64,
    x86_rc: i64,
    wasm_rc: i64,
    x86_digest: u64,
    wasm_digest: u64,
)
    ensures
        !spec_ouroboros_step_refinement_ok(
            false,
            gen_old,
            gen_new,
            spec_id_old,
            spec_id_new,
            stack_old,
            stack_new,
            abi_stack_cap,
            ct_old,
            ct_new,
            min_ct,
            steps_old,
            steps_new,
        ),
        !spec_ouroboros_four_way_fixedpoint_ok(
            false,
            self_admitted,
            stage0_rc,
            verus_self_rc,
            x86_rc,
            wasm_rc,
            x86_digest,
            wasm_digest,
        ),
{
}

/// Constructive refutation: any non-zero exit code across the 4 engines OR any cross-ISA digest
/// divergence (`x86_digest != wasm_digest`) NEVER satisfies 4-way fixed-point verification.
pub proof fn lemma_refute_four_way_divergence(
    genesis_anchored: bool,
    self_admitted: bool,
    stage0_rc: i64,
    verus_self_rc: i64,
    x86_rc: i64,
    wasm_rc: i64,
    x86_digest: u64,
    wasm_digest: u64,
)
    requires
        stage0_rc != 0i64
            || verus_self_rc != 0i64
            || x86_rc != 0i64
            || wasm_rc != 0i64
            || x86_digest != wasm_digest,
    ensures
        !spec_ouroboros_four_way_fixedpoint_ok(
            genesis_anchored,
            self_admitted,
            stage0_rc,
            verus_self_rc,
            x86_rc,
            wasm_rc,
            x86_digest,
            wasm_digest,
        ),
{
}

/// Transitivity of well-founded Ouroboros step refinement across consecutive generations
/// `a -> b -> c`, preserving strict generation monotonicity (`gen_c > gen_a`) and all resource
/// and security invariants.
pub proof fn lemma_ouroboros_step_refinement_transitive(
    genesis_anchored: bool,
    gen_a: u64,
    gen_b: u64,
    gen_c: u64,
    spec_id_a: Seq<u8>,
    spec_id_b: Seq<u8>,
    spec_id_c: Seq<u8>,
    stack_a: u64,
    stack_b: u64,
    stack_c: u64,
    abi_stack_cap: u64,
    ct_a: u8,
    ct_b: u8,
    ct_c: u8,
    min_ct: u8,
    steps_a: u64,
    steps_b: u64,
    steps_c: u64,
)
    requires
        spec_ouroboros_step_refinement_ok(
            genesis_anchored,
            gen_a,
            gen_b,
            spec_id_a,
            spec_id_b,
            stack_a,
            stack_b,
            abi_stack_cap,
            ct_a,
            ct_b,
            min_ct,
            steps_a,
            steps_b,
        ),
        spec_ouroboros_step_refinement_ok(
            genesis_anchored,
            gen_b,
            gen_c,
            spec_id_b,
            spec_id_c,
            stack_b,
            stack_c,
            abi_stack_cap,
            ct_b,
            ct_c,
            min_ct,
            steps_b,
            steps_c,
        ),
    ensures
        spec_ouroboros_step_refinement_ok(
            genesis_anchored,
            gen_a,
            gen_c,
            spec_id_a,
            spec_id_c,
            stack_a,
            stack_c,
            abi_stack_cap,
            ct_a,
            ct_c,
            min_ct,
            steps_a,
            steps_c,
        ),
{
}

pub closed spec fn spec_dag_chain_witness_node_count(w: OuroborosDagChainWitness) -> u32 {
    w.node_count
}

pub closed spec fn spec_dag_chain_witness_total_stack_bytes(w: OuroborosDagChainWitness) -> u64 {
    w.total_stack_bytes
}

pub closed spec fn spec_dag_chain_witness_total_steps(w: OuroborosDagChainWitness) -> u64 {
    w.total_steps
}

pub closed spec fn spec_dag_chain_witness_min_ct_level(w: OuroborosDagChainWitness) -> u8 {
    w.min_ct_level
}

pub closed spec fn spec_dag_chain_witness_parent_reproofs_required(
    w: OuroborosDagChainWitness,
) -> u32 {
    w.parent_reproofs_required
}

pub closed spec fn spec_dag_chain_witness_genesis_anchored(w: OuroborosDagChainWitness) -> bool {
    w.genesis_anchored
}

pub closed spec fn spec_multi_isa_witness_spec_id(w: OuroborosMultiIsaWitness) -> [u8; 32] {
    w.spec_id
}

pub closed spec fn spec_multi_isa_witness_isa_count(w: OuroborosMultiIsaWitness) -> u32 {
    w.isa_count
}

pub closed spec fn spec_multi_isa_witness_x86_wire_id(w: OuroborosMultiIsaWitness) -> u32 {
    w.x86_wire_id
}

pub closed spec fn spec_multi_isa_witness_aarch64_wire_id(w: OuroborosMultiIsaWitness) -> u32 {
    w.aarch64_wire_id
}

pub closed spec fn spec_multi_isa_witness_riscv64_wire_id(w: OuroborosMultiIsaWitness) -> u32 {
    w.riscv64_wire_id
}

/// Exact 14-node Ouroboros Store DAG chain composition predicate:
/// Genesis-anchored, every node packaged as `.npkg` v3 and code-bound, `node_count >= 14`,
/// zero parent reproofs required (`parent_reproofs_required == 0`), non-widening total stack
/// within `abi_stack_cap`, non-increasing total steps, and non-weakening minimum CT level
/// at or above `required_ct`.
pub open spec fn spec_ouroboros_dag_chain_composition_ok(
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
) -> bool {
    genesis_anchored
        && all_npkg_v3
        && all_code_bound
        && node_count >= OUROBOROS_DAG_MIN_NODES
        && parent_reproofs_required == 0u32
        && total_stack_new <= total_stack_old
        && total_stack_new <= abi_stack_cap
        && total_steps_new <= total_steps_old
        && min_ct_new >= min_ct_old
        && min_ct_new >= required_ct
}

/// Canonical x86_64 `.npkg` ISA wire ID membership (`{1, 2, 3}`).
pub open spec fn spec_x86_wire_id_valid(wire_id: u32) -> bool {
    wire_id == OUROBOROS_ISA_WIRE_X86_AVX512VL
        || wire_id == OUROBOROS_ISA_WIRE_X86_AVX2
        || wire_id == OUROBOROS_ISA_WIRE_X86_BASELINE
}

/// Exact cross-ISA (`x86_64`/`aarch64`/`riscv64`) multi-ISA parity predicate:
/// Genesis-anchored, all slices code-bound, valid canonical wire IDs (`x86` in `{1, 2, 3}`,
/// `aarch64 == 4`, `riscv64 == 6`), pairwise distinct wire IDs, all 3 code slices non-empty,
/// and exact `spec_id` equality across all 3 ISAs.
pub open spec fn spec_ouroboros_multi_isa_parity_ok(
    genesis_anchored: bool,
    all_code_bound: bool,
    x86_wire_id: u32,
    aarch64_wire_id: u32,
    riscv64_wire_id: u32,
    x86_code_slice: Seq<u8>,
    aarch64_code_slice: Seq<u8>,
    riscv64_code_slice: Seq<u8>,
    x86_spec_id: Seq<u8>,
    aarch64_spec_id: Seq<u8>,
    riscv64_spec_id: Seq<u8>,
) -> bool {
    genesis_anchored
        && all_code_bound
        && spec_x86_wire_id_valid(x86_wire_id)
        && aarch64_wire_id == OUROBOROS_ISA_WIRE_AARCH64
        && riscv64_wire_id == OUROBOROS_ISA_WIRE_RISCV64
        && x86_wire_id != aarch64_wire_id
        && x86_wire_id != riscv64_wire_id
        && aarch64_wire_id != riscv64_wire_id
        && x86_code_slice.len() > 0
        && aarch64_code_slice.len() > 0
        && riscv64_code_slice.len() > 0
        && x86_spec_id == aarch64_spec_id
        && x86_spec_id == riscv64_spec_id
        && aarch64_spec_id == riscv64_spec_id
}

/// Constructive refutation: any DAG chain with fewer than `14` nodes (`node_count < 14`)
/// NEVER satisfies Ouroboros Store DAG chain composition.
pub proof fn lemma_refute_dag_chain_insufficient_nodes(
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
)
    requires
        node_count < OUROBOROS_DAG_MIN_NODES,
    ensures
        !spec_ouroboros_dag_chain_composition_ok(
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
        ),
{
}

/// Constructive refutation: any DAG chain requiring non-zero parent reproofs
/// (`parent_reproofs_required != 0`) NEVER satisfies Ouroboros Store DAG chain composition.
pub proof fn lemma_refute_dag_chain_nonzero_parent_reproofs(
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
)
    requires
        parent_reproofs_required != 0u32,
    ensures
        !spec_ouroboros_dag_chain_composition_ok(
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
        ),
{
}

/// Constructive refutation: any invalid/confused ISA wire ID OR any empty code slice
/// NEVER satisfies cross-ISA multi-ISA parity verification.
pub proof fn lemma_refute_multi_isa_confusion_or_empty_slice(
    genesis_anchored: bool,
    all_code_bound: bool,
    x86_wire_id: u32,
    aarch64_wire_id: u32,
    riscv64_wire_id: u32,
    x86_code_slice: Seq<u8>,
    aarch64_code_slice: Seq<u8>,
    riscv64_code_slice: Seq<u8>,
    x86_spec_id: Seq<u8>,
    aarch64_spec_id: Seq<u8>,
    riscv64_spec_id: Seq<u8>,
)
    requires
        !spec_x86_wire_id_valid(x86_wire_id)
            || aarch64_wire_id != OUROBOROS_ISA_WIRE_AARCH64
            || riscv64_wire_id != OUROBOROS_ISA_WIRE_RISCV64
            || x86_wire_id == aarch64_wire_id
            || x86_wire_id == riscv64_wire_id
            || aarch64_wire_id == riscv64_wire_id
            || x86_code_slice.len() == 0
            || aarch64_code_slice.len() == 0
            || riscv64_code_slice.len() == 0,
    ensures
        !spec_ouroboros_multi_isa_parity_ok(
            genesis_anchored,
            all_code_bound,
            x86_wire_id,
            aarch64_wire_id,
            riscv64_wire_id,
            x86_code_slice,
            aarch64_code_slice,
            riscv64_code_slice,
            x86_spec_id,
            aarch64_spec_id,
            riscv64_spec_id,
        ),
{
}

pub closed spec fn spec_manifest_root_witness_node_count(w: OuroborosManifestRootWitness) -> u32 {
    w.node_count
}

pub closed spec fn spec_manifest_root_witness_min_required_nodes(
    w: OuroborosManifestRootWitness,
) -> u32 {
    w.min_required_nodes
}

pub closed spec fn spec_manifest_root_witness_root(w: OuroborosManifestRootWitness) -> [u8; 32] {
    w.root_merkle_blake3
}

pub closed spec fn spec_manifest_root_witness_all_nodes_admitted(
    w: OuroborosManifestRootWitness,
) -> bool {
    w.all_nodes_admitted
}

/// Exact Ouroboros manifest Merkle root verification predicate:
/// 1. Positive minimum required node floor (`min_required_nodes > 0`),
/// 2. Actual node count meets or exceeds minimum required nodes (`actual_node_count >= min_required_nodes`),
/// 3. Exact agreement between actual and expected node counts (`actual_node_count == expected_node_count`),
/// 4. Every node in the manifest is admitted (`all_nodes_admitted == true`),
/// 5. Exact 32-byte equality between `computed_root` and `claimed_root`.
pub open spec fn spec_ouroboros_manifest_merkle_root_ok(
    expected_node_count: u32,
    actual_node_count: u32,
    min_required_nodes: u32,
    computed_root: Seq<u8>,
    claimed_root: Seq<u8>,
    all_nodes_admitted: bool,
) -> bool {
    min_required_nodes > 0u32
        && actual_node_count >= min_required_nodes
        && actual_node_count == expected_node_count
        && all_nodes_admitted
        && computed_root == claimed_root
}

/// Constructive refutation: any manifest missing a node (`actual_node_count < expected_node_count`),
/// below the minimum node floor (`actual_node_count < min_required_nodes`), or with a zero
/// minimum floor (`min_required_nodes == 0`) NEVER satisfies Ouroboros manifest Merkle root
/// verification and can NEVER mint `OuroborosManifestRootWitness`.
pub proof fn lemma_ouroboros_manifest_missing_node_refuted(
    expected_node_count: u32,
    actual_node_count: u32,
    min_required_nodes: u32,
    computed_root: Seq<u8>,
    claimed_root: Seq<u8>,
    all_nodes_admitted: bool,
)
    requires
        actual_node_count < expected_node_count
            || actual_node_count < min_required_nodes
            || min_required_nodes == 0u32,
    ensures
        !spec_ouroboros_manifest_merkle_root_ok(
            expected_node_count,
            actual_node_count,
            min_required_nodes,
            computed_root,
            claimed_root,
            all_nodes_admitted,
        ),
{
}

} // verus!

/// Verus-verified constant-time byte-slice equality (no early exit once lengths match).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (a@ == b@),
    )
)]
pub fn ct_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff: u8 = 0u8;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            0 <= i <= a@.len(),
            (diff == 0u8) <==> (forall|k: int| 0 <= k < i as int ==> #[trigger] a@[k] == b@[k]),
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        let next_diff = diff | (a[i] ^ b[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_ct_bytes_or_xor_zero_iff(diff, a@[i as int], b@[i as int]);
        }
        diff = next_diff;
        i = i + 1;
    }
    let eq = diff == 0u8;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(eq <==> (a@ =~= b@));
        assert((a@ =~= b@) <==> (a@ == b@));
    }
    eq
}

/// Verus-verified Genesis C1/C2 delta code-binding verifier.
///
/// Proves bidirectionally that `Ok(GenesisCodeBoundWitness)` is minted IFF:
/// 1. `container_header` has exact `.npkg` v3 single-container magic (`NPKG\x03\x00\x00\x00`),
/// 2. `shipped_symbol_bytes` is non-empty,
/// 3. `dev_key_rejected == true`,
/// 4. `thm_references_code_def == true`,
/// 5. `decoded_def_code_bytes` equals `shipped_symbol_bytes` in constant time, and
/// 6. `observed_meaning_closure_blake3` equals `expected_meaning_closure_blake3` in constant time.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_genesis_delta_code_binding_ok(
                container_header@,
                shipped_symbol_bytes@,
                decoded_def_code_bytes@,
                thm_references_code_def,
                observed_meaning_closure_blake3@,
                expected_meaning_closure_blake3@,
                dev_key_rejected,
            ),
            match res {
                Ok(w) =>
                    spec_genesis_delta_code_binding_ok(
                        container_header@,
                        shipped_symbol_bytes@,
                        decoded_def_code_bytes@,
                        thm_references_code_def,
                        observed_meaning_closure_blake3@,
                        expected_meaning_closure_blake3@,
                        dev_key_rejected,
                    )
                    && spec_genesis_witness_code_len(w) == shipped_symbol_bytes@.len()
                    && spec_genesis_witness_meaning_closure(w) == *observed_meaning_closure_blake3
                    && spec_genesis_witness_thm_refs_code(w)
                    && spec_genesis_witness_dev_key_rejected(w)
                    && spec_genesis_witness_single_container(w),
                Err(_) => !spec_genesis_delta_code_binding_ok(
                    container_header@,
                    shipped_symbol_bytes@,
                    decoded_def_code_bytes@,
                    thm_references_code_def,
                    observed_meaning_closure_blake3@,
                    expected_meaning_closure_blake3@,
                    dev_key_rejected,
                ),
            },
    )
)]
pub fn verify_genesis_delta_code_binding(
    container_header: &[u8],
    shipped_symbol_bytes: &[u8],
    decoded_def_code_bytes: &[u8],
    thm_references_code_def: bool,
    observed_meaning_closure_blake3: &[u8; 32],
    expected_meaning_closure_blake3: &[u8; 32],
    dev_key_rejected: bool,
) -> Result<GenesisCodeBoundWitness, OuroborosBindingError> {
    match validate_single_executable_container_magic(container_header) {
        Ok(()) => {}
        Err(_) => return Err(OuroborosBindingError::NonNpkgV3Container),
    }
    if shipped_symbol_bytes.len() == 0usize {
        return Err(OuroborosBindingError::EmptyShippedCode);
    }
    if !dev_key_rejected {
        return Err(OuroborosBindingError::DevKeyNotRejected);
    }
    if !thm_references_code_def {
        return Err(OuroborosBindingError::CodeDefNotReferenced);
    }
    if !ct_bytes_eq(decoded_def_code_bytes, shipped_symbol_bytes) {
        return Err(OuroborosBindingError::CodeBytesMismatch);
    }
    if !ct_eq_32(observed_meaning_closure_blake3, expected_meaning_closure_blake3) {
        return Err(OuroborosBindingError::MeaningClosureMismatch);
    }
    Ok(GenesisCodeBoundWitness {
        code_len: shipped_symbol_bytes.len(),
        meaning_closure_blake3: *observed_meaning_closure_blake3,
        thm_references_code_def: true,
        dev_key_rejected: true,
        single_container_npkg_v3: true,
    })
}

/// Verus-verified well-founded Ouroboros generation-refinement verifier.
///
/// Proves bidirectionally that `Ok(OuroborosStepWitness)` is minted IFF `genesis_anchored`,
/// `gen_new > gen_old`, constant-time `spec_id_new == spec_id_old`,
/// `stack_new <= stack_old && stack_new <= abi_stack_cap`,
/// `ct_new >= ct_old && ct_new >= min_ct`, and `steps_new <= steps_old`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ouroboros_step_refinement_ok(
                genesis_anchored,
                gen_old,
                gen_new,
                spec_id_old@,
                spec_id_new@,
                stack_old,
                stack_new,
                abi_stack_cap,
                ct_old,
                ct_new,
                min_ct,
                steps_old,
                steps_new,
            ),
            match res {
                Ok(w) =>
                    spec_ouroboros_step_refinement_ok(
                        genesis_anchored,
                        gen_old,
                        gen_new,
                        spec_id_old@,
                        spec_id_new@,
                        stack_old,
                        stack_new,
                        abi_stack_cap,
                        ct_old,
                        ct_new,
                        min_ct,
                        steps_old,
                        steps_new,
                    )
                    && spec_step_witness_gen_old(w) == gen_old
                    && spec_step_witness_gen_new(w) == gen_new
                    && spec_step_witness_spec_id(w) == *spec_id_new
                    && spec_step_witness_stack_bytes(w) == stack_new
                    && spec_step_witness_ct_level(w) == ct_new
                    && spec_step_witness_step_bound(w) == steps_new
                    && spec_step_witness_genesis_anchored(w),
                Err(_) => !spec_ouroboros_step_refinement_ok(
                    genesis_anchored,
                    gen_old,
                    gen_new,
                    spec_id_old@,
                    spec_id_new@,
                    stack_old,
                    stack_new,
                    abi_stack_cap,
                    ct_old,
                    ct_new,
                    min_ct,
                    steps_old,
                    steps_new,
                ),
            },
    )
)]
pub fn verify_ouroboros_step_refinement(
    genesis_anchored: bool,
    gen_old: u64,
    gen_new: u64,
    spec_id_old: &[u8; 32],
    spec_id_new: &[u8; 32],
    stack_old: u64,
    stack_new: u64,
    abi_stack_cap: u64,
    ct_old: u8,
    ct_new: u8,
    min_ct: u8,
    steps_old: u64,
    steps_new: u64,
) -> Result<OuroborosStepWitness, OuroborosBindingError> {
    if !genesis_anchored {
        return Err(OuroborosBindingError::UnanchoredCircularBootstrap);
    }
    if gen_new <= gen_old {
        return Err(OuroborosBindingError::GenerationNotMonotone);
    }
    if !ct_eq_32(spec_id_new, spec_id_old) {
        return Err(OuroborosBindingError::SpecIdMismatch);
    }
    if stack_new > stack_old {
        return Err(OuroborosBindingError::StackWidened);
    }
    if stack_new > abi_stack_cap {
        return Err(OuroborosBindingError::StackExceedsAbiCap);
    }
    if ct_new < ct_old {
        return Err(OuroborosBindingError::CtLevelDowngraded);
    }
    if ct_new < min_ct {
        return Err(OuroborosBindingError::CtLevelBelowMinimum);
    }
    if steps_new > steps_old {
        return Err(OuroborosBindingError::StepBoundRegressed);
    }
    Ok(OuroborosStepWitness {
        gen_old,
        gen_new,
        spec_id: *spec_id_new,
        stack_bytes: stack_new,
        ct_level: ct_new,
        step_bound: steps_new,
        genesis_anchored: true,
    })
}

/// Verus-verified 4-way Ouroboros fixed-point verifier.
///
/// Proves bidirectionally that `Ok(OuroborosFixedPointWitness)` is minted IFF `genesis_anchored`,
/// `self_admitted`, `stage0_rc == 0 && verus_self_rc == 0 && x86_rc == 0 && wasm_rc == 0`,
/// and `x86_digest == wasm_digest`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ouroboros_four_way_fixedpoint_ok(
                genesis_anchored,
                self_admitted,
                stage0_rc,
                verus_self_rc,
                x86_rc,
                wasm_rc,
                x86_digest,
                wasm_digest,
            ),
            match res {
                Ok(w) =>
                    spec_ouroboros_four_way_fixedpoint_ok(
                        genesis_anchored,
                        self_admitted,
                        stage0_rc,
                        verus_self_rc,
                        x86_rc,
                        wasm_rc,
                        x86_digest,
                        wasm_digest,
                    )
                    && spec_fp_witness_genesis_anchored(w)
                    && spec_fp_witness_self_admitted(w)
                    && spec_fp_witness_digest(w) == x86_digest,
                Err(_) => !spec_ouroboros_four_way_fixedpoint_ok(
                    genesis_anchored,
                    self_admitted,
                    stage0_rc,
                    verus_self_rc,
                    x86_rc,
                    wasm_rc,
                    x86_digest,
                    wasm_digest,
                ),
            },
    )
)]
pub fn verify_ouroboros_four_way_fixedpoint(
    genesis_anchored: bool,
    self_admitted: bool,
    stage0_rc: i64,
    verus_self_rc: i64,
    x86_rc: i64,
    wasm_rc: i64,
    x86_digest: u64,
    wasm_digest: u64,
) -> Result<OuroborosFixedPointWitness, OuroborosBindingError> {
    if !genesis_anchored {
        return Err(OuroborosBindingError::UnanchoredCircularBootstrap);
    }
    if !self_admitted {
        return Err(OuroborosBindingError::NotSelfAdmitted);
    }
    if stage0_rc != 0i64 {
        return Err(OuroborosBindingError::Stage0NonZeroRc);
    }
    if verus_self_rc != 0i64 {
        return Err(OuroborosBindingError::VerusSelfNonZeroRc);
    }
    if x86_rc != 0i64 {
        return Err(OuroborosBindingError::X86NonZeroRc);
    }
    if wasm_rc != 0i64 {
        return Err(OuroborosBindingError::WasmNonZeroRc);
    }
    if x86_digest != wasm_digest {
        return Err(OuroborosBindingError::CrossIsaDigestDivergence);
    }
    Ok(OuroborosFixedPointWitness {
        genesis_anchored: true,
        self_admitted: true,
        fixedpoint_digest: x86_digest,
    })
}

/// Verus-verified 14-node Ouroboros Store DAG chain composition verifier.
///
/// Proves bidirectionally that `Ok(OuroborosDagChainWitness)` is minted IFF `genesis_anchored`,
/// `all_npkg_v3`, `all_code_bound`, `node_count >= 14`, `parent_reproofs_required == 0`,
/// `total_stack_new <= total_stack_old && total_stack_new <= abi_stack_cap`,
/// `total_steps_new <= total_steps_old`, and `min_ct_new >= min_ct_old && min_ct_new >= required_ct`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ouroboros_dag_chain_composition_ok(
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
            ),
            match res {
                Ok(w) =>
                    spec_ouroboros_dag_chain_composition_ok(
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
                    && spec_dag_chain_witness_node_count(w) == node_count
                    && spec_dag_chain_witness_node_count(w) >= OUROBOROS_DAG_MIN_NODES
                    && spec_dag_chain_witness_total_stack_bytes(w) == total_stack_new
                    && spec_dag_chain_witness_total_steps(w) == total_steps_new
                    && spec_dag_chain_witness_min_ct_level(w) == min_ct_new
                    && spec_dag_chain_witness_parent_reproofs_required(w) == 0u32
                    && spec_dag_chain_witness_genesis_anchored(w),
                Err(_) => !spec_ouroboros_dag_chain_composition_ok(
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
                ),
            },
    )
)]
pub fn verify_ouroboros_dag_chain_composition(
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
) -> Result<OuroborosDagChainWitness, OuroborosDagChainError> {
    if !genesis_anchored {
        return Err(OuroborosDagChainError::UnanchoredCircularBootstrap);
    }
    if !all_npkg_v3 {
        return Err(OuroborosDagChainError::NonNpkgV3Container);
    }
    if !all_code_bound {
        return Err(OuroborosDagChainError::NotCodeBound);
    }
    if node_count < OUROBOROS_DAG_MIN_NODES {
        return Err(OuroborosDagChainError::InsufficientDagNodes);
    }
    if parent_reproofs_required != 0u32 {
        return Err(OuroborosDagChainError::NonZeroParentReproofs);
    }
    if total_stack_new > total_stack_old {
        return Err(OuroborosDagChainError::TotalStackWidened);
    }
    if total_stack_new > abi_stack_cap {
        return Err(OuroborosDagChainError::TotalStackExceedsAbiCap);
    }
    if total_steps_new > total_steps_old {
        return Err(OuroborosDagChainError::TotalStepsRegressed);
    }
    if min_ct_new < min_ct_old {
        return Err(OuroborosDagChainError::MinCtLevelDowngraded);
    }
    if min_ct_new < required_ct {
        return Err(OuroborosDagChainError::MinCtLevelBelowRequired);
    }
    Ok(OuroborosDagChainWitness {
        node_count,
        total_stack_bytes: total_stack_new,
        total_steps: total_steps_new,
        min_ct_level: min_ct_new,
        parent_reproofs_required: 0u32,
        genesis_anchored: true,
    })
}

/// Verus-verified cross-ISA (`x86_64`/`aarch64`/`riscv64`) multi-ISA parity verifier.
///
/// Proves bidirectionally that `Ok(OuroborosMultiIsaWitness)` is minted IFF `genesis_anchored`,
/// `all_code_bound`, `x86_wire_id` in `{1, 2, 3}`, `aarch64_wire_id == 4`, `riscv64_wire_id == 6`,
/// wire IDs are pairwise distinct, all 3 code slices are non-empty, and all 3 `spec_id` digests
/// are equal in constant time (`ct_bytes_eq`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ouroboros_multi_isa_parity_ok(
                genesis_anchored,
                all_code_bound,
                x86_wire_id,
                aarch64_wire_id,
                riscv64_wire_id,
                x86_code_slice@,
                aarch64_code_slice@,
                riscv64_code_slice@,
                x86_spec_id@,
                aarch64_spec_id@,
                riscv64_spec_id@,
            ),
            match res {
                Ok(w) =>
                    spec_ouroboros_multi_isa_parity_ok(
                        genesis_anchored,
                        all_code_bound,
                        x86_wire_id,
                        aarch64_wire_id,
                        riscv64_wire_id,
                        x86_code_slice@,
                        aarch64_code_slice@,
                        riscv64_code_slice@,
                        x86_spec_id@,
                        aarch64_spec_id@,
                        riscv64_spec_id@,
                    )
                    && spec_multi_isa_witness_spec_id(w) == *x86_spec_id
                    && spec_multi_isa_witness_isa_count(w) == OUROBOROS_MULTI_ISA_COUNT
                    && spec_multi_isa_witness_x86_wire_id(w) == x86_wire_id
                    && spec_multi_isa_witness_aarch64_wire_id(w) == OUROBOROS_ISA_WIRE_AARCH64
                    && spec_multi_isa_witness_riscv64_wire_id(w) == OUROBOROS_ISA_WIRE_RISCV64,
                Err(_) => !spec_ouroboros_multi_isa_parity_ok(
                    genesis_anchored,
                    all_code_bound,
                    x86_wire_id,
                    aarch64_wire_id,
                    riscv64_wire_id,
                    x86_code_slice@,
                    aarch64_code_slice@,
                    riscv64_code_slice@,
                    x86_spec_id@,
                    aarch64_spec_id@,
                    riscv64_spec_id@,
                ),
            },
    )
)]
pub fn verify_ouroboros_multi_isa_parity(
    genesis_anchored: bool,
    all_code_bound: bool,
    x86_wire_id: u32,
    aarch64_wire_id: u32,
    riscv64_wire_id: u32,
    x86_code_slice: &[u8],
    aarch64_code_slice: &[u8],
    riscv64_code_slice: &[u8],
    x86_spec_id: &[u8; 32],
    aarch64_spec_id: &[u8; 32],
    riscv64_spec_id: &[u8; 32],
) -> Result<OuroborosMultiIsaWitness, OuroborosMultiIsaError> {
    if !genesis_anchored {
        return Err(OuroborosMultiIsaError::UnanchoredCircularBootstrap);
    }
    if !all_code_bound {
        return Err(OuroborosMultiIsaError::NotCodeBound);
    }
    if x86_wire_id == aarch64_wire_id
        || x86_wire_id == riscv64_wire_id
        || aarch64_wire_id == riscv64_wire_id
    {
        return Err(OuroborosMultiIsaError::DuplicateIsaWireId);
    }
    if x86_wire_id != OUROBOROS_ISA_WIRE_X86_AVX512VL
        && x86_wire_id != OUROBOROS_ISA_WIRE_X86_AVX2
        && x86_wire_id != OUROBOROS_ISA_WIRE_X86_BASELINE
    {
        return Err(OuroborosMultiIsaError::InvalidX86WireId);
    }
    if aarch64_wire_id != OUROBOROS_ISA_WIRE_AARCH64 {
        return Err(OuroborosMultiIsaError::InvalidAarch64WireId);
    }
    if riscv64_wire_id != OUROBOROS_ISA_WIRE_RISCV64 {
        return Err(OuroborosMultiIsaError::InvalidRiscv64WireId);
    }
    if x86_code_slice.len() == 0usize {
        return Err(OuroborosMultiIsaError::EmptyX86CodeSlice);
    }
    if aarch64_code_slice.len() == 0usize {
        return Err(OuroborosMultiIsaError::EmptyAarch64CodeSlice);
    }
    if riscv64_code_slice.len() == 0usize {
        return Err(OuroborosMultiIsaError::EmptyRiscv64CodeSlice);
    }
    if !ct_bytes_eq(x86_spec_id.as_slice(), aarch64_spec_id.as_slice()) {
        return Err(OuroborosMultiIsaError::SpecIdMismatch);
    }
    if !ct_bytes_eq(x86_spec_id.as_slice(), riscv64_spec_id.as_slice()) {
        return Err(OuroborosMultiIsaError::SpecIdMismatch);
    }
    Ok(OuroborosMultiIsaWitness {
        spec_id: *x86_spec_id,
        isa_count: OUROBOROS_MULTI_ISA_COUNT,
        x86_wire_id,
        aarch64_wire_id: OUROBOROS_ISA_WIRE_AARCH64,
        riscv64_wire_id: OUROBOROS_ISA_WIRE_RISCV64,
    })
}

/// Verus-verified Ouroboros manifest Merkle root verifier.
///
/// Proves bidirectionally that `Ok(OuroborosManifestRootWitness)` is minted IFF
/// `min_required_nodes > 0`, `actual_node_count >= min_required_nodes`,
/// `actual_node_count == expected_node_count`, `all_nodes_admitted`, and
/// constant-time `computed_root == claimed_root` (`ct_eq_32`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_ouroboros_manifest_merkle_root_ok(
                expected_node_count,
                actual_node_count,
                min_required_nodes,
                computed_root@,
                claimed_root@,
                all_nodes_admitted,
            ),
            match res {
                Ok(w) =>
                    spec_ouroboros_manifest_merkle_root_ok(
                        expected_node_count,
                        actual_node_count,
                        min_required_nodes,
                        computed_root@,
                        claimed_root@,
                        all_nodes_admitted,
                    )
                    && spec_manifest_root_witness_node_count(w) == actual_node_count
                    && spec_manifest_root_witness_node_count(w) == expected_node_count
                    && spec_manifest_root_witness_min_required_nodes(w) == min_required_nodes
                    && spec_manifest_root_witness_root(w) == computed_root
                    && spec_manifest_root_witness_all_nodes_admitted(w),
                Err(_) => !spec_ouroboros_manifest_merkle_root_ok(
                    expected_node_count,
                    actual_node_count,
                    min_required_nodes,
                    computed_root@,
                    claimed_root@,
                    all_nodes_admitted,
                ),
            },
    )
)]
pub fn verify_ouroboros_manifest_merkle_root(
    expected_node_count: u32,
    actual_node_count: u32,
    min_required_nodes: u32,
    computed_root: [u8; 32],
    claimed_root: [u8; 32],
    all_nodes_admitted: bool,
) -> Result<OuroborosManifestRootWitness, OuroborosBindingError> {
    if min_required_nodes == 0u32 {
        return Err(OuroborosBindingError::ManifestMinNodesZero);
    }
    if actual_node_count < min_required_nodes {
        return Err(OuroborosBindingError::ManifestInsufficientNodes);
    }
    if actual_node_count != expected_node_count {
        return Err(OuroborosBindingError::ManifestNodeCountMismatch);
    }
    if !all_nodes_admitted {
        return Err(OuroborosBindingError::ManifestNodesNotAdmitted);
    }
    if !ct_eq_32(&computed_root, &claimed_root) {
        return Err(OuroborosBindingError::ManifestMerkleRootMismatch);
    }
    Ok(OuroborosManifestRootWitness {
        node_count: actual_node_count,
        min_required_nodes,
        root_merkle_blake3: computed_root,
        all_nodes_admitted: true,
    })
}
