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
