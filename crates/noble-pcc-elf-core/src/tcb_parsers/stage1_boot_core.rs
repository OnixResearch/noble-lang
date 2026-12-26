//! Verus-verified `#![no_std]` Stage-1 Boot Kernel Admission Policy, Sealed RX Dispatch Frame
//! Policy, and Atomic Hot-Swap Cutover Policy Core.
//!
//! Shifts Noble's Stage-0 -> Stage-1 self-hosted `.npkg` v3 TCB boot, sealed RX dispatch,
//! and atomic hot-swap cutover invariants left into Verus SMT proofs:
//! - Stage-1 kernel admission policy: valid closed Stage-1 role ID
//!   (`STAGE1_MIN_ROLE_ID (1) <= role_id <= STAGE1_MAX_ROLE_ID (5)`), strict `.npkg` v3
//!   enforcement (`strict_npkg_v3_only`), admitted code-bound authority
//!   (`admitted_code_bound_auth`), non-zero code digest (`code_digest_nonzero`), bounded
//!   non-empty kernel machine code (`1 <= code_len <= STAGE1_MAX_CODE_BYTES (262_144)`), and
//!   at least one genesis witness (`genesis_witness_count >= 1`).
//! - Stage-1 sealed RX dispatch frame policy: valid closed Stage-1 role ID (`1..=5`), active
//!   RX seal (`rx_sealed_active`), read-only `%io` immutability (`io_read_only_unchanged`),
//!   bounded input length (`in_len <= STAGE1_MAX_IO_BYTES (65_536)`), and valid bounded
//!   non-empty output buffer (`1 <= min_out_len <= out_len <= STAGE1_MAX_IO_BYTES (65_536)`).
//! - Stage-1 hot-swap cutover policy: valid closed Stage-1 role ID (`1..=5`) preserved
//!   identically across cutover (`new_role_id == old_role_id`), strict overflow-free `+1`
//!   monotonic generation step (`old_generation < u64::MAX` and
//!   `new_generation == old_generation + 1`), prior RX region revoked and guard-unmapped
//!   (`old_revoked_guard_unmapped`), replacement region RX-sealed and admitted
//!   (`new_rx_sealed_admitted`), and bounded non-empty replacement kernel machine code
//!   (`1 <= new_code_len <= STAGE1_MAX_CODE_BYTES (262_144)`).
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Minimum valid Stage-1 self-hosted TCB role identifier (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE1_MIN_ROLE_ID: u8 = 1u8;

/// Maximum valid Stage-1 self-hosted TCB role identifier (`5`: covers `NpkgV3HeaderCheck`,
/// `Nld1HeaderCheck`, `CicPolicyGate`, `LmsEnvelopeGate`, and `NssaDefInitGate`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE1_MAX_ROLE_ID: u8 = 5u8;

/// Maximum permitted Stage-1 kernel machine-code length in bytes (`262_144` = 256 KiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE1_MAX_CODE_BYTES: u64 = 262_144u64;

/// Maximum permitted Stage-1 sealed RX dispatch `%in`/`%out` frame length in bytes
/// (`65_536` = 64 KiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const STAGE1_MAX_IO_BYTES: u64 = 65_536u64;

/// Closed fail-closed error enum for Stage-1 kernel admission, sealed RX dispatch frame,
/// and atomic hot-swap cutover verification checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreStage1BootError {
    InvalidRoleId,
    StrictNpkgV3Required,
    UnadmittedCodeBoundAuth,
    ZeroCodeDigest,
    EmptyKernelCode,
    KernelCodeTooLarge,
    MissingGenesisWitness,
    RxSealInactive,
    ReadOnlyIoMutated,
    InputFrameTooLarge,
    ZeroMinOutputLen,
    OutputFrameTooSmall,
    OutputFrameTooLarge,
    RoleIdMismatch,
    GenerationOverflow,
    NonMonotonicGeneration,
    OldRegionNotRevokedOrUnmapped,
    NewRegionNotRxSealedAdmitted,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_stage1_kernel_admission_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stage1_boot_core::VerifiedStage1KernelWitness;
/// let _forged = VerifiedStage1KernelWitness {
///     role_id: 1,
///     code_len: 512,
///     genesis_witness_count: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stage1_boot_core::VerifiedStage1KernelWitness;
/// let _forged_invalid = VerifiedStage1KernelWitness {
///     role_id: 0,
///     code_len: 0,
///     genesis_witness_count: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedStage1KernelWitness {
    role_id: u8,
    code_len: u64,
    genesis_witness_count: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedStage1KernelWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_kernel_witness_role_id(*self))
    )]
    pub const fn role_id(&self) -> u8 {
        self.role_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_kernel_witness_code_len(*self))
    )]
    pub const fn code_len(&self) -> u64 {
        self.code_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_kernel_witness_genesis_witness_count(*self))
    )]
    pub const fn genesis_witness_count(&self) -> u32 {
        self.genesis_witness_count
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_stage1_dispatch_frame_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stage1_boot_core::VerifiedStage1DispatchWitness;
/// let _forged = VerifiedStage1DispatchWitness {
///     role_id: 2,
///     in_len: 256,
///     out_len: 64,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stage1_boot_core::VerifiedStage1DispatchWitness;
/// let _forged_oob = VerifiedStage1DispatchWitness {
///     role_id: 99,
///     in_len: u64::MAX,
///     out_len: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedStage1DispatchWitness {
    role_id: u8,
    in_len: u64,
    out_len: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedStage1DispatchWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_dispatch_witness_role_id(*self))
    )]
    pub const fn role_id(&self) -> u8 {
        self.role_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_dispatch_witness_in_len(*self))
    )]
    pub const fn in_len(&self) -> u64 {
        self.in_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_dispatch_witness_out_len(*self))
    )]
    pub const fn out_len(&self) -> u64 {
        self.out_len
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_stage1_hotswap_cutover_policy`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stage1_boot_core::VerifiedStage1CutoverWitness;
/// let _forged = VerifiedStage1CutoverWitness {
///     role_id: 3,
///     new_generation: 2,
///     new_code_len: 1024,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::stage1_boot_core::VerifiedStage1CutoverWitness;
/// let _forged_rollback = VerifiedStage1CutoverWitness {
///     role_id: 0,
///     new_generation: 0,
///     new_code_len: 0,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedStage1CutoverWitness {
    role_id: u8,
    new_generation: u64,
    new_code_len: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedStage1CutoverWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_cutover_witness_role_id(*self))
    )]
    pub const fn role_id(&self) -> u8 {
        self.role_id
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_cutover_witness_new_generation(*self))
    )]
    pub const fn new_generation(&self) -> u64 {
        self.new_generation
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_stage1_cutover_witness_new_code_len(*self))
    )]
    pub const fn new_code_len(&self) -> u64 {
        self.new_code_len
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_stage1_kernel_witness_role_id(w: VerifiedStage1KernelWitness) -> u8 {
    w.role_id
}

pub closed spec fn spec_stage1_kernel_witness_code_len(w: VerifiedStage1KernelWitness) -> u64 {
    w.code_len
}

pub closed spec fn spec_stage1_kernel_witness_genesis_witness_count(
    w: VerifiedStage1KernelWitness,
) -> u32 {
    w.genesis_witness_count
}

pub closed spec fn spec_stage1_dispatch_witness_role_id(w: VerifiedStage1DispatchWitness) -> u8 {
    w.role_id
}

pub closed spec fn spec_stage1_dispatch_witness_in_len(w: VerifiedStage1DispatchWitness) -> u64 {
    w.in_len
}

pub closed spec fn spec_stage1_dispatch_witness_out_len(w: VerifiedStage1DispatchWitness) -> u64 {
    w.out_len
}

pub closed spec fn spec_stage1_cutover_witness_role_id(w: VerifiedStage1CutoverWitness) -> u8 {
    w.role_id
}

pub closed spec fn spec_stage1_cutover_witness_new_generation(
    w: VerifiedStage1CutoverWitness,
) -> u64 {
    w.new_generation
}

pub closed spec fn spec_stage1_cutover_witness_new_code_len(
    w: VerifiedStage1CutoverWitness,
) -> u64 {
    w.new_code_len
}

/// Complete Stage-1 kernel admission validity predicate: closed role ID `1..=5`, strict
/// `.npkg` v3 enforcement, admitted code-bound authority, non-zero code digest, bounded
/// non-empty machine code (`1..=262_144`), and non-zero genesis witness count.
pub open spec fn spec_stage1_kernel_admission_policy_valid(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
) -> bool {
    role_id >= STAGE1_MIN_ROLE_ID
        && role_id <= STAGE1_MAX_ROLE_ID
        && strict_npkg_v3_only
        && admitted_code_bound_auth
        && code_digest_nonzero
        && code_len >= 1u64
        && code_len <= STAGE1_MAX_CODE_BYTES
        && genesis_witness_count >= 1u32
}

/// Complete Stage-1 sealed RX dispatch frame validity predicate: closed role ID `1..=5`,
/// active RX seal, read-only `%io` unchanged, bounded input (`<= 65_536`), and bounded
/// non-empty output satisfying `1 <= min_out_len <= out_len <= 65_536`.
pub open spec fn spec_stage1_dispatch_frame_policy_valid(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
) -> bool {
    role_id >= STAGE1_MIN_ROLE_ID
        && role_id <= STAGE1_MAX_ROLE_ID
        && rx_sealed_active
        && io_read_only_unchanged
        && in_len <= STAGE1_MAX_IO_BYTES
        && min_out_len >= 1u64
        && out_len >= min_out_len
        && out_len <= STAGE1_MAX_IO_BYTES
}

/// Complete Stage-1 atomic hot-swap cutover validity predicate: closed identical role ID
/// `1..=5`, strict overflow-free `+1` generation monotonicity, prior RX region revoked and
/// guard-unmapped, replacement region RX-sealed and admitted, and bounded non-empty
/// replacement machine code (`1..=262_144`).
pub open spec fn spec_stage1_hotswap_cutover_policy_valid(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
) -> bool {
    old_role_id >= STAGE1_MIN_ROLE_ID
        && old_role_id <= STAGE1_MAX_ROLE_ID
        && new_role_id == old_role_id
        && old_generation < u64::MAX
        && (new_generation as int) == (old_generation as int) + 1
        && old_revoked_guard_unmapped
        && new_rx_sealed_admitted
        && new_code_len >= 1u64
        && new_code_len <= STAGE1_MAX_CODE_BYTES
}

/// Universal refutation: any Stage-1 role ID outside `STAGE1_MIN_ROLE_ID..=STAGE1_MAX_ROLE_ID`
/// (`1..=5`) NEVER satisfies [`spec_stage1_kernel_admission_policy_valid`] and can NEVER mint
/// [`VerifiedStage1KernelWitness`].
pub proof fn lemma_stage1_kernel_invalid_role_id_rejected(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
)
    requires
        role_id < STAGE1_MIN_ROLE_ID || role_id > STAGE1_MAX_ROLE_ID,
    ensures
        !spec_stage1_kernel_admission_policy_valid(
            role_id,
            strict_npkg_v3_only,
            admitted_code_bound_auth,
            code_digest_nonzero,
            code_len,
            genesis_witness_count,
        ),
{
}

/// Universal refutation: any kernel admission without strict `.npkg` v3 enforcement
/// (`!strict_npkg_v3_only`) NEVER satisfies [`spec_stage1_kernel_admission_policy_valid`]
/// and can NEVER mint [`VerifiedStage1KernelWitness`].
pub proof fn lemma_stage1_kernel_non_strict_policy_rejected(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
)
    requires
        !strict_npkg_v3_only,
    ensures
        !spec_stage1_kernel_admission_policy_valid(
            role_id,
            strict_npkg_v3_only,
            admitted_code_bound_auth,
            code_digest_nonzero,
            code_len,
            genesis_witness_count,
        ),
{
}

/// Universal refutation: any kernel lacking admitted code-bound authority
/// (`!admitted_code_bound_auth`) NEVER satisfies
/// [`spec_stage1_kernel_admission_policy_valid`] and can NEVER mint
/// [`VerifiedStage1KernelWitness`].
pub proof fn lemma_stage1_kernel_unadmitted_auth_rejected(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
)
    requires
        !admitted_code_bound_auth,
    ensures
        !spec_stage1_kernel_admission_policy_valid(
            role_id,
            strict_npkg_v3_only,
            admitted_code_bound_auth,
            code_digest_nonzero,
            code_len,
            genesis_witness_count,
        ),
{
}

/// Universal refutation: any kernel with an all-zero code digest (`!code_digest_nonzero`)
/// NEVER satisfies [`spec_stage1_kernel_admission_policy_valid`] and can NEVER mint
/// [`VerifiedStage1KernelWitness`].
pub proof fn lemma_stage1_kernel_zero_code_digest_rejected(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
)
    requires
        !code_digest_nonzero,
    ensures
        !spec_stage1_kernel_admission_policy_valid(
            role_id,
            strict_npkg_v3_only,
            admitted_code_bound_auth,
            code_digest_nonzero,
            code_len,
            genesis_witness_count,
        ),
{
}

/// Universal refutation: any empty (`0`) or oversized (`> STAGE1_MAX_CODE_BYTES`) kernel
/// machine-code length NEVER satisfies [`spec_stage1_kernel_admission_policy_valid`] and
/// can NEVER mint [`VerifiedStage1KernelWitness`].
pub proof fn lemma_stage1_kernel_invalid_code_len_rejected(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
)
    requires
        code_len == 0u64 || code_len > STAGE1_MAX_CODE_BYTES,
    ensures
        !spec_stage1_kernel_admission_policy_valid(
            role_id,
            strict_npkg_v3_only,
            admitted_code_bound_auth,
            code_digest_nonzero,
            code_len,
            genesis_witness_count,
        ),
{
}

/// Universal refutation: any kernel lacking at least one genesis witness
/// (`genesis_witness_count == 0`) NEVER satisfies
/// [`spec_stage1_kernel_admission_policy_valid`] and can NEVER mint
/// [`VerifiedStage1KernelWitness`].
pub proof fn lemma_stage1_kernel_missing_genesis_witness_rejected(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
)
    requires
        genesis_witness_count == 0u32,
    ensures
        !spec_stage1_kernel_admission_policy_valid(
            role_id,
            strict_npkg_v3_only,
            admitted_code_bound_auth,
            code_digest_nonzero,
            code_len,
            genesis_witness_count,
        ),
{
}

/// Soundness extraction: a valid Stage-1 kernel admission policy guarantees closed role ID
/// `1..=5`, strict `.npkg` v3 enforcement, admitted code-bound authority, non-zero code
/// digest, bounded non-empty machine code (`1..=262_144`), and `genesis_witness_count >= 1`.
pub proof fn lemma_stage1_kernel_admission_valid_implies_all_invariants(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
)
    requires
        spec_stage1_kernel_admission_policy_valid(
            role_id,
            strict_npkg_v3_only,
            admitted_code_bound_auth,
            code_digest_nonzero,
            code_len,
            genesis_witness_count,
        ),
    ensures
        role_id >= STAGE1_MIN_ROLE_ID,
        role_id <= STAGE1_MAX_ROLE_ID,
        strict_npkg_v3_only,
        admitted_code_bound_auth,
        code_digest_nonzero,
        code_len >= 1u64,
        code_len <= STAGE1_MAX_CODE_BYTES,
        genesis_witness_count >= 1u32,
{
}

/// Universal refutation: any dispatch with role ID outside `1..=5` NEVER satisfies
/// [`spec_stage1_dispatch_frame_policy_valid`] and can NEVER mint
/// [`VerifiedStage1DispatchWitness`].
pub proof fn lemma_stage1_dispatch_invalid_role_id_rejected(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
)
    requires
        role_id < STAGE1_MIN_ROLE_ID || role_id > STAGE1_MAX_ROLE_ID,
    ensures
        !spec_stage1_dispatch_frame_policy_valid(
            role_id,
            rx_sealed_active,
            io_read_only_unchanged,
            in_len,
            out_len,
            min_out_len,
        ),
{
}

/// Universal refutation: any dispatch against an unsealed or inactive RX region
/// (`!rx_sealed_active`) NEVER satisfies [`spec_stage1_dispatch_frame_policy_valid`] and
/// can NEVER mint [`VerifiedStage1DispatchWitness`].
pub proof fn lemma_stage1_dispatch_unsealed_rx_rejected(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
)
    requires
        !rx_sealed_active,
    ensures
        !spec_stage1_dispatch_frame_policy_valid(
            role_id,
            rx_sealed_active,
            io_read_only_unchanged,
            in_len,
            out_len,
            min_out_len,
        ),
{
}

/// Universal refutation: any dispatch that mutates read-only `%io`
/// (`!io_read_only_unchanged`) NEVER satisfies [`spec_stage1_dispatch_frame_policy_valid`]
/// and can NEVER mint [`VerifiedStage1DispatchWitness`].
pub proof fn lemma_stage1_dispatch_io_mutated_rejected(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
)
    requires
        !io_read_only_unchanged,
    ensures
        !spec_stage1_dispatch_frame_policy_valid(
            role_id,
            rx_sealed_active,
            io_read_only_unchanged,
            in_len,
            out_len,
            min_out_len,
        ),
{
}

/// Universal refutation: any input frame exceeding `STAGE1_MAX_IO_BYTES (65_536)` NEVER
/// satisfies [`spec_stage1_dispatch_frame_policy_valid`] and can NEVER mint
/// [`VerifiedStage1DispatchWitness`].
pub proof fn lemma_stage1_dispatch_input_too_large_rejected(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
)
    requires
        in_len > STAGE1_MAX_IO_BYTES,
    ensures
        !spec_stage1_dispatch_frame_policy_valid(
            role_id,
            rx_sealed_active,
            io_read_only_unchanged,
            in_len,
            out_len,
            min_out_len,
        ),
{
}

/// Universal refutation: any output frame with `min_out_len == 0`, `out_len < min_out_len`,
/// or `out_len > STAGE1_MAX_IO_BYTES` NEVER satisfies
/// [`spec_stage1_dispatch_frame_policy_valid`] and can NEVER mint
/// [`VerifiedStage1DispatchWitness`].
pub proof fn lemma_stage1_dispatch_invalid_output_bounds_rejected(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
)
    requires
        min_out_len == 0u64 || out_len < min_out_len || out_len > STAGE1_MAX_IO_BYTES,
    ensures
        !spec_stage1_dispatch_frame_policy_valid(
            role_id,
            rx_sealed_active,
            io_read_only_unchanged,
            in_len,
            out_len,
            min_out_len,
        ),
{
}

/// Soundness extraction: a valid Stage-1 dispatch frame policy guarantees closed role ID
/// `1..=5`, active RX seal, read-only `%io` immutability, bounded input (`<= 65_536`), and
/// bounded non-empty output (`1 <= min_out_len <= out_len <= 65_536`).
pub proof fn lemma_stage1_dispatch_frame_valid_implies_all_invariants(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
)
    requires
        spec_stage1_dispatch_frame_policy_valid(
            role_id,
            rx_sealed_active,
            io_read_only_unchanged,
            in_len,
            out_len,
            min_out_len,
        ),
    ensures
        role_id >= STAGE1_MIN_ROLE_ID,
        role_id <= STAGE1_MAX_ROLE_ID,
        rx_sealed_active,
        io_read_only_unchanged,
        in_len <= STAGE1_MAX_IO_BYTES,
        min_out_len >= 1u64,
        min_out_len <= STAGE1_MAX_IO_BYTES,
        out_len >= 1u64,
        out_len >= min_out_len,
        out_len <= STAGE1_MAX_IO_BYTES,
{
}

/// Universal refutation: any hot-swap cutover with an invalid role ID outside `1..=5` or
/// mismatched replacement role (`new_role_id != old_role_id`) NEVER satisfies
/// [`spec_stage1_hotswap_cutover_policy_valid`] and can NEVER mint
/// [`VerifiedStage1CutoverWitness`].
pub proof fn lemma_stage1_cutover_invalid_or_mismatched_role_rejected(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
)
    requires
        old_role_id < STAGE1_MIN_ROLE_ID
            || old_role_id > STAGE1_MAX_ROLE_ID
            || new_role_id != old_role_id,
    ensures
        !spec_stage1_hotswap_cutover_policy_valid(
            old_role_id,
            new_role_id,
            old_generation,
            new_generation,
            old_revoked_guard_unmapped,
            new_rx_sealed_admitted,
            new_code_len,
        ),
{
}

/// Universal refutation: any hot-swap cutover with generation overflow
/// (`old_generation == u64::MAX`), replay, rollback, or skipped generation
/// (`new_generation != old_generation + 1`) NEVER satisfies
/// [`spec_stage1_hotswap_cutover_policy_valid`] and can NEVER mint
/// [`VerifiedStage1CutoverWitness`].
pub proof fn lemma_stage1_cutover_generation_non_monotonic_or_overflow_rejected(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
)
    requires
        old_generation == u64::MAX || (new_generation as int) != (old_generation as int) + 1,
    ensures
        !spec_stage1_hotswap_cutover_policy_valid(
            old_role_id,
            new_role_id,
            old_generation,
            new_generation,
            old_revoked_guard_unmapped,
            new_rx_sealed_admitted,
            new_code_len,
        ),
{
}

/// Universal refutation: any hot-swap cutover that leaves the replaced RX region active or
/// mapped (`!old_revoked_guard_unmapped`) NEVER satisfies
/// [`spec_stage1_hotswap_cutover_policy_valid`] and can NEVER mint
/// [`VerifiedStage1CutoverWitness`].
pub proof fn lemma_stage1_cutover_old_not_revoked_rejected(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
)
    requires
        !old_revoked_guard_unmapped,
    ensures
        !spec_stage1_hotswap_cutover_policy_valid(
            old_role_id,
            new_role_id,
            old_generation,
            new_generation,
            old_revoked_guard_unmapped,
            new_rx_sealed_admitted,
            new_code_len,
        ),
{
}

/// Universal refutation: any hot-swap cutover whose replacement region is not RX-sealed and
/// admitted (`!new_rx_sealed_admitted`) NEVER satisfies
/// [`spec_stage1_hotswap_cutover_policy_valid`] and can NEVER mint
/// [`VerifiedStage1CutoverWitness`].
pub proof fn lemma_stage1_cutover_new_not_rx_sealed_rejected(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
)
    requires
        !new_rx_sealed_admitted,
    ensures
        !spec_stage1_hotswap_cutover_policy_valid(
            old_role_id,
            new_role_id,
            old_generation,
            new_generation,
            old_revoked_guard_unmapped,
            new_rx_sealed_admitted,
            new_code_len,
        ),
{
}

/// Universal refutation: any hot-swap cutover with empty (`0`) or oversized
/// (`> STAGE1_MAX_CODE_BYTES`) replacement kernel code NEVER satisfies
/// [`spec_stage1_hotswap_cutover_policy_valid`] and can NEVER mint
/// [`VerifiedStage1CutoverWitness`].
pub proof fn lemma_stage1_cutover_invalid_code_len_rejected(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
)
    requires
        new_code_len == 0u64 || new_code_len > STAGE1_MAX_CODE_BYTES,
    ensures
        !spec_stage1_hotswap_cutover_policy_valid(
            old_role_id,
            new_role_id,
            old_generation,
            new_generation,
            old_revoked_guard_unmapped,
            new_rx_sealed_admitted,
            new_code_len,
        ),
{
}

/// Soundness extraction: a valid Stage-1 hot-swap cutover guarantees identical closed role
/// ID `1..=5`, strict overflow-free `+1` generation monotonicity, old RX region revoked and
/// guard-unmapped, replacement region RX-sealed and admitted, and bounded non-empty
/// replacement machine code (`1..=262_144`).
pub proof fn lemma_stage1_hotswap_cutover_valid_implies_all_invariants(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
)
    requires
        spec_stage1_hotswap_cutover_policy_valid(
            old_role_id,
            new_role_id,
            old_generation,
            new_generation,
            old_revoked_guard_unmapped,
            new_rx_sealed_admitted,
            new_code_len,
        ),
    ensures
        old_role_id >= STAGE1_MIN_ROLE_ID,
        old_role_id <= STAGE1_MAX_ROLE_ID,
        new_role_id == old_role_id,
        new_role_id >= STAGE1_MIN_ROLE_ID,
        new_role_id <= STAGE1_MAX_ROLE_ID,
        old_generation < u64::MAX,
        new_generation > old_generation,
        (new_generation as int) == (old_generation as int) + 1,
        old_revoked_guard_unmapped,
        new_rx_sealed_admitted,
        new_code_len >= 1u64,
        new_code_len <= STAGE1_MAX_CODE_BYTES,
{
}

} // verus!

/// Verus-verified Stage-1 kernel admission policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedStage1KernelWitness)` is returned IFF:
/// 1. `STAGE1_MIN_ROLE_ID (1) <= role_id <= STAGE1_MAX_ROLE_ID (5)`,
/// 2. `strict_npkg_v3_only == true`,
/// 3. `admitted_code_bound_auth == true`,
/// 4. `code_digest_nonzero == true`,
/// 5. `1 <= code_len <= STAGE1_MAX_CODE_BYTES (262_144)`, AND
/// 6. `genesis_witness_count >= 1`.
///
/// Fails closed with the exact deterministic [`CoreStage1BootError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_stage1_kernel_admission_policy_valid(
                role_id,
                strict_npkg_v3_only,
                admitted_code_bound_auth,
                code_digest_nonzero,
                code_len,
                genesis_witness_count,
            ),
            match res {
                Ok(w) => {
                    spec_stage1_kernel_admission_policy_valid(
                        role_id,
                        strict_npkg_v3_only,
                        admitted_code_bound_auth,
                        code_digest_nonzero,
                        code_len,
                        genesis_witness_count,
                    )
                        && spec_stage1_kernel_witness_role_id(w) == role_id
                        && spec_stage1_kernel_witness_role_id(w) >= STAGE1_MIN_ROLE_ID
                        && spec_stage1_kernel_witness_role_id(w) <= STAGE1_MAX_ROLE_ID
                        && spec_stage1_kernel_witness_code_len(w) == code_len
                        && spec_stage1_kernel_witness_code_len(w) >= 1u64
                        && spec_stage1_kernel_witness_code_len(w) <= STAGE1_MAX_CODE_BYTES
                        && spec_stage1_kernel_witness_genesis_witness_count(w)
                            == genesis_witness_count
                        && spec_stage1_kernel_witness_genesis_witness_count(w) >= 1u32
                },
                Err(err) => {
                    !spec_stage1_kernel_admission_policy_valid(
                        role_id,
                        strict_npkg_v3_only,
                        admitted_code_bound_auth,
                        code_digest_nonzero,
                        code_len,
                        genesis_witness_count,
                    )
                        && (
                            (err == CoreStage1BootError::InvalidRoleId
                                && (role_id < STAGE1_MIN_ROLE_ID
                                    || role_id > STAGE1_MAX_ROLE_ID))
                            || (err == CoreStage1BootError::StrictNpkgV3Required
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && !strict_npkg_v3_only)
                            || (err == CoreStage1BootError::UnadmittedCodeBoundAuth
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && strict_npkg_v3_only
                                && !admitted_code_bound_auth)
                            || (err == CoreStage1BootError::ZeroCodeDigest
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && strict_npkg_v3_only
                                && admitted_code_bound_auth
                                && !code_digest_nonzero)
                            || (err == CoreStage1BootError::EmptyKernelCode
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && strict_npkg_v3_only
                                && admitted_code_bound_auth
                                && code_digest_nonzero
                                && code_len == 0u64)
                            || (err == CoreStage1BootError::KernelCodeTooLarge
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && strict_npkg_v3_only
                                && admitted_code_bound_auth
                                && code_digest_nonzero
                                && code_len > STAGE1_MAX_CODE_BYTES)
                            || (err == CoreStage1BootError::MissingGenesisWitness
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && strict_npkg_v3_only
                                && admitted_code_bound_auth
                                && code_digest_nonzero
                                && code_len >= 1u64
                                && code_len <= STAGE1_MAX_CODE_BYTES
                                && genesis_witness_count == 0u32)
                        )
                },
            },
    )
)]
pub fn verify_stage1_kernel_admission_policy(
    role_id: u8,
    strict_npkg_v3_only: bool,
    admitted_code_bound_auth: bool,
    code_digest_nonzero: bool,
    code_len: u64,
    genesis_witness_count: u32,
) -> Result<VerifiedStage1KernelWitness, CoreStage1BootError> {
    if role_id < STAGE1_MIN_ROLE_ID || role_id > STAGE1_MAX_ROLE_ID {
        return Err(CoreStage1BootError::InvalidRoleId);
    }
    if !strict_npkg_v3_only {
        return Err(CoreStage1BootError::StrictNpkgV3Required);
    }
    if !admitted_code_bound_auth {
        return Err(CoreStage1BootError::UnadmittedCodeBoundAuth);
    }
    if !code_digest_nonzero {
        return Err(CoreStage1BootError::ZeroCodeDigest);
    }
    if code_len == 0u64 {
        return Err(CoreStage1BootError::EmptyKernelCode);
    }
    if code_len > STAGE1_MAX_CODE_BYTES {
        return Err(CoreStage1BootError::KernelCodeTooLarge);
    }
    if genesis_witness_count == 0u32 {
        return Err(CoreStage1BootError::MissingGenesisWitness);
    }
    Ok(VerifiedStage1KernelWitness {
        role_id,
        code_len,
        genesis_witness_count,
    })
}

/// Verus-verified Stage-1 sealed RX dispatch frame policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedStage1DispatchWitness)` is returned IFF:
/// 1. `STAGE1_MIN_ROLE_ID (1) <= role_id <= STAGE1_MAX_ROLE_ID (5)`,
/// 2. `rx_sealed_active == true`,
/// 3. `io_read_only_unchanged == true`,
/// 4. `in_len <= STAGE1_MAX_IO_BYTES (65_536)`, AND
/// 5. `1 <= min_out_len <= out_len <= STAGE1_MAX_IO_BYTES (65_536)`.
///
/// Fails closed with the exact deterministic [`CoreStage1BootError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_stage1_dispatch_frame_policy_valid(
                role_id,
                rx_sealed_active,
                io_read_only_unchanged,
                in_len,
                out_len,
                min_out_len,
            ),
            match res {
                Ok(w) => {
                    spec_stage1_dispatch_frame_policy_valid(
                        role_id,
                        rx_sealed_active,
                        io_read_only_unchanged,
                        in_len,
                        out_len,
                        min_out_len,
                    )
                        && spec_stage1_dispatch_witness_role_id(w) == role_id
                        && spec_stage1_dispatch_witness_role_id(w) >= STAGE1_MIN_ROLE_ID
                        && spec_stage1_dispatch_witness_role_id(w) <= STAGE1_MAX_ROLE_ID
                        && spec_stage1_dispatch_witness_in_len(w) == in_len
                        && spec_stage1_dispatch_witness_in_len(w) <= STAGE1_MAX_IO_BYTES
                        && spec_stage1_dispatch_witness_out_len(w) == out_len
                        && spec_stage1_dispatch_witness_out_len(w) >= 1u64
                        && spec_stage1_dispatch_witness_out_len(w) >= min_out_len
                        && spec_stage1_dispatch_witness_out_len(w) <= STAGE1_MAX_IO_BYTES
                },
                Err(err) => {
                    !spec_stage1_dispatch_frame_policy_valid(
                        role_id,
                        rx_sealed_active,
                        io_read_only_unchanged,
                        in_len,
                        out_len,
                        min_out_len,
                    )
                        && (
                            (err == CoreStage1BootError::InvalidRoleId
                                && (role_id < STAGE1_MIN_ROLE_ID
                                    || role_id > STAGE1_MAX_ROLE_ID))
                            || (err == CoreStage1BootError::RxSealInactive
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && !rx_sealed_active)
                            || (err == CoreStage1BootError::ReadOnlyIoMutated
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && rx_sealed_active
                                && !io_read_only_unchanged)
                            || (err == CoreStage1BootError::InputFrameTooLarge
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && rx_sealed_active
                                && io_read_only_unchanged
                                && in_len > STAGE1_MAX_IO_BYTES)
                            || (err == CoreStage1BootError::ZeroMinOutputLen
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && rx_sealed_active
                                && io_read_only_unchanged
                                && in_len <= STAGE1_MAX_IO_BYTES
                                && min_out_len == 0u64)
                            || (err == CoreStage1BootError::OutputFrameTooSmall
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && rx_sealed_active
                                && io_read_only_unchanged
                                && in_len <= STAGE1_MAX_IO_BYTES
                                && min_out_len >= 1u64
                                && out_len < min_out_len)
                            || (err == CoreStage1BootError::OutputFrameTooLarge
                                && role_id >= STAGE1_MIN_ROLE_ID
                                && role_id <= STAGE1_MAX_ROLE_ID
                                && rx_sealed_active
                                && io_read_only_unchanged
                                && in_len <= STAGE1_MAX_IO_BYTES
                                && min_out_len >= 1u64
                                && out_len >= min_out_len
                                && out_len > STAGE1_MAX_IO_BYTES)
                        )
                },
            },
    )
)]
pub fn verify_stage1_dispatch_frame_policy(
    role_id: u8,
    rx_sealed_active: bool,
    io_read_only_unchanged: bool,
    in_len: u64,
    out_len: u64,
    min_out_len: u64,
) -> Result<VerifiedStage1DispatchWitness, CoreStage1BootError> {
    if role_id < STAGE1_MIN_ROLE_ID || role_id > STAGE1_MAX_ROLE_ID {
        return Err(CoreStage1BootError::InvalidRoleId);
    }
    if !rx_sealed_active {
        return Err(CoreStage1BootError::RxSealInactive);
    }
    if !io_read_only_unchanged {
        return Err(CoreStage1BootError::ReadOnlyIoMutated);
    }
    if in_len > STAGE1_MAX_IO_BYTES {
        return Err(CoreStage1BootError::InputFrameTooLarge);
    }
    if min_out_len == 0u64 {
        return Err(CoreStage1BootError::ZeroMinOutputLen);
    }
    if out_len < min_out_len {
        return Err(CoreStage1BootError::OutputFrameTooSmall);
    }
    if out_len > STAGE1_MAX_IO_BYTES {
        return Err(CoreStage1BootError::OutputFrameTooLarge);
    }
    Ok(VerifiedStage1DispatchWitness {
        role_id,
        in_len,
        out_len,
    })
}

/// Verus-verified Stage-1 atomic hot-swap cutover policy validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedStage1CutoverWitness)` is returned IFF:
/// 1. `STAGE1_MIN_ROLE_ID (1) <= old_role_id <= STAGE1_MAX_ROLE_ID (5)` AND
///    `new_role_id == old_role_id`,
/// 2. `old_generation < u64::MAX` AND `new_generation == old_generation + 1`,
/// 3. `old_revoked_guard_unmapped == true`,
/// 4. `new_rx_sealed_admitted == true`, AND
/// 5. `1 <= new_code_len <= STAGE1_MAX_CODE_BYTES (262_144)`.
///
/// Fails closed with the exact deterministic [`CoreStage1BootError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_stage1_hotswap_cutover_policy_valid(
                old_role_id,
                new_role_id,
                old_generation,
                new_generation,
                old_revoked_guard_unmapped,
                new_rx_sealed_admitted,
                new_code_len,
            ),
            match res {
                Ok(w) => {
                    spec_stage1_hotswap_cutover_policy_valid(
                        old_role_id,
                        new_role_id,
                        old_generation,
                        new_generation,
                        old_revoked_guard_unmapped,
                        new_rx_sealed_admitted,
                        new_code_len,
                    )
                        && spec_stage1_cutover_witness_role_id(w) == new_role_id
                        && spec_stage1_cutover_witness_role_id(w) == old_role_id
                        && spec_stage1_cutover_witness_role_id(w) >= STAGE1_MIN_ROLE_ID
                        && spec_stage1_cutover_witness_role_id(w) <= STAGE1_MAX_ROLE_ID
                        && spec_stage1_cutover_witness_new_generation(w) == new_generation
                        && (spec_stage1_cutover_witness_new_generation(w) as int)
                            == (old_generation as int) + 1
                        && spec_stage1_cutover_witness_new_generation(w) > old_generation
                        && spec_stage1_cutover_witness_new_code_len(w) == new_code_len
                        && spec_stage1_cutover_witness_new_code_len(w) >= 1u64
                        && spec_stage1_cutover_witness_new_code_len(w) <= STAGE1_MAX_CODE_BYTES
                },
                Err(err) => {
                    !spec_stage1_hotswap_cutover_policy_valid(
                        old_role_id,
                        new_role_id,
                        old_generation,
                        new_generation,
                        old_revoked_guard_unmapped,
                        new_rx_sealed_admitted,
                        new_code_len,
                    )
                        && (
                            (err == CoreStage1BootError::InvalidRoleId
                                && (old_role_id < STAGE1_MIN_ROLE_ID
                                    || old_role_id > STAGE1_MAX_ROLE_ID))
                            || (err == CoreStage1BootError::RoleIdMismatch
                                && old_role_id >= STAGE1_MIN_ROLE_ID
                                && old_role_id <= STAGE1_MAX_ROLE_ID
                                && new_role_id != old_role_id)
                            || (err == CoreStage1BootError::GenerationOverflow
                                && old_role_id >= STAGE1_MIN_ROLE_ID
                                && old_role_id <= STAGE1_MAX_ROLE_ID
                                && new_role_id == old_role_id
                                && old_generation == u64::MAX)
                            || (err == CoreStage1BootError::NonMonotonicGeneration
                                && old_role_id >= STAGE1_MIN_ROLE_ID
                                && old_role_id <= STAGE1_MAX_ROLE_ID
                                && new_role_id == old_role_id
                                && old_generation < u64::MAX
                                && (new_generation as int) != (old_generation as int) + 1)
                            || (err == CoreStage1BootError::OldRegionNotRevokedOrUnmapped
                                && old_role_id >= STAGE1_MIN_ROLE_ID
                                && old_role_id <= STAGE1_MAX_ROLE_ID
                                && new_role_id == old_role_id
                                && old_generation < u64::MAX
                                && (new_generation as int) == (old_generation as int) + 1
                                && !old_revoked_guard_unmapped)
                            || (err == CoreStage1BootError::NewRegionNotRxSealedAdmitted
                                && old_role_id >= STAGE1_MIN_ROLE_ID
                                && old_role_id <= STAGE1_MAX_ROLE_ID
                                && new_role_id == old_role_id
                                && old_generation < u64::MAX
                                && (new_generation as int) == (old_generation as int) + 1
                                && old_revoked_guard_unmapped
                                && !new_rx_sealed_admitted)
                            || (err == CoreStage1BootError::EmptyKernelCode
                                && old_role_id >= STAGE1_MIN_ROLE_ID
                                && old_role_id <= STAGE1_MAX_ROLE_ID
                                && new_role_id == old_role_id
                                && old_generation < u64::MAX
                                && (new_generation as int) == (old_generation as int) + 1
                                && old_revoked_guard_unmapped
                                && new_rx_sealed_admitted
                                && new_code_len == 0u64)
                            || (err == CoreStage1BootError::KernelCodeTooLarge
                                && old_role_id >= STAGE1_MIN_ROLE_ID
                                && old_role_id <= STAGE1_MAX_ROLE_ID
                                && new_role_id == old_role_id
                                && old_generation < u64::MAX
                                && (new_generation as int) == (old_generation as int) + 1
                                && old_revoked_guard_unmapped
                                && new_rx_sealed_admitted
                                && new_code_len > STAGE1_MAX_CODE_BYTES)
                        )
                },
            },
    )
)]
pub fn verify_stage1_hotswap_cutover_policy(
    old_role_id: u8,
    new_role_id: u8,
    old_generation: u64,
    new_generation: u64,
    old_revoked_guard_unmapped: bool,
    new_rx_sealed_admitted: bool,
    new_code_len: u64,
) -> Result<VerifiedStage1CutoverWitness, CoreStage1BootError> {
    if old_role_id < STAGE1_MIN_ROLE_ID || old_role_id > STAGE1_MAX_ROLE_ID {
        return Err(CoreStage1BootError::InvalidRoleId);
    }
    if new_role_id != old_role_id {
        return Err(CoreStage1BootError::RoleIdMismatch);
    }
    if old_generation == u64::MAX {
        return Err(CoreStage1BootError::GenerationOverflow);
    }
    let expected_generation: u64 = old_generation + 1u64;
    if new_generation != expected_generation {
        return Err(CoreStage1BootError::NonMonotonicGeneration);
    }
    if !old_revoked_guard_unmapped {
        return Err(CoreStage1BootError::OldRegionNotRevokedOrUnmapped);
    }
    if !new_rx_sealed_admitted {
        return Err(CoreStage1BootError::NewRegionNotRxSealedAdmitted);
    }
    if new_code_len == 0u64 {
        return Err(CoreStage1BootError::EmptyKernelCode);
    }
    if new_code_len > STAGE1_MAX_CODE_BYTES {
        return Err(CoreStage1BootError::KernelCodeTooLarge);
    }
    Ok(VerifiedStage1CutoverWitness {
        role_id: new_role_id,
        new_generation,
        new_code_len,
    })
}
