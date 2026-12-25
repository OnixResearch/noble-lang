//! Verus-verified `#![no_std]` Capability Trampoline Grant-Table Admission, Typed Effect-Op
//! Authorization, and Path/Key Confinement Policy Core.
//!
//! Shifts Noble's Capability Trampoline security invariants left into Verus SMT proofs:
//! - Grant-table admission policy: strictly non-empty `ops_mask` (`ops_mask != 0`), zero
//!   unknown upper bits (`(ops_mask & !CAP_ALL_OPS_MASK) == 0`), bounded active grant table
//!   (`active_grants < CAP_MAX_GRANTS (16)`), and unique capability slots
//!   (`!slot_already_granted`).
//! - Typed effect-op authorization policy: closed known opcode (`1..=6`), bounded argument
//!   length (`arg_len <= CAP_MAX_KEY_BYTES (64)`), terminal operations (`ExitOk (5)`,
//!   `DenyForbidden (6)`) require no host grant (`requires_host_grant == false`), and
//!   host-dispatched operations (`CapRead (1)`, `CapWriteOut (2)`, `CapStat (3)`,
//!   `CapSealStage1 (4)`) strictly require a granted slot (`slot_found`) carrying the exact
//!   required permission bit (`(granted_ops_mask & op_bit) != 0`).
//! - Path/key confinement policy: bounded key length (`key_len <= CAP_MAX_KEY_BYTES (64)`),
//!   no leading `/` (`!has_leading_slash`), no `..` traversal (`!has_dotdot`), no NUL byte
//!   (`!has_nul`), no `\` backslash (`!has_backslash`), and strict 7-bit ASCII
//!   (`!has_non_ascii`).
//!
//! Single-source design: every executable function has exactly one body, annotated with
//! `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the exact same safe POD-only Rust
//! code is verified by Verus (`--no-cheating`) and compiled by `rustc` for bare-metal
//! targets with zero code duplication, zero raw pointers, zero `unsafe`, zero proof
//! bypasses, zero `..` struct wildcards, and zero lint suppressions.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum number of active capability grants permitted in the trampoline grant table (`16`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_MAX_GRANTS: u64 = 16u64;

/// Maximum permitted capability key/argument length in bytes (`64`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_MAX_KEY_BYTES: u64 = 64u64;

/// Bitmask of all valid host capability operation bits (`0x0F`: bits 0..3 for
/// `CapRead | CapWriteOut | CapStat | CapSealStage1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_ALL_OPS_MASK: u8 = 0x0Fu8;

/// Host capability opcode for reading a confined key (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_OP_READ: u64 = 1u64;

/// Host capability opcode for writing bounded output (`2`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_OP_WRITE_OUT: u64 = 2u64;

/// Host capability opcode for querying key metadata/status (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_OP_STAT: u64 = 3u64;

/// Host capability opcode for sealing stage-1 artifact custody (`4`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_OP_SEAL_STAGE1: u64 = 4u64;

/// Terminal capability opcode for clean exit without host dispatch (`5`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_OP_EXIT_OK: u64 = 5u64;

/// Terminal capability opcode for fail-closed denial without host dispatch (`6`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CAP_OP_DENY_FORBIDDEN: u64 = 6u64;

/// Closed fail-closed error enum for capability trampoline grant admission, typed effect
/// authorization, and path/key confinement checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreCapTrampolineError {
    EmptyOpsMask,
    UnknownOpsBits,
    GrantTableFull,
    DuplicateCapSlot,
    UnknownEffectOp,
    KeyLengthExceeded,
    SlotNotGranted,
    EffectOpNotPermitted,
    LeadingSlashForbidden,
    PathTraversalForbidden,
    NulByteForbidden,
    BackslashForbidden,
    NonAsciiForbidden,
}

/// Non-forgeable private-field witness minted ONLY by [`verify_cap_grant_admission`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cap_trampoline_core::VerifiedCapGrantWitness;
/// let _forged = VerifiedCapGrantWitness {
///     slot: 1,
///     ops_mask: 0x0F,
///     active_grants_after: 1,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cap_trampoline_core::VerifiedCapGrantWitness;
/// let _forged_overflow = VerifiedCapGrantWitness {
///     slot: 99,
///     ops_mask: 0xFF,
///     active_grants_after: 17,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCapGrantWitness {
    slot: u16,
    ops_mask: u8,
    active_grants_after: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCapGrantWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_grant_witness_slot(*self))
    )]
    pub const fn slot(&self) -> u16 {
        self.slot
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_grant_witness_ops_mask(*self))
    )]
    pub const fn ops_mask(&self) -> u8 {
        self.ops_mask
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_grant_witness_active_grants_after(*self))
    )]
    pub const fn active_grants_after(&self) -> u64 {
        self.active_grants_after
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_cap_effect_authorization`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cap_trampoline_core::VerifiedCapEffectWitness;
/// let _forged = VerifiedCapEffectWitness {
///     effect_op: 1,
///     slot: 1,
///     arg_len: 16,
///     requires_host_grant: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cap_trampoline_core::VerifiedCapEffectWitness;
/// let _forged_spoofed = VerifiedCapEffectWitness {
///     effect_op: 99,
///     slot: 0,
///     arg_len: 128,
///     requires_host_grant: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCapEffectWitness {
    effect_op: u64,
    slot: u16,
    arg_len: u64,
    requires_host_grant: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCapEffectWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_effect_witness_effect_op(*self))
    )]
    pub const fn effect_op(&self) -> u64 {
        self.effect_op
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_effect_witness_slot(*self))
    )]
    pub const fn slot(&self) -> u16 {
        self.slot
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_effect_witness_arg_len(*self))
    )]
    pub const fn arg_len(&self) -> u64 {
        self.arg_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_effect_witness_requires_host_grant(*self))
    )]
    pub const fn requires_host_grant(&self) -> bool {
        self.requires_host_grant
    }
}

/// Non-forgeable private-field witness minted ONLY by [`verify_cap_key_confinement`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cap_trampoline_core::VerifiedCapKeyWitness;
/// let _forged = VerifiedCapKeyWitness {
///     key_len: 12,
///     confined_relative_ascii: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::cap_trampoline_core::VerifiedCapKeyWitness;
/// let _forged_traversal = VerifiedCapKeyWitness {
///     key_len: 128,
///     confined_relative_ascii: false,
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedCapKeyWitness {
    key_len: u64,
    confined_relative_ascii: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedCapKeyWitness {
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_key_witness_key_len(*self))
    )]
    pub const fn key_len(&self) -> u64 {
        self.key_len
    }

    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(res => ensures res == spec_cap_key_witness_confined_relative_ascii(*self))
    )]
    pub const fn confined_relative_ascii(&self) -> bool {
        self.confined_relative_ascii
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub closed spec fn spec_cap_grant_witness_slot(w: VerifiedCapGrantWitness) -> u16 {
    w.slot
}

pub closed spec fn spec_cap_grant_witness_ops_mask(w: VerifiedCapGrantWitness) -> u8 {
    w.ops_mask
}

pub closed spec fn spec_cap_grant_witness_active_grants_after(w: VerifiedCapGrantWitness) -> u64 {
    w.active_grants_after
}

pub closed spec fn spec_cap_effect_witness_effect_op(w: VerifiedCapEffectWitness) -> u64 {
    w.effect_op
}

pub closed spec fn spec_cap_effect_witness_slot(w: VerifiedCapEffectWitness) -> u16 {
    w.slot
}

pub closed spec fn spec_cap_effect_witness_arg_len(w: VerifiedCapEffectWitness) -> u64 {
    w.arg_len
}

pub closed spec fn spec_cap_effect_witness_requires_host_grant(
    w: VerifiedCapEffectWitness,
) -> bool {
    w.requires_host_grant
}

pub closed spec fn spec_cap_key_witness_key_len(w: VerifiedCapKeyWitness) -> u64 {
    w.key_len
}

pub closed spec fn spec_cap_key_witness_confined_relative_ascii(w: VerifiedCapKeyWitness) -> bool {
    w.confined_relative_ascii
}

/// Valid capability grant bitmask predicate: strictly non-zero and restricted to `CAP_ALL_OPS_MASK`.
pub open spec fn spec_cap_ops_mask_valid(ops_mask: u8) -> bool {
    ops_mask != 0u8 && (ops_mask & !CAP_ALL_OPS_MASK) == 0u8
}

/// Complete capability grant-table admission validity predicate.
pub open spec fn spec_cap_grant_admission_valid(
    ops_mask: u8,
    active_grants: u64,
    slot_already_granted: bool,
) -> bool {
    spec_cap_ops_mask_valid(ops_mask)
        && active_grants < CAP_MAX_GRANTS
        && !slot_already_granted
}

/// Host-dispatched capability opcode predicate (`CapRead`, `CapWriteOut`, `CapStat`, `CapSealStage1`).
pub open spec fn spec_cap_effect_requires_host_grant(effect_op: u64) -> bool {
    effect_op == CAP_OP_READ
        || effect_op == CAP_OP_WRITE_OUT
        || effect_op == CAP_OP_STAT
        || effect_op == CAP_OP_SEAL_STAGE1
}

/// Terminal non-host capability opcode predicate (`ExitOk`, `DenyForbidden`).
pub open spec fn spec_cap_effect_is_terminal(effect_op: u64) -> bool {
    effect_op == CAP_OP_EXIT_OK || effect_op == CAP_OP_DENY_FORBIDDEN
}

/// Closed known capability opcode predicate (`1..=6`).
pub open spec fn spec_cap_effect_op_known(effect_op: u64) -> bool {
    spec_cap_effect_requires_host_grant(effect_op) || spec_cap_effect_is_terminal(effect_op)
}

/// Required grant bitmask bit for each host-dispatched capability opcode (`0` for non-host ops).
pub open spec fn spec_cap_effect_required_bit(effect_op: u64) -> u8 {
    if effect_op == CAP_OP_READ {
        0x01u8
    } else if effect_op == CAP_OP_WRITE_OUT {
        0x02u8
    } else if effect_op == CAP_OP_STAT {
        0x04u8
    } else if effect_op == CAP_OP_SEAL_STAGE1 {
        0x08u8
    } else {
        0u8
    }
}

/// Complete capability effect-op authorization validity predicate.
pub open spec fn spec_cap_effect_authorization_valid(
    effect_op: u64,
    slot_found: bool,
    granted_ops_mask: u8,
    arg_len: u64,
) -> bool {
    spec_cap_effect_op_known(effect_op)
        && arg_len <= CAP_MAX_KEY_BYTES
        && (
            spec_cap_effect_is_terminal(effect_op)
                || (
                    spec_cap_effect_requires_host_grant(effect_op)
                        && slot_found
                        && (granted_ops_mask & spec_cap_effect_required_bit(effect_op)) != 0u8
                )
        )
}

/// Complete capability path/key confinement validity predicate.
pub open spec fn spec_cap_key_confinement_valid(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
) -> bool {
    key_len <= CAP_MAX_KEY_BYTES
        && !has_leading_slash
        && !has_dotdot
        && !has_nul
        && !has_backslash
        && !has_non_ascii
}

/// Universal refutation: an empty ops mask (`ops_mask == 0`) NEVER satisfies
/// [`spec_cap_grant_admission_valid`] and can NEVER mint [`VerifiedCapGrantWitness`].
pub proof fn lemma_cap_grant_empty_ops_mask_rejected(
    ops_mask: u8,
    active_grants: u64,
    slot_already_granted: bool,
)
    requires
        ops_mask == 0u8,
    ensures
        !spec_cap_ops_mask_valid(ops_mask),
        !spec_cap_grant_admission_valid(ops_mask, active_grants, slot_already_granted),
{
}

/// Universal refutation: any ops mask carrying bits outside `CAP_ALL_OPS_MASK (0x0F)`
/// NEVER satisfies [`spec_cap_grant_admission_valid`] and can NEVER mint
/// [`VerifiedCapGrantWitness`].
pub proof fn lemma_cap_grant_unknown_ops_bits_rejected(
    ops_mask: u8,
    active_grants: u64,
    slot_already_granted: bool,
)
    requires
        (ops_mask & !CAP_ALL_OPS_MASK) != 0u8,
    ensures
        !spec_cap_ops_mask_valid(ops_mask),
        !spec_cap_grant_admission_valid(ops_mask, active_grants, slot_already_granted),
{
}

/// Universal refutation: a full grant table (`active_grants >= CAP_MAX_GRANTS`) NEVER
/// satisfies [`spec_cap_grant_admission_valid`] and can NEVER mint [`VerifiedCapGrantWitness`].
pub proof fn lemma_cap_grant_table_full_rejected(
    ops_mask: u8,
    active_grants: u64,
    slot_already_granted: bool,
)
    requires
        active_grants >= CAP_MAX_GRANTS,
    ensures
        !spec_cap_grant_admission_valid(ops_mask, active_grants, slot_already_granted),
{
}

/// Universal refutation: any duplicate capability slot (`slot_already_granted == true`)
/// NEVER satisfies [`spec_cap_grant_admission_valid`] and can NEVER mint
/// [`VerifiedCapGrantWitness`].
pub proof fn lemma_cap_grant_duplicate_slot_rejected(
    ops_mask: u8,
    active_grants: u64,
    slot_already_granted: bool,
)
    requires
        slot_already_granted,
    ensures
        !spec_cap_grant_admission_valid(ops_mask, active_grants, slot_already_granted),
{
}

/// Soundness extraction: a valid capability grant admission guarantees a non-empty valid
/// ops mask, non-full table capacity with overflow-free increment (`active_grants + 1 <= 16`),
/// and a unique slot.
pub proof fn lemma_cap_grant_admission_valid_implies_all_invariants(
    ops_mask: u8,
    active_grants: u64,
    slot_already_granted: bool,
)
    requires
        spec_cap_grant_admission_valid(ops_mask, active_grants, slot_already_granted),
    ensures
        ops_mask != 0u8,
        (ops_mask & !CAP_ALL_OPS_MASK) == 0u8,
        active_grants < CAP_MAX_GRANTS,
        active_grants + 1u64 <= CAP_MAX_GRANTS,
        !slot_already_granted,
{
}

/// Universal refutation: any unknown effect opcode outside `1..=6` NEVER satisfies
/// [`spec_cap_effect_authorization_valid`] and can NEVER mint [`VerifiedCapEffectWitness`].
pub proof fn lemma_cap_effect_unknown_op_rejected(
    effect_op: u64,
    slot_found: bool,
    granted_ops_mask: u8,
    arg_len: u64,
)
    requires
        !spec_cap_effect_op_known(effect_op),
    ensures
        !spec_cap_effect_authorization_valid(effect_op, slot_found, granted_ops_mask, arg_len),
{
}

/// Universal refutation: any effect argument length exceeding `CAP_MAX_KEY_BYTES (64)`
/// NEVER satisfies [`spec_cap_effect_authorization_valid`] and can NEVER mint
/// [`VerifiedCapEffectWitness`].
pub proof fn lemma_cap_effect_arg_len_exceeded_rejected(
    effect_op: u64,
    slot_found: bool,
    granted_ops_mask: u8,
    arg_len: u64,
)
    requires
        arg_len > CAP_MAX_KEY_BYTES,
    ensures
        !spec_cap_effect_authorization_valid(effect_op, slot_found, granted_ops_mask, arg_len),
{
}

/// Universal refutation: any host-dispatched effect opcode (`1..=4`) targeting an ungranted
/// slot (`!slot_found`) NEVER satisfies [`spec_cap_effect_authorization_valid`] and can NEVER
/// mint [`VerifiedCapEffectWitness`].
pub proof fn lemma_cap_effect_ungranted_slot_rejected(
    effect_op: u64,
    slot_found: bool,
    granted_ops_mask: u8,
    arg_len: u64,
)
    requires
        spec_cap_effect_requires_host_grant(effect_op),
        !slot_found,
    ensures
        !spec_cap_effect_authorization_valid(effect_op, slot_found, granted_ops_mask, arg_len),
{
}

/// Universal refutation: any host-dispatched effect opcode (`1..=4`) whose required
/// permission bit is clear in `granted_ops_mask` NEVER satisfies
/// [`spec_cap_effect_authorization_valid`] and can NEVER mint [`VerifiedCapEffectWitness`].
pub proof fn lemma_cap_effect_unpermitted_bit_rejected(
    effect_op: u64,
    slot_found: bool,
    granted_ops_mask: u8,
    arg_len: u64,
)
    requires
        spec_cap_effect_requires_host_grant(effect_op),
        (granted_ops_mask & spec_cap_effect_required_bit(effect_op)) == 0u8,
    ensures
        !spec_cap_effect_authorization_valid(effect_op, slot_found, granted_ops_mask, arg_len),
{
}

/// Terminal non-host invariant: `ExitOk (5)` and `DenyForbidden (6)` with bounded `arg_len`
/// never require a host grant and are valid even when no slot or mask is granted.
pub proof fn lemma_cap_effect_terminal_op_needs_no_host_grant(effect_op: u64, arg_len: u64)
    requires
        spec_cap_effect_is_terminal(effect_op),
        arg_len <= CAP_MAX_KEY_BYTES,
    ensures
        spec_cap_effect_op_known(effect_op),
        !spec_cap_effect_requires_host_grant(effect_op),
        spec_cap_effect_authorization_valid(effect_op, false, 0u8, arg_len),
{
}

/// Soundness extraction: a valid capability effect authorization guarantees a closed known
/// opcode, bounded argument length, and — whenever `requires_host_grant` holds — a granted
/// slot carrying the exact required permission bit.
pub proof fn lemma_cap_effect_authorization_valid_implies_all_invariants(
    effect_op: u64,
    slot_found: bool,
    granted_ops_mask: u8,
    arg_len: u64,
)
    requires
        spec_cap_effect_authorization_valid(effect_op, slot_found, granted_ops_mask, arg_len),
    ensures
        spec_cap_effect_op_known(effect_op),
        arg_len <= CAP_MAX_KEY_BYTES,
        spec_cap_effect_requires_host_grant(effect_op) ==> (
            slot_found
                && (granted_ops_mask & spec_cap_effect_required_bit(effect_op)) != 0u8
        ),
{
}

/// Universal refutation: any key length exceeding `CAP_MAX_KEY_BYTES (64)` NEVER satisfies
/// [`spec_cap_key_confinement_valid`] and can NEVER mint [`VerifiedCapKeyWitness`].
pub proof fn lemma_cap_key_length_exceeded_rejected(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
)
    requires
        key_len > CAP_MAX_KEY_BYTES,
    ensures
        !spec_cap_key_confinement_valid(
            key_len,
            has_leading_slash,
            has_dotdot,
            has_nul,
            has_backslash,
            has_non_ascii,
        ),
{
}

/// Universal refutation: any absolute key starting with `/` (`has_leading_slash == true`)
/// NEVER satisfies [`spec_cap_key_confinement_valid`] and can NEVER mint
/// [`VerifiedCapKeyWitness`].
pub proof fn lemma_cap_key_leading_slash_rejected(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
)
    requires
        has_leading_slash,
    ensures
        !spec_cap_key_confinement_valid(
            key_len,
            has_leading_slash,
            has_dotdot,
            has_nul,
            has_backslash,
            has_non_ascii,
        ),
{
}

/// Universal refutation: any key containing `..` traversal (`has_dotdot == true`) NEVER
/// satisfies [`spec_cap_key_confinement_valid`] and can NEVER mint [`VerifiedCapKeyWitness`].
pub proof fn lemma_cap_key_dotdot_rejected(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
)
    requires
        has_dotdot,
    ensures
        !spec_cap_key_confinement_valid(
            key_len,
            has_leading_slash,
            has_dotdot,
            has_nul,
            has_backslash,
            has_non_ascii,
        ),
{
}

/// Universal refutation: any key containing a NUL byte (`has_nul == true`) NEVER satisfies
/// [`spec_cap_key_confinement_valid`] and can NEVER mint [`VerifiedCapKeyWitness`].
pub proof fn lemma_cap_key_nul_rejected(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
)
    requires
        has_nul,
    ensures
        !spec_cap_key_confinement_valid(
            key_len,
            has_leading_slash,
            has_dotdot,
            has_nul,
            has_backslash,
            has_non_ascii,
        ),
{
}

/// Universal refutation: any key containing a backslash `\` (`has_backslash == true`) NEVER
/// satisfies [`spec_cap_key_confinement_valid`] and can NEVER mint [`VerifiedCapKeyWitness`].
pub proof fn lemma_cap_key_backslash_rejected(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
)
    requires
        has_backslash,
    ensures
        !spec_cap_key_confinement_valid(
            key_len,
            has_leading_slash,
            has_dotdot,
            has_nul,
            has_backslash,
            has_non_ascii,
        ),
{
}

/// Universal refutation: any key containing a non-ASCII byte (`has_non_ascii == true`)
/// NEVER satisfies [`spec_cap_key_confinement_valid`] and can NEVER mint
/// [`VerifiedCapKeyWitness`].
pub proof fn lemma_cap_key_non_ascii_rejected(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
)
    requires
        has_non_ascii,
    ensures
        !spec_cap_key_confinement_valid(
            key_len,
            has_leading_slash,
            has_dotdot,
            has_nul,
            has_backslash,
            has_non_ascii,
        ),
{
}

/// Soundness extraction: a valid capability key confinement guarantees bounded length
/// (`<= 64`) and complete absence of leading `/`, `..`, NUL, `\`, and non-ASCII bytes.
pub proof fn lemma_cap_key_confinement_valid_implies_all_six_invariants(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
)
    requires
        spec_cap_key_confinement_valid(
            key_len,
            has_leading_slash,
            has_dotdot,
            has_nul,
            has_backslash,
            has_non_ascii,
        ),
    ensures
        key_len <= CAP_MAX_KEY_BYTES,
        !has_leading_slash,
        !has_dotdot,
        !has_nul,
        !has_backslash,
        !has_non_ascii,
{
}

} // verus!

/// Verus-verified capability grant-table admission validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedCapGrantWitness)` is returned IFF:
/// 1. `ops_mask != 0`,
/// 2. `(ops_mask & !CAP_ALL_OPS_MASK) == 0`,
/// 3. `active_grants < CAP_MAX_GRANTS (16)`, AND
/// 4. `slot_already_granted == false`.
///
/// Fails closed with the exact deterministic [`CoreCapTrampolineError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_cap_grant_admission_valid(
                ops_mask,
                active_grants,
                slot_already_granted,
            ),
            match res {
                Ok(w) => {
                    spec_cap_grant_admission_valid(
                        ops_mask,
                        active_grants,
                        slot_already_granted,
                    )
                        && spec_cap_grant_witness_slot(w) == slot
                        && spec_cap_grant_witness_ops_mask(w) == ops_mask
                        && spec_cap_ops_mask_valid(spec_cap_grant_witness_ops_mask(w))
                        && spec_cap_grant_witness_active_grants_after(w) == active_grants + 1u64
                        && spec_cap_grant_witness_active_grants_after(w) >= 1u64
                        && spec_cap_grant_witness_active_grants_after(w) <= CAP_MAX_GRANTS
                },
                Err(err) => {
                    !spec_cap_grant_admission_valid(
                        ops_mask,
                        active_grants,
                        slot_already_granted,
                    )
                        && (
                            (err == CoreCapTrampolineError::EmptyOpsMask && ops_mask == 0u8)
                            || (err == CoreCapTrampolineError::UnknownOpsBits
                                && ops_mask != 0u8
                                && (ops_mask & !CAP_ALL_OPS_MASK) != 0u8)
                            || (err == CoreCapTrampolineError::GrantTableFull
                                && spec_cap_ops_mask_valid(ops_mask)
                                && active_grants >= CAP_MAX_GRANTS)
                            || (err == CoreCapTrampolineError::DuplicateCapSlot
                                && spec_cap_ops_mask_valid(ops_mask)
                                && active_grants < CAP_MAX_GRANTS
                                && slot_already_granted)
                        )
                },
            },
    )
)]
pub fn verify_cap_grant_admission(
    slot: u16,
    ops_mask: u8,
    active_grants: u64,
    slot_already_granted: bool,
) -> Result<VerifiedCapGrantWitness, CoreCapTrampolineError> {
    if ops_mask == 0u8 {
        return Err(CoreCapTrampolineError::EmptyOpsMask);
    }
    if (ops_mask & !CAP_ALL_OPS_MASK) != 0u8 {
        return Err(CoreCapTrampolineError::UnknownOpsBits);
    }
    if active_grants >= CAP_MAX_GRANTS {
        return Err(CoreCapTrampolineError::GrantTableFull);
    }
    if slot_already_granted {
        return Err(CoreCapTrampolineError::DuplicateCapSlot);
    }
    Ok(VerifiedCapGrantWitness {
        slot,
        ops_mask,
        active_grants_after: active_grants + 1u64,
    })
}

/// Verus-verified typed capability effect-op authorization validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedCapEffectWitness)` is returned IFF:
/// 1. `effect_op` is a known closed opcode in `1..=6`,
/// 2. `arg_len <= CAP_MAX_KEY_BYTES (64)`, AND
/// 3. Either `effect_op` is a terminal non-host op (`ExitOk (5)` or `DenyForbidden (6)`,
///    minting `requires_host_grant == false`), OR `effect_op` is a host-dispatched op
///    (`1..=4`) with `slot_found == true` and `(granted_ops_mask & op_bit) != 0` (minting
///    `requires_host_grant == true`).
///
/// Fails closed with the exact deterministic [`CoreCapTrampolineError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_cap_effect_authorization_valid(
                effect_op,
                slot_found,
                granted_ops_mask,
                arg_len,
            ),
            match res {
                Ok(w) => {
                    spec_cap_effect_authorization_valid(
                        effect_op,
                        slot_found,
                        granted_ops_mask,
                        arg_len,
                    )
                        && spec_cap_effect_witness_effect_op(w) == effect_op
                        && spec_cap_effect_op_known(spec_cap_effect_witness_effect_op(w))
                        && spec_cap_effect_witness_slot(w) == slot
                        && spec_cap_effect_witness_arg_len(w) == arg_len
                        && spec_cap_effect_witness_arg_len(w) <= CAP_MAX_KEY_BYTES
                        && spec_cap_effect_witness_requires_host_grant(w)
                            == spec_cap_effect_requires_host_grant(effect_op)
                        && (spec_cap_effect_witness_requires_host_grant(w) ==> (
                            slot_found
                                && (granted_ops_mask & spec_cap_effect_required_bit(effect_op))
                                    != 0u8
                        ))
                },
                Err(err) => {
                    !spec_cap_effect_authorization_valid(
                        effect_op,
                        slot_found,
                        granted_ops_mask,
                        arg_len,
                    )
                        && (
                            (err == CoreCapTrampolineError::UnknownEffectOp
                                && !spec_cap_effect_op_known(effect_op))
                            || (err == CoreCapTrampolineError::KeyLengthExceeded
                                && spec_cap_effect_op_known(effect_op)
                                && arg_len > CAP_MAX_KEY_BYTES)
                            || (err == CoreCapTrampolineError::SlotNotGranted
                                && spec_cap_effect_requires_host_grant(effect_op)
                                && arg_len <= CAP_MAX_KEY_BYTES
                                && !slot_found)
                            || (err == CoreCapTrampolineError::EffectOpNotPermitted
                                && spec_cap_effect_requires_host_grant(effect_op)
                                && arg_len <= CAP_MAX_KEY_BYTES
                                && slot_found
                                && (granted_ops_mask & spec_cap_effect_required_bit(effect_op))
                                    == 0u8)
                        )
                },
            },
    )
)]
pub fn verify_cap_effect_authorization(
    effect_op: u64,
    slot: u16,
    slot_found: bool,
    granted_ops_mask: u8,
    arg_len: u64,
) -> Result<VerifiedCapEffectWitness, CoreCapTrampolineError> {
    let required_bit: u8 = if effect_op == CAP_OP_READ {
        0x01u8
    } else if effect_op == CAP_OP_WRITE_OUT {
        0x02u8
    } else if effect_op == CAP_OP_STAT {
        0x04u8
    } else if effect_op == CAP_OP_SEAL_STAGE1 {
        0x08u8
    } else if effect_op == CAP_OP_EXIT_OK || effect_op == CAP_OP_DENY_FORBIDDEN {
        0u8
    } else {
        return Err(CoreCapTrampolineError::UnknownEffectOp);
    };
    if arg_len > CAP_MAX_KEY_BYTES {
        return Err(CoreCapTrampolineError::KeyLengthExceeded);
    }
    if required_bit == 0u8 {
        return Ok(VerifiedCapEffectWitness {
            effect_op,
            slot,
            arg_len,
            requires_host_grant: false,
        });
    }
    if !slot_found {
        return Err(CoreCapTrampolineError::SlotNotGranted);
    }
    if (granted_ops_mask & required_bit) == 0u8 {
        return Err(CoreCapTrampolineError::EffectOpNotPermitted);
    }
    Ok(VerifiedCapEffectWitness {
        effect_op,
        slot,
        arg_len,
        requires_host_grant: true,
    })
}

/// Verus-verified capability path/key confinement validator and witness minter.
///
/// Proves bidirectionally that `Ok(VerifiedCapKeyWitness)` is returned IFF:
/// 1. `key_len <= CAP_MAX_KEY_BYTES (64)`,
/// 2. `has_leading_slash == false`,
/// 3. `has_dotdot == false`,
/// 4. `has_nul == false`,
/// 5. `has_backslash == false`, AND
/// 6. `has_non_ascii == false`.
///
/// Fails closed with the exact deterministic [`CoreCapTrampolineError`] variant for the
/// first violated condition.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_cap_key_confinement_valid(
                key_len,
                has_leading_slash,
                has_dotdot,
                has_nul,
                has_backslash,
                has_non_ascii,
            ),
            match res {
                Ok(w) => {
                    spec_cap_key_confinement_valid(
                        key_len,
                        has_leading_slash,
                        has_dotdot,
                        has_nul,
                        has_backslash,
                        has_non_ascii,
                    )
                        && spec_cap_key_witness_key_len(w) == key_len
                        && spec_cap_key_witness_key_len(w) <= CAP_MAX_KEY_BYTES
                        && spec_cap_key_witness_confined_relative_ascii(w)
                },
                Err(err) => {
                    !spec_cap_key_confinement_valid(
                        key_len,
                        has_leading_slash,
                        has_dotdot,
                        has_nul,
                        has_backslash,
                        has_non_ascii,
                    )
                        && (
                            (err == CoreCapTrampolineError::KeyLengthExceeded
                                && key_len > CAP_MAX_KEY_BYTES)
                            || (err == CoreCapTrampolineError::LeadingSlashForbidden
                                && key_len <= CAP_MAX_KEY_BYTES
                                && has_leading_slash)
                            || (err == CoreCapTrampolineError::PathTraversalForbidden
                                && key_len <= CAP_MAX_KEY_BYTES
                                && !has_leading_slash
                                && has_dotdot)
                            || (err == CoreCapTrampolineError::NulByteForbidden
                                && key_len <= CAP_MAX_KEY_BYTES
                                && !has_leading_slash
                                && !has_dotdot
                                && has_nul)
                            || (err == CoreCapTrampolineError::BackslashForbidden
                                && key_len <= CAP_MAX_KEY_BYTES
                                && !has_leading_slash
                                && !has_dotdot
                                && !has_nul
                                && has_backslash)
                            || (err == CoreCapTrampolineError::NonAsciiForbidden
                                && key_len <= CAP_MAX_KEY_BYTES
                                && !has_leading_slash
                                && !has_dotdot
                                && !has_nul
                                && !has_backslash
                                && has_non_ascii)
                        )
                },
            },
    )
)]
pub fn verify_cap_key_confinement(
    key_len: u64,
    has_leading_slash: bool,
    has_dotdot: bool,
    has_nul: bool,
    has_backslash: bool,
    has_non_ascii: bool,
) -> Result<VerifiedCapKeyWitness, CoreCapTrampolineError> {
    if key_len > CAP_MAX_KEY_BYTES {
        return Err(CoreCapTrampolineError::KeyLengthExceeded);
    }
    if has_leading_slash {
        return Err(CoreCapTrampolineError::LeadingSlashForbidden);
    }
    if has_dotdot {
        return Err(CoreCapTrampolineError::PathTraversalForbidden);
    }
    if has_nul {
        return Err(CoreCapTrampolineError::NulByteForbidden);
    }
    if has_backslash {
        return Err(CoreCapTrampolineError::BackslashForbidden);
    }
    if has_non_ascii {
        return Err(CoreCapTrampolineError::NonAsciiForbidden);
    }
    Ok(VerifiedCapKeyWitness {
        key_len,
        confined_relative_ascii: true,
    })
}
