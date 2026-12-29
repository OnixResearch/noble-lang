//! Verus-verified Pure `#![no_std]` Zero-Dependency Triple-Kernel Quorum, Exact Tool-Pin
//! Equality, and Fail-Closed `ReleaseReceipt` Minting Core (`r[TCBGLUE-SANDBOX-01]`,
//! `r[TCBGLUE-WIRE-01]`).
//!
//! Guarantees proven by Verus (`--no-cheating`):
//! - Exact tool-pin equality across all 7 pinned toolchain binaries × {BLAKE3, SHA-256}
//!   (`lean`, `libleanshared`, `libInit_shared`, `leanexport`, `nanoda_bin`, `con-ron`,
//!   `leanchecker-paranoid`), rejecting any unpinned flag or unanchored path.
//! - Triple-kernel quorum (`lean4.35` + `nanoda_bin` strict `8_388_608` B stack +
//!   `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`): fail-closed if ANY
//!   kernel fails, stack size != 8 MiB, or checked declaration counts disagree / are zero.
//! - Exact axiom whitelist (`propext`, `Classical.choice`, `Quot.sound` ONLY — explicitly
//!   proving `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` are rejected).
//! - Fail-closed Option B cutover admission and `ReleaseReceipt` minting preconditions
//!   with exhaustive struct destructuring (ZERO `..` wildcards).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Strict non-negotiable `nanoda_bin` stack limit (`8 MiB = 8_388_608` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_CORE_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Exact number of pinned toolchain digests (`7` binaries × `2` hash families = `14`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RELEASE_CORE_TOOL_PIN_SLOTS: usize = 14;

/// Exact permitted axiom byte arrays.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PERMITTED_AXIOM_PROPEXT: [u8; 7] = [0x70u8, 0x72u8, 0x6fu8, 0x70u8, 0x65u8, 0x78u8, 0x74u8];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PERMITTED_AXIOM_CLASSICAL_CHOICE: [u8; 16] = [
    0x43u8, 0x6cu8, 0x61u8, 0x73u8, 0x73u8, 0x69u8, 0x63u8, 0x61u8, 0x6cu8, 0x2eu8, 0x63u8, 0x68u8, 0x6fu8, 0x69u8, 0x63u8, 0x65u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const PERMITTED_AXIOM_QUOT_SOUND: [u8; 10] = [
    0x51u8, 0x75u8, 0x6fu8, 0x74u8, 0x2eu8, 0x73u8, 0x6fu8, 0x75u8, 0x6eu8, 0x64u8,
];

/// Closed fail-closed error enum for Option B release checking and receipt minting.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReleaseCheckerCoreError {
    OleanCacheForbidden,
    UnpinnedToolchainFlag,
    UnanchoredToolchain,
    ToolPinMismatch,
    ReplayExportHashMismatch,
    ReplayBindingMismatch,
    TrustModelMismatch,
    NanodaStackLimitInvalid,
    ReplayIncomplete,
    ForbiddenAxiom,
    ManifestMismatch,
    LegacyStatementForbidden,
    InvalidVerificationDepth,
    StackBoundUnproved,
    NanodaFailed,
    ConRonRejected,
    ConRonDeclined,
    ConRonFailed,
    ParanoidFailed,
}

/// Closed classification of `con-ron --verified` subprocess outcomes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreConRonExitKind {
    Accepted,
    Rejected,
    Declined,
    Failed,
}

/// Structured input for verifying the live triple-kernel replay quorum (ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TripleKernelQuorumInput {
    pub nanoda_passed: bool,
    pub nanoda_stack_bytes: u64,
    pub nanoda_decls_checked: usize,
    pub expected_dag_decls: usize,
    pub con_ron_passed: bool,
    pub con_ron_verified_mode: bool,
    pub con_ron_decls_checked: usize,
    pub expected_top_level_decls: usize,
    pub paranoid_passed: bool,
    pub paranoid_fresh_sentinel: bool,
}

/// Structured input for Option B cutover admission prior to `ReleaseEvidence` / `ReleaseReceipt`
/// minting (ZERO `..` wildcards).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionBCutoverAdmissionInput {
    pub export_blake3_matches: bool,
    pub binding_matches: bool,
    pub verification_depth_matches: bool,
    pub statement_authority_matches: bool,
    pub trust_model_matches: bool,
    pub replay_nanoda_stack_bytes: u64,
    pub toolchain_nanoda_stack_bytes: u64,
    pub paranoid_passed: bool,
    pub nanoda_decls_checked: usize,
    pub dag_decl_count: usize,
    pub con_ron_decls_checked: usize,
    pub dag_top_level_decl_count: usize,
    pub axioms_match_export: bool,
    pub all_axioms_permitted: bool,
    pub manifest_spec_id_matches: bool,
    pub manifest_contract_id_matches: bool,
    pub manifest_abi_id_matches: bool,
    pub manifest_closure_matches: bool,
    pub manifest_theorem_ast_matches: bool,
}

/// Private-constructor witness token minted ONLY when [`validate_option_b_cutover_admission`] succeeds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedCutoverAdmission {
    _sealed: (),
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for exact byte-sequence equality.
pub open spec fn spec_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && (forall|i: int| 0 <= i < a.len() ==> a[i] == b[i])
}

/// Pure spec predicate for the exact 3 permitted Lean kernel axioms.
pub open spec fn spec_is_permitted_axiom(a: Seq<u8>) -> bool {
    spec_bytes_eq(a, PERMITTED_AXIOM_PROPEXT@)
        || spec_bytes_eq(a, PERMITTED_AXIOM_CLASSICAL_CHOICE@)
        || spec_bytes_eq(a, PERMITTED_AXIOM_QUOT_SOUND@)
}

/// Pure spec predicate for full triple-kernel quorum satisfaction.
pub open spec fn spec_triple_kernel_quorum_satisfied(q: TripleKernelQuorumInput) -> bool {
    q.nanoda_passed
        && q.nanoda_stack_bytes == RELEASE_CORE_NANODA_STACK_BYTES
        && q.nanoda_decls_checked > 0
        && q.nanoda_decls_checked == q.expected_dag_decls
        && q.con_ron_passed
        && q.con_ron_verified_mode
        && q.con_ron_decls_checked > 0
        && q.con_ron_decls_checked == q.expected_top_level_decls
        && q.paranoid_passed
        && q.paranoid_fresh_sentinel
}

/// Pure spec predicate for full Option B cutover admission prior to receipt minting.
pub open spec fn spec_option_b_cutover_admitted(inp: OptionBCutoverAdmissionInput) -> bool {
    inp.export_blake3_matches
        && inp.binding_matches
        && inp.verification_depth_matches
        && inp.statement_authority_matches
        && inp.trust_model_matches
        && inp.replay_nanoda_stack_bytes == RELEASE_CORE_NANODA_STACK_BYTES
        && inp.toolchain_nanoda_stack_bytes == RELEASE_CORE_NANODA_STACK_BYTES
        && inp.paranoid_passed
        && inp.nanoda_decls_checked > 0
        && inp.nanoda_decls_checked == inp.dag_decl_count
        && inp.con_ron_decls_checked == inp.dag_top_level_decl_count
        && inp.axioms_match_export
        && inp.all_axioms_permitted
        && inp.manifest_spec_id_matches
        && inp.manifest_contract_id_matches
        && inp.manifest_abi_id_matches
        && inp.manifest_closure_matches
        && inp.manifest_theorem_ast_matches
}

/// Proves that `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` are NEVER permitted axioms.
pub proof fn lemma_forbidden_axioms_never_permitted()
    ensures
        !spec_is_permitted_axiom(seq![0x73u8, 0x6fu8, 0x72u8, 0x72u8, 0x79u8, 0x41u8, 0x78u8]),
        !spec_is_permitted_axiom(seq![0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x6fu8, 0x66u8, 0x52u8, 0x65u8, 0x64u8, 0x75u8,
            0x63u8, 0x65u8, 0x42u8, 0x6fu8, 0x6fu8, 0x6cu8]),
        !spec_is_permitted_axiom(seq![0x4cu8, 0x65u8, 0x61u8, 0x6eu8, 0x2eu8, 0x74u8, 0x72u8, 0x75u8, 0x73u8, 0x74u8, 0x43u8,
            0x6fu8, 0x6du8, 0x70u8, 0x69u8, 0x6cu8, 0x65u8, 0x72u8]),
{
    let s1 = seq![0x73u8, 0x6fu8, 0x72u8, 0x72u8, 0x79u8, 0x41u8, 0x78u8];
    assert(s1[0] != PERMITTED_AXIOM_PROPEXT@[0]);
}

} // verus!

/// Exact byte-slice equality verified by Verus.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_bytes_eq(a@, b@),
))]
pub fn exact_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            0 <= i <= a@.len(),
            forall|k: int| 0 <= k < i as int ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Check whether a raw axiom name is in the exact permitted Lean kernel axiom set
/// (`propext`, `Classical.choice`, `Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_is_permitted_axiom(ax@),
))]
pub fn is_permitted_axiom_bytes(ax: &[u8]) -> bool {
    exact_bytes_eq(ax, &PERMITTED_AXIOM_PROPEXT)
        || exact_bytes_eq(ax, &PERMITTED_AXIOM_CLASSICAL_CHOICE)
        || exact_bytes_eq(ax, &PERMITTED_AXIOM_QUOT_SOUND)
}

/// Enforce Option-B-only `ReleaseChecker` ban on `.olean` warm caches.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> !has_warm_olean_cache,
        res.is_err() ==> res == Err(ReleaseCheckerCoreError::OleanCacheForbidden),
))]
pub fn check_no_olean_cache_configured(
    has_warm_olean_cache: bool,
) -> Result<(), ReleaseCheckerCoreError> {
    if has_warm_olean_cache {
        return Err(ReleaseCheckerCoreError::OleanCacheForbidden);
    }
    Ok(())
}

/// Validate exact compiled-in tool-pin custody across all 7 toolchain binaries × {BLAKE3, SHA-256}.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(()) => {
                !has_unpinned_override
                    && nix_store_anchored
                    && (forall|i: int| 0 <= i < RELEASE_CORE_TOOL_PIN_SLOTS as int ==> pin_matches@[i])
            },
            Err(ReleaseCheckerCoreError::UnpinnedToolchainFlag) => has_unpinned_override,
            Err(ReleaseCheckerCoreError::UnanchoredToolchain) => !has_unpinned_override && !nix_store_anchored,
            Err(ReleaseCheckerCoreError::ToolPinMismatch) => {
                !has_unpinned_override
                    && nix_store_anchored
                    && (exists|i: int| 0 <= i < RELEASE_CORE_TOOL_PIN_SLOTS as int && !pin_matches@[i])
            },
            Err(_) => false,
        }
))]
pub fn validate_pinned_toolchain_custody(
    has_unpinned_override: bool,
    nix_store_anchored: bool,
    pin_matches: &[bool; RELEASE_CORE_TOOL_PIN_SLOTS],
) -> Result<(), ReleaseCheckerCoreError> {
    if has_unpinned_override {
        return Err(ReleaseCheckerCoreError::UnpinnedToolchainFlag);
    }
    if !nix_store_anchored {
        return Err(ReleaseCheckerCoreError::UnanchoredToolchain);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            !has_unpinned_override,
            nix_store_anchored,
            0 <= i <= RELEASE_CORE_TOOL_PIN_SLOTS,
            forall|k: int| 0 <= k < i as int ==> pin_matches@[k],
        decreases RELEASE_CORE_TOOL_PIN_SLOTS - i,
    ))]
    while i < RELEASE_CORE_TOOL_PIN_SLOTS {
        if !pin_matches[i] {
            return Err(ReleaseCheckerCoreError::ToolPinMismatch);
        }
        i = i + 1;
    }
    Ok(())
}

/// Validate the live triple-kernel replay quorum (`nanoda_bin` 8 MiB + `con-ron --verified`
/// + `leanchecker-paranoid --fresh`), failing closed on any missing or mismatched kernel check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_triple_kernel_quorum_satisfied(*input),
))]
pub fn validate_triple_kernel_quorum(
    input: &TripleKernelQuorumInput,
) -> Result<(), ReleaseCheckerCoreError> {
    let TripleKernelQuorumInput {
        nanoda_passed,
        nanoda_stack_bytes,
        nanoda_decls_checked,
        expected_dag_decls,
        con_ron_passed,
        con_ron_verified_mode,
        con_ron_decls_checked,
        expected_top_level_decls,
        paranoid_passed,
        paranoid_fresh_sentinel,
    } = *input;

    if nanoda_stack_bytes != RELEASE_CORE_NANODA_STACK_BYTES {
        return Err(ReleaseCheckerCoreError::NanodaStackLimitInvalid);
    }
    if !nanoda_passed || nanoda_decls_checked == 0 || nanoda_decls_checked != expected_dag_decls {
        return Err(ReleaseCheckerCoreError::NanodaFailed);
    }
    if !con_ron_passed
        || !con_ron_verified_mode
        || con_ron_decls_checked == 0
        || con_ron_decls_checked != expected_top_level_decls
    {
        return Err(ReleaseCheckerCoreError::ConRonFailed);
    }
    if !paranoid_passed || !paranoid_fresh_sentinel {
        return Err(ReleaseCheckerCoreError::ParanoidFailed);
    }
    Ok(())
}

/// Validate every Option B cutover admission invariant prior to minting `ReleaseEvidence` /
/// `ReleaseReceipt`, returning a sealed [`VerifiedCutoverAdmission`] witness iff ALL 19 checks hold.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_option_b_cutover_admitted(*input),
))]
pub fn validate_option_b_cutover_admission(
    input: &OptionBCutoverAdmissionInput,
) -> Result<VerifiedCutoverAdmission, ReleaseCheckerCoreError> {
    let OptionBCutoverAdmissionInput {
        export_blake3_matches,
        binding_matches,
        verification_depth_matches,
        statement_authority_matches,
        trust_model_matches,
        replay_nanoda_stack_bytes,
        toolchain_nanoda_stack_bytes,
        paranoid_passed,
        nanoda_decls_checked,
        dag_decl_count,
        con_ron_decls_checked,
        dag_top_level_decl_count,
        axioms_match_export,
        all_axioms_permitted,
        manifest_spec_id_matches,
        manifest_contract_id_matches,
        manifest_abi_id_matches,
        manifest_closure_matches,
        manifest_theorem_ast_matches,
    } = *input;

    if !export_blake3_matches {
        return Err(ReleaseCheckerCoreError::ReplayExportHashMismatch);
    }
    if !binding_matches || !verification_depth_matches || !statement_authority_matches {
        return Err(ReleaseCheckerCoreError::ReplayBindingMismatch);
    }
    if !trust_model_matches {
        return Err(ReleaseCheckerCoreError::TrustModelMismatch);
    }
    if replay_nanoda_stack_bytes != RELEASE_CORE_NANODA_STACK_BYTES
        || toolchain_nanoda_stack_bytes != RELEASE_CORE_NANODA_STACK_BYTES
    {
        return Err(ReleaseCheckerCoreError::NanodaStackLimitInvalid);
    }
    if !paranoid_passed
        || nanoda_decls_checked != dag_decl_count
        || con_ron_decls_checked != dag_top_level_decl_count
        || nanoda_decls_checked == 0
    {
        return Err(ReleaseCheckerCoreError::ReplayIncomplete);
    }
    if !axioms_match_export || !all_axioms_permitted {
        return Err(ReleaseCheckerCoreError::ForbiddenAxiom);
    }
    if !manifest_spec_id_matches
        || !manifest_contract_id_matches
        || !manifest_abi_id_matches
        || !manifest_closure_matches
        || !manifest_theorem_ast_matches
    {
        return Err(ReleaseCheckerCoreError::ManifestMismatch);
    }
    Ok(VerifiedCutoverAdmission { _sealed: () })
}

/// Fail-closed gate for minting a `VerifiedProvenBound` stack bound from live `ReleaseEvidence`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (is_consumer_generated && !is_statement_checked && has_proved_max_stack && has_verified_theorem),
))]
pub fn validate_verified_stack_bound_mint(
    is_consumer_generated: bool,
    is_statement_checked: bool,
    has_proved_max_stack: bool,
    has_verified_theorem: bool,
) -> Result<(), ReleaseCheckerCoreError> {
    if !is_consumer_generated {
        return Err(ReleaseCheckerCoreError::LegacyStatementForbidden);
    }
    if is_statement_checked {
        return Err(ReleaseCheckerCoreError::InvalidVerificationDepth);
    }
    if !has_proved_max_stack || !has_verified_theorem {
        return Err(ReleaseCheckerCoreError::StackBoundUnproved);
    }
    Ok(())
}

/// Classify a `con-ron --verified` subprocess exit code into a closed fail-closed verdict.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (res == CoreConRonExitKind::Accepted) <==> (success && has_exit_code && exit_code == 0i32),
        (res == CoreConRonExitKind::Rejected) <==> (!(success && has_exit_code && exit_code == 0i32) && has_exit_code && exit_code == 1i32),
        (res == CoreConRonExitKind::Declined) <==> (!(success && has_exit_code && exit_code == 0i32) && has_exit_code && exit_code == 2i32),
))]
pub fn classify_con_ron_exit_code(
    success: bool,
    has_exit_code: bool,
    exit_code: i32,
) -> CoreConRonExitKind {
    if success && has_exit_code && exit_code == 0i32 {
        CoreConRonExitKind::Accepted
    } else if has_exit_code && exit_code == 1i32 {
        CoreConRonExitKind::Rejected
    } else if has_exit_code && exit_code == 2i32 {
        CoreConRonExitKind::Declined
    } else {
        CoreConRonExitKind::Failed
    }
}
