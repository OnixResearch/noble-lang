//! Verus-verified `#![no_std]` Crash-Safe Daemon Shell Effect-Trace Refinement Core
//! (`r[DSHELL-TRACE-01]`).
//!
//! Single-source design: every executable transition and trace verifier has exactly
//! one body annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`) and
//! compiled by `rustc` with zero code duplication, zero `unsafe`, zero proof bypasses
//! (`assume`/`admit`/`external_body`), zero `#[allow]`, and zero `..` wildcards.
//!
//! Models and proves crash-safe effect-trace refinement across all 5 Noble daemon/CLI
//! shells under adversarial power-loss / crash injection at ANY syscall boundary `0..N`:
//! 1. `noble-execd`: `WriteTmp -> FsyncTmp -> Rename -> FsyncDir` atomic slot recovery
//!    (zero partial or corrupt slot exposure across crash at any step `k`).
//! 2. `noble-agent-firewall`: `ParseHttp -> PolicyVerify -> EgressScan -> AuditAppend -> Forward`
//!    (zero unauthenticated or unaudited forward under crash or error).
//! 3. `noble-human-signer`: `BurnLeafJournal -> FsyncJournal -> SignLmots -> CommitState -> FsyncStateDir`
//!    with 1-step forward-burn crash recovery (zero SP 800-208 OTS leaf reuse across
//!    crash at ANY syscall boundary, under BOTH durable and lost uncommitted I/O).
//! 4. `noble-iroh-store`: `WriteBlobTmp -> VerifyBlake3 -> FsyncTmp -> AtomicRename -> FsyncDir`
//!    (zero corrupt blob publication across crash at any step `k`).
//! 5. `noble-pack`: `StageSections -> ComputeDigests -> SealHeader -> Sign` deterministic
//!    atomic emit (zero unsealed or partial package emission across crash).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed trace ordering and crash-refinement violation errors across all 5 shells.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DaemonTraceError {
    InvalidInitialState,
    GenerationNotMonotone,
    InvalidStepOrder,
    RenameBeforeFsync,
    ForwardBeforePolicyVerify,
    ForwardBeforeEgressScan,
    ForwardBeforeAudit,
    ForwardAfterDeny,
    CounterOverflow,
    SignBeforeFsyncJournal,
    OtsLeafReuseViolation,
    SignerLeavesExhausted,
    ForwardBurnNotRequired,
    ForwardBurnStateMismatch,
    DigestVerificationFailed,
    FsyncBeforeDigestVerify,
    RenameBeforeDigestVerify,
    SealBeforeDigests,
    SignBeforeSeal,
}

// ============================================================================
// 1. noble-execd: WriteTmp -> FsyncTmp -> Rename -> FsyncDir (+ Crash/Recover)
// ============================================================================

/// Protocol stage for an atomic `noble-execd` slot commit.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecdSlotStage {
    Idle,
    TmpWritten,
    TmpFsynced,
    Renamed,
    Durable,
}

/// Observable OS/storage port effects for `noble-execd`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecdSlotOp {
    WriteTmp { target_gen: u64 },
    FsyncTmp,
    Rename,
    FsyncDir,
    Crash { rename_persisted: bool },
    Recover,
}

/// Abstract crash-safe state for `noble-execd` atomic slot commits.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecdSlotTraceState {
    pub committed_generation: u64,
    pub committed_slot_valid: bool,
    pub staged_generation: u64,
    pub stage: ExecdSlotStage,
    pub exposed_corrupt: bool,
    pub partial_visible: bool,
}

// ============================================================================
// 2. noble-agent-firewall: ParseHttp -> PolicyVerify -> EgressScan -> AuditAppend -> Forward
// ============================================================================

/// Protocol stage for a single `noble-agent-firewall` request turn.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirewallStage {
    Idle,
    HttpParsed,
    PolicyVerified,
    EgressClean,
    Audited,
    Forwarded,
    Denied,
}

/// Observable port effects for `noble-agent-firewall`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FirewallOp {
    ParseHttp,
    PolicyVerify { policy_allowed: bool },
    EgressScan { egress_clean: bool },
    AuditAppend,
    Forward,
    Crash,
}

/// Abstract crash-safe state for `noble-agent-firewall`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FirewallTraceState {
    pub stage: FirewallStage,
    pub forwarded_count: u64,
    pub audited_forwarded_count: u64,
    pub denied_count: u64,
    pub unauthenticated_forward: bool,
}

// ============================================================================
// 3. noble-human-signer: BurnLeafJournal -> FsyncJournal -> SignLmots -> CommitState -> FsyncStateDir
// ============================================================================

/// Protocol stage for stateful SP 800-208 OTS leaf consumption in `noble-human-signer`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignerStage {
    Idle,
    JournalAppended,
    JournalFsynced,
    Signed,
    StateCommitted,
    NeedsForwardBurn,
}

/// Observable port effects for `noble-human-signer`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignerOp {
    BurnLeafJournal { leaf_idx: u32 },
    FsyncJournal,
    SignLmots { leaf_idx: u32 },
    CommitState,
    FsyncStateDir,
    Crash { uncommitted_io_persisted: bool },
    RecoverForwardBurn,
}

/// Abstract crash-safe state for `noble-human-signer`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignerTraceState {
    pub max_leaves: u32,
    pub state_cursor: u32,
    pub journal_cursor: u32,
    pub journal_durable: bool,
    pub highest_signed_leaf_plus_one: u32,
    pub stage: SignerStage,
    pub ots_leaf_reused: bool,
}

// ============================================================================
// 4. noble-iroh-store: WriteBlobTmp -> VerifyBlake3 -> FsyncTmp -> AtomicRename -> FsyncDir
// ============================================================================

/// Protocol stage for content-addressed blob publication in `noble-iroh-store`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IrohBlobStage {
    Idle,
    TmpWritten,
    DigestVerified,
    TmpFsynced,
    Renamed,
    Published,
}

/// Observable port effects for `noble-iroh-store`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IrohBlobOp {
    WriteBlobTmp { digest_matches: bool },
    VerifyBlake3,
    FsyncTmp,
    AtomicRename,
    FsyncDir,
    Crash,
}

/// Abstract crash-safe state for `noble-iroh-store`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IrohBlobTraceState {
    pub stage: IrohBlobStage,
    pub tmp_digest_matches: bool,
    pub published_valid_blobs: u64,
    pub corrupt_blob_published: bool,
}

// ============================================================================
// 5. noble-pack: StageSections -> ComputeDigests -> SealHeader -> Sign
// ============================================================================

/// Protocol stage for deterministic atomic `.npkg` emission in `noble-pack`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackEmitStage {
    Idle,
    SectionsStaged,
    DigestsComputed,
    HeaderSealed,
    Emitted,
}

/// Observable port effects for `noble-pack`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackEmitOp {
    StageSections,
    ComputeDigests,
    SealHeader,
    Sign,
    Crash,
}

/// Abstract crash-safe state for `noble-pack`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackEmitTraceState {
    pub stage: PackEmitStage,
    pub emitted_packages: u64,
    pub unsealed_or_corrupt_emit: bool,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Safety invariant for `noble-execd`: never exposes partial or corrupt slots,
/// committed slot always remains valid, and any staged generation strictly exceeds
/// the previously committed generation.
pub open spec fn spec_execd_slot_inv(s: ExecdSlotTraceState) -> bool {
    s.committed_slot_valid
        && !s.exposed_corrupt
        && !s.partial_visible
        && match s.stage {
            ExecdSlotStage::Idle => true,
            ExecdSlotStage::TmpWritten => s.staged_generation > s.committed_generation,
            ExecdSlotStage::TmpFsynced => s.staged_generation > s.committed_generation,
            ExecdSlotStage::Renamed => s.staged_generation > s.committed_generation,
            ExecdSlotStage::Durable => s.committed_generation >= s.staged_generation,
        }
}

/// Safety invariant for `noble-agent-firewall`: zero unauthenticated forwards
/// and exact 1-to-1 audit accounting for every forwarded request.
pub open spec fn spec_firewall_inv(s: FirewallTraceState) -> bool {
    !s.unauthenticated_forward && s.forwarded_count == s.audited_forwarded_count
}

/// Safety invariant for `noble-human-signer`:
/// - `state_cursor <= journal_cursor <= max_leaves`
/// - `journal_cursor <= state_cursor + 1` (strict 1-step forward-burn bound)
/// - `highest_signed_leaf_plus_one <= journal_cursor`
/// - If the journal is not yet durable, NO leaf `>= state_cursor` has ever been signed
/// - At `Idle` or `StateCommitted`, `state_cursor == journal_cursor`
/// - At `JournalFsynced`, `journal_durable` holds and `journal_cursor == state_cursor + 1`
/// - At `NeedsForwardBurn`, `journal_durable` holds and `journal_cursor == state_cursor + 1`
/// - `ots_leaf_reused` is ALWAYS `false`.
pub open spec fn spec_signer_inv(s: SignerTraceState) -> bool {
    s.max_leaves > 0u32
        && s.state_cursor <= s.journal_cursor
        && s.journal_cursor <= s.max_leaves
        && (s.journal_cursor as int) <= (s.state_cursor as int) + 1
        && s.highest_signed_leaf_plus_one <= s.journal_cursor
        && (!s.journal_durable ==> s.highest_signed_leaf_plus_one <= s.state_cursor)
        && !s.ots_leaf_reused
        && match s.stage {
            SignerStage::Idle => s.state_cursor == s.journal_cursor,
            SignerStage::JournalAppended => {
                !s.journal_durable
                    && (s.journal_cursor as int) == (s.state_cursor as int) + 1
                    && s.highest_signed_leaf_plus_one <= s.state_cursor
            },
            SignerStage::JournalFsynced => {
                s.journal_durable
                    && (s.journal_cursor as int) == (s.state_cursor as int) + 1
                    && s.highest_signed_leaf_plus_one <= s.state_cursor
            },
            SignerStage::Signed => {
                s.journal_durable
                    && (s.journal_cursor as int) == (s.state_cursor as int) + 1
                    && s.highest_signed_leaf_plus_one == s.journal_cursor
            },
            SignerStage::StateCommitted => {
                s.journal_durable
                    && s.state_cursor == s.journal_cursor
                    && s.highest_signed_leaf_plus_one <= s.state_cursor
            },
            SignerStage::NeedsForwardBurn => {
                s.journal_durable
                    && (s.journal_cursor as int) == (s.state_cursor as int) + 1
            },
        }
}

/// Safety invariant for `noble-iroh-store`: zero corrupt blobs are ever published,
/// and any stage at or past `DigestVerified` guarantees `tmp_digest_matches`.
pub open spec fn spec_iroh_blob_inv(s: IrohBlobTraceState) -> bool {
    !s.corrupt_blob_published
        && match s.stage {
            IrohBlobStage::Idle => true,
            IrohBlobStage::TmpWritten => true,
            IrohBlobStage::DigestVerified => s.tmp_digest_matches,
            IrohBlobStage::TmpFsynced => s.tmp_digest_matches,
            IrohBlobStage::Renamed => s.tmp_digest_matches,
            IrohBlobStage::Published => true,
        }
}

/// Safety invariant for `noble-pack`: zero unsealed or corrupt packages are ever emitted.
pub open spec fn spec_pack_emit_inv(s: PackEmitTraceState) -> bool {
    !s.unsealed_or_corrupt_emit
}

/// Proof theorem: for `noble-execd`, a `Crash` at ANY step `k` (whether `rename_persisted`
/// is `true` or `false`) preserves `spec_execd_slot_inv`, never exposes partial/corrupt
/// slots, and never rolls back `committed_generation`.
pub proof fn lemma_execd_crash_at_any_step_safe(
    s: ExecdSlotTraceState,
    rename_persisted: bool,
)
    requires
        spec_execd_slot_inv(s),
    ensures
        ({
            let next_committed = match s.stage {
                ExecdSlotStage::Renamed => {
                    if rename_persisted {
                        s.staged_generation
                    } else {
                        s.committed_generation
                    }
                },
                ExecdSlotStage::Idle
                | ExecdSlotStage::TmpWritten
                | ExecdSlotStage::TmpFsynced
                | ExecdSlotStage::Durable => s.committed_generation,
            };
            let post = ExecdSlotTraceState {
                committed_generation: next_committed,
                committed_slot_valid: s.committed_slot_valid,
                staged_generation: next_committed,
                stage: ExecdSlotStage::Idle,
                exposed_corrupt: false,
                partial_visible: false,
            };
            spec_execd_slot_inv(post)
                && post.committed_generation >= s.committed_generation
                && !post.exposed_corrupt
                && !post.partial_visible
        }),
{
}

/// Proof theorem: for `noble-human-signer`, across ANY crash at ANY stage and BOTH
/// disk outcomes (`uncommitted_io_persisted = false | true`), recovery produces a
/// valid state whose next signable leaf is STRICTLY greater than EVERY previously
/// signed leaf (`next_signable_leaf >= pre.highest_signed_leaf_plus_one`).
pub proof fn lemma_signer_crash_never_reuses_ots_leaf(
    s: SignerTraceState,
    uncommitted_io_persisted: bool,
    prev_signed_leaf: u32,
)
    requires
        spec_signer_inv(s),
        prev_signed_leaf < s.highest_signed_leaf_plus_one,
    ensures
        ({
            let after_crash = match s.stage {
                SignerStage::Idle => SignerTraceState {
                    max_leaves: s.max_leaves,
                    state_cursor: s.state_cursor,
                    journal_cursor: s.journal_cursor,
                    journal_durable: s.journal_durable,
                    highest_signed_leaf_plus_one: s.highest_signed_leaf_plus_one,
                    stage: SignerStage::Idle,
                    ots_leaf_reused: false,
                },
                SignerStage::JournalAppended => {
                    if uncommitted_io_persisted {
                        SignerTraceState {
                            max_leaves: s.max_leaves,
                            state_cursor: s.state_cursor,
                            journal_cursor: s.journal_cursor,
                            journal_durable: true,
                            highest_signed_leaf_plus_one: s.highest_signed_leaf_plus_one,
                            stage: SignerStage::NeedsForwardBurn,
                            ots_leaf_reused: false,
                        }
                    } else {
                        SignerTraceState {
                            max_leaves: s.max_leaves,
                            state_cursor: s.state_cursor,
                            journal_cursor: s.state_cursor,
                            journal_durable: false,
                            highest_signed_leaf_plus_one: s.highest_signed_leaf_plus_one,
                            stage: SignerStage::Idle,
                            ots_leaf_reused: false,
                        }
                    }
                },
                SignerStage::JournalFsynced
                | SignerStage::Signed
                | SignerStage::NeedsForwardBurn => SignerTraceState {
                    max_leaves: s.max_leaves,
                    state_cursor: s.state_cursor,
                    journal_cursor: s.journal_cursor,
                    journal_durable: true,
                    highest_signed_leaf_plus_one: s.highest_signed_leaf_plus_one,
                    stage: SignerStage::NeedsForwardBurn,
                    ots_leaf_reused: false,
                },
                SignerStage::StateCommitted => SignerTraceState {
                    max_leaves: s.max_leaves,
                    state_cursor: s.state_cursor,
                    journal_cursor: s.journal_cursor,
                    journal_durable: s.journal_durable,
                    highest_signed_leaf_plus_one: s.highest_signed_leaf_plus_one,
                    stage: SignerStage::Idle,
                    ots_leaf_reused: false,
                },
            };
            let recovered_cursor = match after_crash.stage {
                SignerStage::NeedsForwardBurn => after_crash.journal_cursor,
                SignerStage::Idle
                | SignerStage::JournalAppended
                | SignerStage::JournalFsynced
                | SignerStage::Signed
                | SignerStage::StateCommitted => after_crash.state_cursor,
            };
            spec_signer_inv(after_crash)
                && recovered_cursor >= s.highest_signed_leaf_plus_one
                && prev_signed_leaf < recovered_cursor
                && prev_signed_leaf != recovered_cursor
        }),
{
}

/// Cross-daemon refinement soundness theorem: all 5 initial daemon shell states
/// satisfy their respective crash-safety invariants simultaneously.
pub proof fn lemma_all_five_daemons_initial_invariants(
    execd_gen: u64,
    signer_max_leaves: u32,
)
    requires
        signer_max_leaves > 0u32,
    ensures
        spec_execd_slot_inv(ExecdSlotTraceState {
            committed_generation: execd_gen,
            committed_slot_valid: true,
            staged_generation: execd_gen,
            stage: ExecdSlotStage::Idle,
            exposed_corrupt: false,
            partial_visible: false,
        }),
        spec_firewall_inv(FirewallTraceState {
            stage: FirewallStage::Idle,
            forwarded_count: 0u64,
            audited_forwarded_count: 0u64,
            denied_count: 0u64,
            unauthenticated_forward: false,
        }),
        spec_signer_inv(SignerTraceState {
            max_leaves: signer_max_leaves,
            state_cursor: 0u32,
            journal_cursor: 0u32,
            journal_durable: true,
            highest_signed_leaf_plus_one: 0u32,
            stage: SignerStage::Idle,
            ots_leaf_reused: false,
        }),
        spec_iroh_blob_inv(IrohBlobTraceState {
            stage: IrohBlobStage::Idle,
            tmp_digest_matches: false,
            published_valid_blobs: 0u64,
            corrupt_blob_published: false,
        }),
        spec_pack_emit_inv(PackEmitTraceState {
            stage: PackEmitStage::Idle,
            emitted_packages: 0u64,
            unsealed_or_corrupt_emit: false,
        }),
{
}

} // verus!

// ============================================================================
// Executable Constructors (Single-Source Verus + Rust)
// ============================================================================

/// Initial crash-safe state for `noble-execd`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_execd_slot_inv(res),
            res.committed_generation == initial_generation,
            res.stage == ExecdSlotStage::Idle,
    )
)]
pub fn init_execd_slot_trace(initial_generation: u64) -> ExecdSlotTraceState {
    ExecdSlotTraceState {
        committed_generation: initial_generation,
        committed_slot_valid: true,
        staged_generation: initial_generation,
        stage: ExecdSlotStage::Idle,
        exposed_corrupt: false,
        partial_visible: false,
    }
}

/// Initial crash-safe state for `noble-agent-firewall`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_firewall_inv(res),
            res.stage == FirewallStage::Idle,
            res.forwarded_count == 0u64,
    )
)]
pub fn init_firewall_trace() -> FirewallTraceState {
    FirewallTraceState {
        stage: FirewallStage::Idle,
        forwarded_count: 0,
        audited_forwarded_count: 0,
        denied_count: 0,
        unauthenticated_forward: false,
    }
}

/// Initial crash-safe state for `noble-human-signer`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> max_leaves > 0u32,
            match res {
                Ok(st) => spec_signer_inv(st)
                    && st.max_leaves == max_leaves
                    && st.state_cursor == 0u32
                    && st.journal_cursor == 0u32
                    && st.highest_signed_leaf_plus_one == 0u32,
                Err(DaemonTraceError::InvalidInitialState) => max_leaves == 0u32,
                Err(_) => false,
            },
    )
)]
pub fn init_signer_trace(max_leaves: u32) -> Result<SignerTraceState, DaemonTraceError> {
    if max_leaves == 0 {
        return Err(DaemonTraceError::InvalidInitialState);
    }
    Ok(SignerTraceState {
        max_leaves,
        state_cursor: 0,
        journal_cursor: 0,
        journal_durable: true,
        highest_signed_leaf_plus_one: 0,
        stage: SignerStage::Idle,
        ots_leaf_reused: false,
    })
}

/// Initial crash-safe state for `noble-iroh-store`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_iroh_blob_inv(res),
            res.stage == IrohBlobStage::Idle,
            res.published_valid_blobs == 0u64,
    )
)]
pub fn init_iroh_blob_trace() -> IrohBlobTraceState {
    IrohBlobTraceState {
        stage: IrohBlobStage::Idle,
        tmp_digest_matches: false,
        published_valid_blobs: 0,
        corrupt_blob_published: false,
    }
}

/// Initial crash-safe state for `noble-pack`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            spec_pack_emit_inv(res),
            res.stage == PackEmitStage::Idle,
            res.emitted_packages == 0u64,
    )
)]
pub fn init_pack_emit_trace() -> PackEmitTraceState {
    PackEmitTraceState {
        stage: PackEmitStage::Idle,
        emitted_packages: 0,
        unsealed_or_corrupt_emit: false,
    }
}

// ============================================================================
// Executable Single-Step Transition Verifiers (All 5 Shells)
// ============================================================================

/// Single-step effect-trace transition for `noble-execd`.
/// Enforces `WriteTmp -> FsyncTmp -> Rename -> FsyncDir`, rejects `RenameBeforeFsync`
/// and non-monotone generations, and proves crash safety at every step.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_execd_slot_inv(state),
        ensures
            match res {
                Ok(next) => {
                    spec_execd_slot_inv(next)
                        && next.committed_generation >= state.committed_generation
                        && !next.exposed_corrupt
                        && !next.partial_visible
                },
                Err(DaemonTraceError::RenameBeforeFsync) => {
                    match (op, state.stage) {
                        (ExecdSlotOp::Rename, ExecdSlotStage::Idle)
                        | (ExecdSlotOp::Rename, ExecdSlotStage::TmpWritten) => true,
                        _ => false,
                    }
                },
                Err(_) => true,
            },
            match (op, state.stage) {
                (ExecdSlotOp::Rename, ExecdSlotStage::Idle)
                | (ExecdSlotOp::Rename, ExecdSlotStage::TmpWritten) => {
                    res == Err(DaemonTraceError::RenameBeforeFsync)
                },
                _ => true,
            },
    )
)]
pub fn step_execd_slot_trace(
    state: ExecdSlotTraceState,
    op: ExecdSlotOp,
) -> Result<ExecdSlotTraceState, DaemonTraceError> {
    let ExecdSlotTraceState {
        committed_generation,
        committed_slot_valid,
        staged_generation,
        stage,
        exposed_corrupt,
        partial_visible,
    } = state;

    if !committed_slot_valid || exposed_corrupt || partial_visible {
        return Err(DaemonTraceError::InvalidInitialState);
    }

    match op {
        ExecdSlotOp::WriteTmp { target_gen } => match stage {
            ExecdSlotStage::Idle | ExecdSlotStage::Durable => {
                if target_gen <= committed_generation {
                    return Err(DaemonTraceError::GenerationNotMonotone);
                }
                Ok(ExecdSlotTraceState {
                    committed_generation,
                    committed_slot_valid,
                    staged_generation: target_gen,
                    stage: ExecdSlotStage::TmpWritten,
                    exposed_corrupt: false,
                    partial_visible: false,
                })
            }
            ExecdSlotStage::TmpWritten
            | ExecdSlotStage::TmpFsynced
            | ExecdSlotStage::Renamed => Err(DaemonTraceError::InvalidStepOrder),
        },
        ExecdSlotOp::FsyncTmp => match stage {
            ExecdSlotStage::TmpWritten => Ok(ExecdSlotTraceState {
                committed_generation,
                committed_slot_valid,
                staged_generation,
                stage: ExecdSlotStage::TmpFsynced,
                exposed_corrupt: false,
                partial_visible: false,
            }),
            ExecdSlotStage::Idle
            | ExecdSlotStage::TmpFsynced
            | ExecdSlotStage::Renamed
            | ExecdSlotStage::Durable => Err(DaemonTraceError::InvalidStepOrder),
        },
        ExecdSlotOp::Rename => match stage {
            ExecdSlotStage::TmpFsynced => Ok(ExecdSlotTraceState {
                committed_generation,
                committed_slot_valid,
                staged_generation,
                stage: ExecdSlotStage::Renamed,
                exposed_corrupt: false,
                partial_visible: false,
            }),
            ExecdSlotStage::Idle | ExecdSlotStage::TmpWritten => {
                Err(DaemonTraceError::RenameBeforeFsync)
            }
            ExecdSlotStage::Renamed | ExecdSlotStage::Durable => {
                Err(DaemonTraceError::InvalidStepOrder)
            }
        },
        ExecdSlotOp::FsyncDir => match stage {
            ExecdSlotStage::Renamed => Ok(ExecdSlotTraceState {
                committed_generation: staged_generation,
                committed_slot_valid: true,
                staged_generation,
                stage: ExecdSlotStage::Durable,
                exposed_corrupt: false,
                partial_visible: false,
            }),
            ExecdSlotStage::Idle
            | ExecdSlotStage::TmpWritten
            | ExecdSlotStage::TmpFsynced
            | ExecdSlotStage::Durable => Err(DaemonTraceError::InvalidStepOrder),
        },
        ExecdSlotOp::Crash { rename_persisted } => {
            let next_committed = match stage {
                ExecdSlotStage::Renamed => {
                    if rename_persisted {
                        staged_generation
                    } else {
                        committed_generation
                    }
                }
                ExecdSlotStage::Idle
                | ExecdSlotStage::TmpWritten
                | ExecdSlotStage::TmpFsynced
                | ExecdSlotStage::Durable => committed_generation,
            };
            Ok(ExecdSlotTraceState {
                committed_generation: next_committed,
                committed_slot_valid: true,
                staged_generation: next_committed,
                stage: ExecdSlotStage::Idle,
                exposed_corrupt: false,
                partial_visible: false,
            })
        }
        ExecdSlotOp::Recover => match stage {
            ExecdSlotStage::Idle | ExecdSlotStage::Durable => Ok(ExecdSlotTraceState {
                committed_generation,
                committed_slot_valid: true,
                staged_generation: committed_generation,
                stage: ExecdSlotStage::Idle,
                exposed_corrupt: false,
                partial_visible: false,
            }),
            ExecdSlotStage::TmpWritten
            | ExecdSlotStage::TmpFsynced
            | ExecdSlotStage::Renamed => Err(DaemonTraceError::InvalidStepOrder),
        },
    }
}

/// Single-step effect-trace transition for `noble-agent-firewall`.
/// Enforces strict `ParseHttp -> PolicyVerify -> EgressScan -> AuditAppend -> Forward`
/// ordering and proves zero unauthenticated forward under any crash or error.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_firewall_inv(state),
        ensures
            match res {
                Ok(next) => {
                    spec_firewall_inv(next)
                        && !next.unauthenticated_forward
                        && next.forwarded_count >= state.forwarded_count
                },
                Err(_) => true,
            },
            match (op, state.stage) {
                (FirewallOp::Forward, FirewallStage::Idle)
                | (FirewallOp::Forward, FirewallStage::HttpParsed) => {
                    res == Err(DaemonTraceError::ForwardBeforePolicyVerify)
                },
                (FirewallOp::Forward, FirewallStage::PolicyVerified) => {
                    res == Err(DaemonTraceError::ForwardBeforeEgressScan)
                },
                (FirewallOp::Forward, FirewallStage::EgressClean) => {
                    res == Err(DaemonTraceError::ForwardBeforeAudit)
                },
                (FirewallOp::Forward, FirewallStage::Denied) => {
                    res == Err(DaemonTraceError::ForwardAfterDeny)
                },
                _ => true,
            },
    )
)]
pub fn step_firewall_trace(
    state: FirewallTraceState,
    op: FirewallOp,
) -> Result<FirewallTraceState, DaemonTraceError> {
    let FirewallTraceState {
        stage,
        forwarded_count,
        audited_forwarded_count,
        denied_count,
        unauthenticated_forward,
    } = state;

    if unauthenticated_forward || forwarded_count != audited_forwarded_count {
        return Err(DaemonTraceError::InvalidInitialState);
    }

    match op {
        FirewallOp::ParseHttp => match stage {
            FirewallStage::Idle | FirewallStage::Forwarded | FirewallStage::Denied => {
                Ok(FirewallTraceState {
                    stage: FirewallStage::HttpParsed,
                    forwarded_count,
                    audited_forwarded_count,
                    denied_count,
                    unauthenticated_forward: false,
                })
            }
            FirewallStage::HttpParsed
            | FirewallStage::PolicyVerified
            | FirewallStage::EgressClean
            | FirewallStage::Audited => Err(DaemonTraceError::InvalidStepOrder),
        },
        FirewallOp::PolicyVerify { policy_allowed } => match stage {
            FirewallStage::HttpParsed => {
                if policy_allowed {
                    Ok(FirewallTraceState {
                        stage: FirewallStage::PolicyVerified,
                        forwarded_count,
                        audited_forwarded_count,
                        denied_count,
                        unauthenticated_forward: false,
                    })
                } else {
                    let next_denied = match denied_count.checked_add(1) {
                        Some(v) => v,
                        None => return Err(DaemonTraceError::CounterOverflow),
                    };
                    Ok(FirewallTraceState {
                        stage: FirewallStage::Denied,
                        forwarded_count,
                        audited_forwarded_count,
                        denied_count: next_denied,
                        unauthenticated_forward: false,
                    })
                }
            }
            FirewallStage::Idle
            | FirewallStage::PolicyVerified
            | FirewallStage::EgressClean
            | FirewallStage::Audited
            | FirewallStage::Forwarded
            | FirewallStage::Denied => Err(DaemonTraceError::InvalidStepOrder),
        },
        FirewallOp::EgressScan { egress_clean } => match stage {
            FirewallStage::PolicyVerified => {
                if egress_clean {
                    Ok(FirewallTraceState {
                        stage: FirewallStage::EgressClean,
                        forwarded_count,
                        audited_forwarded_count,
                        denied_count,
                        unauthenticated_forward: false,
                    })
                } else {
                    let next_denied = match denied_count.checked_add(1) {
                        Some(v) => v,
                        None => return Err(DaemonTraceError::CounterOverflow),
                    };
                    Ok(FirewallTraceState {
                        stage: FirewallStage::Denied,
                        forwarded_count,
                        audited_forwarded_count,
                        denied_count: next_denied,
                        unauthenticated_forward: false,
                    })
                }
            }
            FirewallStage::Idle
            | FirewallStage::HttpParsed
            | FirewallStage::EgressClean
            | FirewallStage::Audited
            | FirewallStage::Forwarded
            | FirewallStage::Denied => Err(DaemonTraceError::InvalidStepOrder),
        },
        FirewallOp::AuditAppend => match stage {
            FirewallStage::EgressClean => Ok(FirewallTraceState {
                stage: FirewallStage::Audited,
                forwarded_count,
                audited_forwarded_count,
                denied_count,
                unauthenticated_forward: false,
            }),
            FirewallStage::Denied => Ok(FirewallTraceState {
                stage: FirewallStage::Denied,
                forwarded_count,
                audited_forwarded_count,
                denied_count,
                unauthenticated_forward: false,
            }),
            FirewallStage::Idle
            | FirewallStage::HttpParsed
            | FirewallStage::PolicyVerified
            | FirewallStage::Audited
            | FirewallStage::Forwarded => Err(DaemonTraceError::InvalidStepOrder),
        },
        FirewallOp::Forward => match stage {
            FirewallStage::Audited => {
                let next_fwd = match forwarded_count.checked_add(1) {
                    Some(v) => v,
                    None => return Err(DaemonTraceError::CounterOverflow),
                };
                let next_aud = match audited_forwarded_count.checked_add(1) {
                    Some(v) => v,
                    None => return Err(DaemonTraceError::CounterOverflow),
                };
                Ok(FirewallTraceState {
                    stage: FirewallStage::Forwarded,
                    forwarded_count: next_fwd,
                    audited_forwarded_count: next_aud,
                    denied_count,
                    unauthenticated_forward: false,
                })
            }
            FirewallStage::Idle | FirewallStage::HttpParsed => {
                Err(DaemonTraceError::ForwardBeforePolicyVerify)
            }
            FirewallStage::PolicyVerified => Err(DaemonTraceError::ForwardBeforeEgressScan),
            FirewallStage::EgressClean => Err(DaemonTraceError::ForwardBeforeAudit),
            FirewallStage::Denied => Err(DaemonTraceError::ForwardAfterDeny),
            FirewallStage::Forwarded => Err(DaemonTraceError::InvalidStepOrder),
        },
        FirewallOp::Crash => Ok(FirewallTraceState {
            stage: FirewallStage::Idle,
            forwarded_count,
            audited_forwarded_count,
            denied_count,
            unauthenticated_forward: false,
        }),
    }
}

/// Single-step effect-trace transition for `noble-human-signer`.
/// Enforces `BurnLeafJournal -> FsyncJournal -> SignLmots -> CommitState -> FsyncStateDir`
/// + 1-step forward-burn crash recovery, proving ZERO OTS leaf reuse across crashes at
/// any syscall boundary and rejecting `SignBeforeFsyncJournal`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_signer_inv(state),
        ensures
            match res {
                Ok(next) => {
                    spec_signer_inv(next)
                        && !next.ots_leaf_reused
                        && next.state_cursor >= state.state_cursor
                        && next.highest_signed_leaf_plus_one >= state.highest_signed_leaf_plus_one
                },
                Err(_) => true,
            },
            match (op, state.stage) {
                (SignerOp::SignLmots { leaf_idx: _ }, SignerStage::Idle)
                | (SignerOp::SignLmots { leaf_idx: _ }, SignerStage::JournalAppended) => {
                    res == Err(DaemonTraceError::SignBeforeFsyncJournal)
                },
                _ => true,
            },
    )
)]
pub fn step_signer_trace(
    state: SignerTraceState,
    op: SignerOp,
) -> Result<SignerTraceState, DaemonTraceError> {
    let SignerTraceState {
        max_leaves,
        state_cursor,
        journal_cursor,
        journal_durable,
        highest_signed_leaf_plus_one,
        stage,
        ots_leaf_reused,
    } = state;

    if max_leaves == 0 || ots_leaf_reused || state_cursor > journal_cursor || journal_cursor > max_leaves {
        return Err(DaemonTraceError::InvalidInitialState);
    }

    match op {
        SignerOp::BurnLeafJournal { leaf_idx } => match stage {
            SignerStage::Idle => {
                if state_cursor != journal_cursor {
                    return Err(DaemonTraceError::ForwardBurnStateMismatch);
                }
                if state_cursor >= max_leaves {
                    return Err(DaemonTraceError::SignerLeavesExhausted);
                }
                if leaf_idx != state_cursor || leaf_idx < highest_signed_leaf_plus_one {
                    return Err(DaemonTraceError::OtsLeafReuseViolation);
                }
                let next_journal = match state_cursor.checked_add(1) {
                    Some(v) => v,
                    None => return Err(DaemonTraceError::SignerLeavesExhausted),
                };
                Ok(SignerTraceState {
                    max_leaves,
                    state_cursor,
                    journal_cursor: next_journal,
                    journal_durable: false,
                    highest_signed_leaf_plus_one,
                    stage: SignerStage::JournalAppended,
                    ots_leaf_reused: false,
                })
            }
            SignerStage::JournalAppended
            | SignerStage::JournalFsynced
            | SignerStage::Signed
            | SignerStage::StateCommitted
            | SignerStage::NeedsForwardBurn => Err(DaemonTraceError::InvalidStepOrder),
        },
        SignerOp::FsyncJournal => match stage {
            SignerStage::JournalAppended => Ok(SignerTraceState {
                max_leaves,
                state_cursor,
                journal_cursor,
                journal_durable: true,
                highest_signed_leaf_plus_one,
                stage: SignerStage::JournalFsynced,
                ots_leaf_reused: false,
            }),
            SignerStage::Idle
            | SignerStage::JournalFsynced
            | SignerStage::Signed
            | SignerStage::StateCommitted
            | SignerStage::NeedsForwardBurn => Err(DaemonTraceError::InvalidStepOrder),
        },
        SignerOp::SignLmots { leaf_idx } => match stage {
            SignerStage::JournalFsynced => {
                if !journal_durable {
                    return Err(DaemonTraceError::SignBeforeFsyncJournal);
                }
                if leaf_idx != state_cursor || leaf_idx < highest_signed_leaf_plus_one {
                    return Err(DaemonTraceError::OtsLeafReuseViolation);
                }
                let next_signed_plus_one = match leaf_idx.checked_add(1) {
                    Some(v) => v,
                    None => return Err(DaemonTraceError::SignerLeavesExhausted),
                };
                if next_signed_plus_one != journal_cursor {
                    return Err(DaemonTraceError::OtsLeafReuseViolation);
                }
                Ok(SignerTraceState {
                    max_leaves,
                    state_cursor,
                    journal_cursor,
                    journal_durable: true,
                    highest_signed_leaf_plus_one: next_signed_plus_one,
                    stage: SignerStage::Signed,
                    ots_leaf_reused: false,
                })
            }
            SignerStage::Idle | SignerStage::JournalAppended => {
                Err(DaemonTraceError::SignBeforeFsyncJournal)
            }
            SignerStage::Signed
            | SignerStage::StateCommitted
            | SignerStage::NeedsForwardBurn => Err(DaemonTraceError::OtsLeafReuseViolation),
        },
        SignerOp::CommitState => match stage {
            SignerStage::Signed => Ok(SignerTraceState {
                max_leaves,
                state_cursor: journal_cursor,
                journal_cursor,
                journal_durable: true,
                highest_signed_leaf_plus_one,
                stage: SignerStage::StateCommitted,
                ots_leaf_reused: false,
            }),
            SignerStage::Idle
            | SignerStage::JournalAppended
            | SignerStage::JournalFsynced
            | SignerStage::StateCommitted
            | SignerStage::NeedsForwardBurn => Err(DaemonTraceError::InvalidStepOrder),
        },
        SignerOp::FsyncStateDir => match stage {
            SignerStage::StateCommitted => Ok(SignerTraceState {
                max_leaves,
                state_cursor,
                journal_cursor,
                journal_durable: true,
                highest_signed_leaf_plus_one,
                stage: SignerStage::Idle,
                ots_leaf_reused: false,
            }),
            SignerStage::Idle
            | SignerStage::JournalAppended
            | SignerStage::JournalFsynced
            | SignerStage::Signed
            | SignerStage::NeedsForwardBurn => Err(DaemonTraceError::InvalidStepOrder),
        },
        SignerOp::Crash {
            uncommitted_io_persisted,
        } => match stage {
            SignerStage::Idle | SignerStage::StateCommitted => Ok(SignerTraceState {
                max_leaves,
                state_cursor,
                journal_cursor,
                journal_durable,
                highest_signed_leaf_plus_one,
                stage: SignerStage::Idle,
                ots_leaf_reused: false,
            }),
            SignerStage::JournalAppended => {
                if uncommitted_io_persisted {
                    Ok(SignerTraceState {
                        max_leaves,
                        state_cursor,
                        journal_cursor,
                        journal_durable: true,
                        highest_signed_leaf_plus_one,
                        stage: SignerStage::NeedsForwardBurn,
                        ots_leaf_reused: false,
                    })
                } else {
                    Ok(SignerTraceState {
                        max_leaves,
                        state_cursor,
                        journal_cursor: state_cursor,
                        journal_durable: false,
                        highest_signed_leaf_plus_one,
                        stage: SignerStage::Idle,
                        ots_leaf_reused: false,
                    })
                }
            }
            SignerStage::JournalFsynced
            | SignerStage::Signed
            | SignerStage::NeedsForwardBurn => Ok(SignerTraceState {
                max_leaves,
                state_cursor,
                journal_cursor,
                journal_durable: true,
                highest_signed_leaf_plus_one,
                stage: SignerStage::NeedsForwardBurn,
                ots_leaf_reused: false,
            }),
        },
        SignerOp::RecoverForwardBurn => match stage {
            SignerStage::NeedsForwardBurn => {
                if !journal_durable || state_cursor >= journal_cursor {
                    return Err(DaemonTraceError::ForwardBurnStateMismatch);
                }
                Ok(SignerTraceState {
                    max_leaves,
                    state_cursor: journal_cursor,
                    journal_cursor,
                    journal_durable: true,
                    highest_signed_leaf_plus_one,
                    stage: SignerStage::Idle,
                    ots_leaf_reused: false,
                })
            }
            SignerStage::Idle => Ok(SignerTraceState {
                max_leaves,
                state_cursor,
                journal_cursor,
                journal_durable,
                highest_signed_leaf_plus_one,
                stage: SignerStage::Idle,
                ots_leaf_reused: false,
            }),
            SignerStage::JournalAppended
            | SignerStage::JournalFsynced
            | SignerStage::Signed
            | SignerStage::StateCommitted => Err(DaemonTraceError::ForwardBurnNotRequired),
        },
    }
}

/// Single-step effect-trace transition for `noble-iroh-store`.
/// Enforces `WriteBlobTmp -> VerifyBlake3 -> FsyncTmp -> AtomicRename -> FsyncDir`
/// and proves zero corrupt blob publication across crashes at any step.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_iroh_blob_inv(state),
        ensures
            match res {
                Ok(next) => {
                    spec_iroh_blob_inv(next)
                        && !next.corrupt_blob_published
                        && next.published_valid_blobs >= state.published_valid_blobs
                },
                Err(_) => true,
            },
            match (op, state.stage) {
                (IrohBlobOp::AtomicRename, IrohBlobStage::TmpWritten) => {
                    res == Err(DaemonTraceError::RenameBeforeDigestVerify)
                },
                (IrohBlobOp::AtomicRename, IrohBlobStage::DigestVerified) => {
                    res == Err(DaemonTraceError::RenameBeforeFsync)
                },
                (IrohBlobOp::FsyncTmp, IrohBlobStage::TmpWritten) => {
                    res == Err(DaemonTraceError::FsyncBeforeDigestVerify)
                },
                _ => true,
            },
    )
)]
pub fn step_iroh_blob_trace(
    state: IrohBlobTraceState,
    op: IrohBlobOp,
) -> Result<IrohBlobTraceState, DaemonTraceError> {
    let IrohBlobTraceState {
        stage,
        tmp_digest_matches,
        published_valid_blobs,
        corrupt_blob_published,
    } = state;

    if corrupt_blob_published {
        return Err(DaemonTraceError::InvalidInitialState);
    }

    match op {
        IrohBlobOp::WriteBlobTmp { digest_matches } => match stage {
            IrohBlobStage::Idle | IrohBlobStage::Published => Ok(IrohBlobTraceState {
                stage: IrohBlobStage::TmpWritten,
                tmp_digest_matches: digest_matches,
                published_valid_blobs,
                corrupt_blob_published: false,
            }),
            IrohBlobStage::TmpWritten
            | IrohBlobStage::DigestVerified
            | IrohBlobStage::TmpFsynced
            | IrohBlobStage::Renamed => Err(DaemonTraceError::InvalidStepOrder),
        },
        IrohBlobOp::VerifyBlake3 => match stage {
            IrohBlobStage::TmpWritten => {
                if !tmp_digest_matches {
                    return Err(DaemonTraceError::DigestVerificationFailed);
                }
                Ok(IrohBlobTraceState {
                    stage: IrohBlobStage::DigestVerified,
                    tmp_digest_matches: true,
                    published_valid_blobs,
                    corrupt_blob_published: false,
                })
            }
            IrohBlobStage::Idle
            | IrohBlobStage::DigestVerified
            | IrohBlobStage::TmpFsynced
            | IrohBlobStage::Renamed
            | IrohBlobStage::Published => Err(DaemonTraceError::InvalidStepOrder),
        },
        IrohBlobOp::FsyncTmp => match stage {
            IrohBlobStage::DigestVerified => Ok(IrohBlobTraceState {
                stage: IrohBlobStage::TmpFsynced,
                tmp_digest_matches: true,
                published_valid_blobs,
                corrupt_blob_published: false,
            }),
            IrohBlobStage::TmpWritten => Err(DaemonTraceError::FsyncBeforeDigestVerify),
            IrohBlobStage::Idle
            | IrohBlobStage::TmpFsynced
            | IrohBlobStage::Renamed
            | IrohBlobStage::Published => Err(DaemonTraceError::InvalidStepOrder),
        },
        IrohBlobOp::AtomicRename => match stage {
            IrohBlobStage::TmpFsynced => {
                let next_pub = match published_valid_blobs.checked_add(1) {
                    Some(v) => v,
                    None => return Err(DaemonTraceError::CounterOverflow),
                };
                Ok(IrohBlobTraceState {
                    stage: IrohBlobStage::Renamed,
                    tmp_digest_matches: true,
                    published_valid_blobs: next_pub,
                    corrupt_blob_published: false,
                })
            }
            IrohBlobStage::TmpWritten => Err(DaemonTraceError::RenameBeforeDigestVerify),
            IrohBlobStage::DigestVerified => Err(DaemonTraceError::RenameBeforeFsync),
            IrohBlobStage::Idle | IrohBlobStage::Renamed | IrohBlobStage::Published => {
                Err(DaemonTraceError::InvalidStepOrder)
            }
        },
        IrohBlobOp::FsyncDir => match stage {
            IrohBlobStage::Renamed => Ok(IrohBlobTraceState {
                stage: IrohBlobStage::Published,
                tmp_digest_matches: false,
                published_valid_blobs,
                corrupt_blob_published: false,
            }),
            IrohBlobStage::Idle
            | IrohBlobStage::TmpWritten
            | IrohBlobStage::DigestVerified
            | IrohBlobStage::TmpFsynced
            | IrohBlobStage::Published => Err(DaemonTraceError::InvalidStepOrder),
        },
        IrohBlobOp::Crash => Ok(IrohBlobTraceState {
            stage: IrohBlobStage::Idle,
            tmp_digest_matches: false,
            published_valid_blobs,
            corrupt_blob_published: false,
        }),
    }
}

/// Single-step effect-trace transition for `noble-pack`.
/// Enforces deterministic `StageSections -> ComputeDigests -> SealHeader -> Sign`
/// atomic emission and proves zero unsealed/corrupt package emission across crashes.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            spec_pack_emit_inv(state),
        ensures
            match res {
                Ok(next) => {
                    spec_pack_emit_inv(next)
                        && !next.unsealed_or_corrupt_emit
                        && next.emitted_packages >= state.emitted_packages
                },
                Err(_) => true,
            },
            match (op, state.stage) {
                (PackEmitOp::SealHeader, PackEmitStage::Idle)
                | (PackEmitOp::SealHeader, PackEmitStage::SectionsStaged) => {
                    res == Err(DaemonTraceError::SealBeforeDigests)
                },
                (PackEmitOp::Sign, PackEmitStage::Idle)
                | (PackEmitOp::Sign, PackEmitStage::SectionsStaged)
                | (PackEmitOp::Sign, PackEmitStage::DigestsComputed) => {
                    res == Err(DaemonTraceError::SignBeforeSeal)
                },
                _ => true,
            },
    )
)]
pub fn step_pack_emit_trace(
    state: PackEmitTraceState,
    op: PackEmitOp,
) -> Result<PackEmitTraceState, DaemonTraceError> {
    let PackEmitTraceState {
        stage,
        emitted_packages,
        unsealed_or_corrupt_emit,
    } = state;

    if unsealed_or_corrupt_emit {
        return Err(DaemonTraceError::InvalidInitialState);
    }

    match op {
        PackEmitOp::StageSections => match stage {
            PackEmitStage::Idle | PackEmitStage::Emitted => Ok(PackEmitTraceState {
                stage: PackEmitStage::SectionsStaged,
                emitted_packages,
                unsealed_or_corrupt_emit: false,
            }),
            PackEmitStage::SectionsStaged
            | PackEmitStage::DigestsComputed
            | PackEmitStage::HeaderSealed => Err(DaemonTraceError::InvalidStepOrder),
        },
        PackEmitOp::ComputeDigests => match stage {
            PackEmitStage::SectionsStaged => Ok(PackEmitTraceState {
                stage: PackEmitStage::DigestsComputed,
                emitted_packages,
                unsealed_or_corrupt_emit: false,
            }),
            PackEmitStage::Idle
            | PackEmitStage::DigestsComputed
            | PackEmitStage::HeaderSealed
            | PackEmitStage::Emitted => Err(DaemonTraceError::InvalidStepOrder),
        },
        PackEmitOp::SealHeader => match stage {
            PackEmitStage::DigestsComputed => Ok(PackEmitTraceState {
                stage: PackEmitStage::HeaderSealed,
                emitted_packages,
                unsealed_or_corrupt_emit: false,
            }),
            PackEmitStage::Idle | PackEmitStage::SectionsStaged => {
                Err(DaemonTraceError::SealBeforeDigests)
            }
            PackEmitStage::HeaderSealed | PackEmitStage::Emitted => {
                Err(DaemonTraceError::InvalidStepOrder)
            }
        },
        PackEmitOp::Sign => match stage {
            PackEmitStage::HeaderSealed => {
                let next_emit = match emitted_packages.checked_add(1) {
                    Some(v) => v,
                    None => return Err(DaemonTraceError::CounterOverflow),
                };
                Ok(PackEmitTraceState {
                    stage: PackEmitStage::Emitted,
                    emitted_packages: next_emit,
                    unsealed_or_corrupt_emit: false,
                })
            }
            PackEmitStage::Idle
            | PackEmitStage::SectionsStaged
            | PackEmitStage::DigestsComputed => Err(DaemonTraceError::SignBeforeSeal),
            PackEmitStage::Emitted => Err(DaemonTraceError::InvalidStepOrder),
        },
        PackEmitOp::Crash => Ok(PackEmitTraceState {
            stage: PackEmitStage::Idle,
            emitted_packages,
            unsealed_or_corrupt_emit: false,
        }),
    }
}

// ============================================================================
// Whole-Trace Refinement Verifiers (Inductive Loop Proofs Across Slices)
// ============================================================================

/// Verifies an entire `noble-execd` effect trace slice from `initial_generation`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(final_st) => {
                    spec_execd_slot_inv(final_st)
                        && final_st.committed_generation >= initial_generation
                        && !final_st.exposed_corrupt
                        && !final_st.partial_visible
                },
                Err(_) => true,
            },
    )
)]
pub fn verify_execd_slot_trace(
    initial_generation: u64,
    ops: &[ExecdSlotOp],
) -> Result<ExecdSlotTraceState, DaemonTraceError> {
    let mut state = init_execd_slot_trace(initial_generation);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ops.len(),
            spec_execd_slot_inv(state),
            state.committed_generation >= initial_generation,
        decreases ops.len() - i,
    ))]
    while i < ops.len() {
        let op = ops[i];
        state = step_execd_slot_trace(state, op)?;
        i = i + 1;
    }
    Ok(state)
}

/// Verifies an entire `noble-agent-firewall` effect trace slice.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(final_st) => spec_firewall_inv(final_st) && !final_st.unauthenticated_forward,
                Err(_) => true,
            },
    )
)]
pub fn verify_firewall_trace(ops: &[FirewallOp]) -> Result<FirewallTraceState, DaemonTraceError> {
    let mut state = init_firewall_trace();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ops.len(),
            spec_firewall_inv(state),
        decreases ops.len() - i,
    ))]
    while i < ops.len() {
        let op = ops[i];
        state = step_firewall_trace(state, op)?;
        i = i + 1;
    }
    Ok(state)
}

/// Verifies an entire `noble-human-signer` effect trace slice, proving zero OTS leaf reuse.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(final_st) => spec_signer_inv(final_st) && !final_st.ots_leaf_reused,
                Err(_) => true,
            },
    )
)]
pub fn verify_signer_trace(
    max_leaves: u32,
    ops: &[SignerOp],
) -> Result<SignerTraceState, DaemonTraceError> {
    let mut state = init_signer_trace(max_leaves)?;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ops.len(),
            spec_signer_inv(state),
        decreases ops.len() - i,
    ))]
    while i < ops.len() {
        let op = ops[i];
        state = step_signer_trace(state, op)?;
        i = i + 1;
    }
    Ok(state)
}

/// Verifies an entire `noble-iroh-store` effect trace slice, proving zero corrupt blob publication.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(final_st) => spec_iroh_blob_inv(final_st) && !final_st.corrupt_blob_published,
                Err(_) => true,
            },
    )
)]
pub fn verify_iroh_blob_trace(ops: &[IrohBlobOp]) -> Result<IrohBlobTraceState, DaemonTraceError> {
    let mut state = init_iroh_blob_trace();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ops.len(),
            spec_iroh_blob_inv(state),
        decreases ops.len() - i,
    ))]
    while i < ops.len() {
        let op = ops[i];
        state = step_iroh_blob_trace(state, op)?;
        i = i + 1;
    }
    Ok(state)
}

/// Verifies an entire `noble-pack` effect trace slice, proving zero unsealed/corrupt emission.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(final_st) => spec_pack_emit_inv(final_st) && !final_st.unsealed_or_corrupt_emit,
                Err(_) => true,
            },
    )
)]
pub fn verify_pack_emit_trace(ops: &[PackEmitOp]) -> Result<PackEmitTraceState, DaemonTraceError> {
    let mut state = init_pack_emit_trace();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ops.len(),
            spec_pack_emit_inv(state),
        decreases ops.len() - i,
    ))]
    while i < ops.len() {
        let op = ops[i];
        state = step_pack_emit_trace(state, op)?;
        i = i + 1;
    }
    Ok(state)
}
