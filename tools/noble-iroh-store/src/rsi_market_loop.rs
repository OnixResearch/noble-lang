#![forbid(unsafe_code)]
//! Continuous Autonomous Superopt Market -> Live `SpecHandle` W^X Hot-Swap -> LMS Revocation
//! Rollback Controller (`rsi_market_loop`).
//!
//! Combines the reviewed [`SuperoptMarketStore`] (`ParetoResolver` + `HardwareLateBinder` +
//! `LmsRevocationFailover`) and [`FoundryDaemon`] (`FoundrySpecHandle` + `RevocableExecMemoryPort`)
//! into a closed-loop multi-round autonomous optimization controller for a frozen `FrozenSpecId`:
//! - Round 1: Admits baseline verified code-bound `.npkg` v3 candidate -> installs at generation `1`.
//! - Round 2: Admits strictly-better Pareto code-bound `.npkg` v3 candidate -> hot-swaps live to
//!   generation `2` with zero downtime and `active_rx_region_count == 1`.
//! - Round 3: Rejects adversarial, forged, dev-key, stack-widening, or worse-Pareto candidates
//!   fail-closed while holding active generation steady.
//! - Round 4: Authenticates an SP 800-208 LMS-signed revocation for the active winner, resolves
//!   the non-revoked Pareto fallback through `HardwareLateBinder` + `LmsRevocationFailover`, and
//!   atomically rolls back to monotonic generation `3` (`1 -> 2 -> 3`) with zero RX leaks.
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards,
//!   ZERO `Deserialize` on verified receipts, ZERO new Gate 17 call sites (always delegates
//!   strictly through [`FoundryDaemon`] and [`SuperoptMarketStore`]).

use std::fmt;

use noble_ca_fabric::late_binder::HardwareProfile;
use noble_ca_fabric::revocation::SignedPolicyRevocation;
use noble_store_core::spec_market::FrozenSpecId;
use noble_verify_core::pqc_lms::{encode_hex, LmsPublicKey};
use noble_verify_core::{BaseEnvCheckpoint, KernelCheckLimits};
use serde::Serialize;

use crate::foundry_daemon::{
    FoundryCandidatePacket, FoundryDaemon, FoundryDaemonError, FoundryEvalResult,
    FoundrySpecHandle, FrozenFoundrySpec, RevocableExecMemoryPort,
};
use crate::superopt_market::{
    ResolvedMarketCandidate, SuperoptMarketError, SuperoptMarketStore,
};

/// Canonical schema version for RSI autonomous market hot-swap loop reports.
pub const RSI_MARKET_CONTROLLER_SCHEMA: &str = "noble-rsi-market-hotswap-report/v1";

/// Domain separator for canonical BLAKE3-256 digests over [`RsiMarketLoopReport`].
pub const DOMAIN_RSI_MARKET_RECEIPT: &str = "noble-rsi-market-hotswap-receipt/v1";

/// Hard upper bound on recorded step receipts per controller instance (zero unbounded growth).
pub const MAX_RSI_MARKET_EVENTS: usize = 256;

/// Fail-closed error codes emitted by [`RsiMarketHotswapController`].
pub const E_RSI_MARKET_NOT_ACTIVE: &str = "E_RSI_MARKET_NOT_ACTIVE";
pub const E_RSI_MARKET_TARGET_NOT_REVOKED: &str = "E_RSI_MARKET_TARGET_NOT_REVOKED";
pub const E_RSI_MARKET_FALLBACK_MISMATCH: &str = "E_RSI_MARKET_FALLBACK_MISMATCH";
pub const E_RSI_MARKET_HISTORY_FULL: &str = "E_RSI_MARKET_HISTORY_FULL";
pub const E_RSI_MARKET_RX_LEAK: &str = "E_RSI_MARKET_RX_LEAK";

/// Closed error enum preserving exact underlying error codes from [`FoundryDaemon`] and
/// [`SuperoptMarketStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RsiMarketControllerError {
    Foundry(FoundryDaemonError),
    Market(SuperoptMarketError),
    Controller {
        code: &'static str,
        message: String,
    },
}

impl RsiMarketControllerError {
    pub fn controller(code: &'static str, message: impl Into<String>) -> Self {
        Self::Controller {
            code,
            message: message.into(),
        }
    }

    pub const fn code(&self) -> &'static str {
        match self {
            Self::Foundry(e) => e.code,
            Self::Market(e) => e.code,
            Self::Controller { code, message: _ } => code,
        }
    }
}

impl fmt::Display for RsiMarketControllerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Foundry(e) => write!(f, "{e}"),
            Self::Market(e) => write!(f, "{e}"),
            Self::Controller { code, message } => write!(f, "{code}: {message}"),
        }
    }
}

impl std::error::Error for RsiMarketControllerError {}

impl From<FoundryDaemonError> for RsiMarketControllerError {
    fn from(err: FoundryDaemonError) -> Self {
        Self::Foundry(err)
    }
}

impl From<SuperoptMarketError> for RsiMarketControllerError {
    fn from(err: SuperoptMarketError) -> Self {
        Self::Market(err)
    }
}

/// Closed outcome classification for each autonomous market round step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RsiMarketStepOutcome {
    InstalledBaseline,
    HotswappedParetoWinner,
    RejectedCandidate,
    RevokedAndRolledBack,
}

impl RsiMarketStepOutcome {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InstalledBaseline => "installed_baseline",
            Self::HotswappedParetoWinner => "hotswapped_pareto_winner",
            Self::RejectedCandidate => "rejected_candidate",
            Self::RevokedAndRolledBack => "revoked_and_rolled_back",
        }
    }
}

/// Auditable per-step receipt recorded by [`RsiMarketHotswapController`].
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RsiMarketStepReceipt {
    pub round: u32,
    pub label: String,
    pub outcome: RsiMarketStepOutcome,
    pub logical_generation: u64,
    pub active_artifact_blake3_hex: Option<String>,
    pub active_rx_region_count: usize,
    pub revoked_rx_region_count: usize,
    pub error_code: Option<String>,
    pub packets_processed: usize,
    pub replay_latency_us: u64,
    pub revocation_id: Option<String>,
    pub failed_over: bool,
    pub revoked_candidates_skipped: usize,
}

/// Auditable receipt emitted after an authenticated SP 800-208 LMS revocation triggers an
/// atomic rollback to a verified Pareto fallback candidate.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RsiRevocationRollbackReceipt {
    pub revocation_id: String,
    pub revoked_artifact_blake3_hex: String,
    pub fallback_artifact_blake3_hex: String,
    pub previous_generation: u64,
    pub new_generation: u64,
    pub active_rx_region_count: usize,
    pub revoked_rx_region_count: usize,
    pub hardware_profile: String,
    pub revoked_candidates_skipped: usize,
    pub failed_over: bool,
}

/// Complete BLAKE3-sealed summary report over a multi-round autonomous RSI market hot-swap run.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RsiMarketLoopReport {
    pub schema: String,
    pub spec_id_hex: String,
    pub standard_id: String,
    pub hardware_profile: String,
    pub active_generation: u64,
    pub active_artifact_blake3_hex: Option<String>,
    pub active_rx_region_count: usize,
    pub revoked_rx_region_count: usize,
    pub installed_or_swapped_count: u64,
    pub rejected_count: u64,
    pub rollbacks_count: u64,
    pub audit_log_head_blake3_hex: String,
    pub steps: Vec<RsiMarketStepReceipt>,
    pub report_blake3: String,
}

impl RsiMarketLoopReport {
    /// Recompute canonical domain-separated BLAKE3-256 over EVERY non-hash field
    /// (exhaustive destructuring, ZERO `..` wildcards).
    pub fn compute_canonical_blake3(&self) -> String {
        let Self {
            schema,
            spec_id_hex,
            standard_id,
            hardware_profile,
            active_generation,
            active_artifact_blake3_hex,
            active_rx_region_count,
            revoked_rx_region_count,
            installed_or_swapped_count,
            rejected_count,
            rollbacks_count,
            audit_log_head_blake3_hex,
            steps,
            report_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(DOMAIN_RSI_MARKET_RECEIPT.as_bytes());
        h.update(&[0u8]);
        h.update(schema.as_bytes());
        h.update(&[0u8]);
        h.update(spec_id_hex.as_bytes());
        h.update(&[0u8]);
        h.update(standard_id.as_bytes());
        h.update(&[0u8]);
        h.update(hardware_profile.as_bytes());
        h.update(&[0u8]);
        h.update(&active_generation.to_le_bytes());
        if let Some(art) = active_artifact_blake3_hex {
            h.update(&[1u8]);
            h.update(art.as_bytes());
        } else {
            h.update(&[0u8]);
        }
        h.update(&[0u8]);
        h.update(&(*active_rx_region_count as u64).to_le_bytes());
        h.update(&(*revoked_rx_region_count as u64).to_le_bytes());
        h.update(&installed_or_swapped_count.to_le_bytes());
        h.update(&rejected_count.to_le_bytes());
        h.update(&rollbacks_count.to_le_bytes());
        h.update(audit_log_head_blake3_hex.as_bytes());
        h.update(&[0u8]);
        h.update(&(steps.len() as u64).to_le_bytes());
        for step in steps {
            let RsiMarketStepReceipt {
                round,
                label,
                outcome,
                logical_generation,
                active_artifact_blake3_hex,
                active_rx_region_count,
                revoked_rx_region_count,
                error_code,
                packets_processed,
                replay_latency_us,
                revocation_id,
                failed_over,
                revoked_candidates_skipped,
            } = step;
            h.update(&round.to_le_bytes());
            h.update(label.as_bytes());
            h.update(&[0u8]);
            h.update(outcome.as_str().as_bytes());
            h.update(&[0u8]);
            h.update(&logical_generation.to_le_bytes());
            if let Some(art) = active_artifact_blake3_hex {
                h.update(&[1u8]);
                h.update(art.as_bytes());
            } else {
                h.update(&[0u8]);
            }
            h.update(&[0u8]);
            h.update(&(*active_rx_region_count as u64).to_le_bytes());
            h.update(&(*revoked_rx_region_count as u64).to_le_bytes());
            if let Some(code) = error_code {
                h.update(&[1u8]);
                h.update(code.as_bytes());
            } else {
                h.update(&[0u8]);
            }
            h.update(&[0u8]);
            h.update(&(*packets_processed as u64).to_le_bytes());
            h.update(&replay_latency_us.to_le_bytes());
            if let Some(rev) = revocation_id {
                h.update(&[1u8]);
                h.update(rev.as_bytes());
            } else {
                h.update(&[0u8]);
            }
            h.update(&[0u8, u8::from(*failed_over)]);
            h.update(&(*revoked_candidates_skipped as u64).to_le_bytes());
        }
        h.finalize().to_hex().to_string()
    }
}

/// Autonomous Continuous Superopt Market -> Live `SpecHandle` W^X Hot-Swap Controller.
pub struct RsiMarketHotswapController<M: RevocableExecMemoryPort> {
    daemon: FoundryDaemon<M>,
    hardware_profile: HardwareProfile,
    steps: Vec<RsiMarketStepReceipt>,
    installed_or_swapped_count: u64,
    rejected_count: u64,
    rollbacks_count: u64,
}

impl<M: RevocableExecMemoryPort> RsiMarketHotswapController<M> {
    pub fn new(
        spec: FrozenFoundrySpec,
        mem: M,
        hardware_profile: HardwareProfile,
        git_commit: impl Into<String>,
    ) -> Self {
        Self {
            daemon: FoundryDaemon::new(spec, mem, git_commit),
            hardware_profile,
            steps: Vec::new(),
            installed_or_swapped_count: 0,
            rejected_count: 0,
            rollbacks_count: 0,
        }
    }

    pub fn with_revocation_authority(mut self, authority_pk: LmsPublicKey) -> Self {
        self.daemon.set_revocation_authority(authority_pk);
        self
    }

    pub fn set_revocation_authority(&mut self, authority_pk: LmsPublicKey) {
        self.daemon.set_revocation_authority(authority_pk);
    }

    pub fn spec_id(&self) -> FrozenSpecId {
        self.daemon.spec().spec_id()
    }

    pub const fn hardware_profile(&self) -> HardwareProfile {
        self.hardware_profile
    }

    pub fn daemon(&self) -> &FoundryDaemon<M> {
        &self.daemon
    }

    pub fn store(&self) -> &SuperoptMarketStore {
        self.daemon.store()
    }

    pub fn handle(&self) -> Option<&FoundrySpecHandle> {
        self.daemon.handle()
    }

    pub fn active_generation(&self) -> u64 {
        self.daemon
            .handle()
            .map_or(0, FoundrySpecHandle::logical_generation)
    }

    pub fn active_artifact_blake3(&self) -> Option<[u8; 32]> {
        self.daemon
            .handle()
            .map(|h| *h.active_artifact_blake3())
    }

    pub fn active_rx_region_count(&self) -> usize {
        self.daemon.mem().active_rx_region_count()
    }

    pub fn revoked_rx_region_count(&self) -> usize {
        self.daemon.mem().revoked_rx_region_count()
    }

    pub fn steps(&self) -> &[RsiMarketStepReceipt] {
        &self.steps
    }

    fn push_step(&mut self, step: RsiMarketStepReceipt) -> Result<(), RsiMarketControllerError> {
        if self.steps.len() >= MAX_RSI_MARKET_EVENTS {
            return Err(RsiMarketControllerError::controller(
                E_RSI_MARKET_HISTORY_FULL,
                format!("controller step history reached hard cap {MAX_RSI_MARKET_EVENTS}"),
            ));
        }
        self.steps.push(step);
        Ok(())
    }

    /// Submit one untrusted optimization-round candidate `.npkg` v3 Bao stream through
    /// [`FoundryDaemon::evaluate_candidate`], automatically binding Round 1 baseline, live
    /// W^X hot-swapping strictly-better Pareto winners, or rejecting adversarial/worse-Pareto
    /// candidates fail-closed while preserving `active_rx_region_count <= 1`.
    pub fn submit_round_candidate(
        &mut self,
        checkpoint: &BaseEnvCheckpoint,
        limits: &KernelCheckLimits,
        packet: FoundryCandidatePacket<'_>,
    ) -> Result<RsiMarketStepReceipt, RsiMarketControllerError> {
        let round = packet.round;
        let label = packet.candidate_label.clone();
        let eval_res = self.daemon.evaluate_candidate(checkpoint, limits, packet)?;

        let active_rx = self.daemon.mem().active_rx_region_count();
        let revoked_rx = self.daemon.mem().revoked_rx_region_count();
        let active_art_hex = self.active_artifact_blake3().map(|b| encode_hex(&b));

        let receipt = match eval_res {
            FoundryEvalResult::InstalledInitial {
                receipt,
                logical_generation,
                active_rx_region_count,
            } => {
                if active_rx_region_count != 1 {
                    return Err(RsiMarketControllerError::controller(
                        E_RSI_MARKET_RX_LEAK,
                        format!(
                            "expected active_rx_region_count == 1 after initial install, got {active_rx_region_count}"
                        ),
                    ));
                }
                self.installed_or_swapped_count =
                    self.installed_or_swapped_count.saturating_add(1);
                RsiMarketStepReceipt {
                    round,
                    label,
                    outcome: RsiMarketStepOutcome::InstalledBaseline,
                    logical_generation,
                    active_artifact_blake3_hex: active_art_hex,
                    active_rx_region_count,
                    revoked_rx_region_count: revoked_rx,
                    error_code: None,
                    packets_processed: 0,
                    replay_latency_us: receipt.replay_latency_us,
                    revocation_id: None,
                    failed_over: false,
                    revoked_candidates_skipped: 0,
                }
            }
            FoundryEvalResult::PromotedAndSwapped {
                receipt,
                logical_generation,
                active_rx_region_count,
                revoked_rx_region_count,
            } => {
                if active_rx_region_count != 1 {
                    return Err(RsiMarketControllerError::controller(
                        E_RSI_MARKET_RX_LEAK,
                        format!(
                            "expected active_rx_region_count == 1 after W^X hot-swap, got {active_rx_region_count}"
                        ),
                    ));
                }
                self.installed_or_swapped_count =
                    self.installed_or_swapped_count.saturating_add(1);
                RsiMarketStepReceipt {
                    round,
                    label,
                    outcome: RsiMarketStepOutcome::HotswappedParetoWinner,
                    logical_generation,
                    active_artifact_blake3_hex: active_art_hex,
                    active_rx_region_count,
                    revoked_rx_region_count,
                    error_code: None,
                    packets_processed: 0,
                    replay_latency_us: receipt.replay_latency_us,
                    revocation_id: None,
                    failed_over: false,
                    revoked_candidates_skipped: 0,
                }
            }
            FoundryEvalResult::Rejected {
                code,
                reason: _,
                packets_processed,
            } => {
                self.rejected_count = self.rejected_count.saturating_add(1);
                RsiMarketStepReceipt {
                    round,
                    label,
                    outcome: RsiMarketStepOutcome::RejectedCandidate,
                    logical_generation: self.active_generation(),
                    active_artifact_blake3_hex: active_art_hex,
                    active_rx_region_count: active_rx,
                    revoked_rx_region_count: revoked_rx,
                    error_code: Some(code),
                    packets_processed,
                    replay_latency_us: 0,
                    revocation_id: None,
                    failed_over: false,
                    revoked_candidates_skipped: 0,
                }
            }
        };

        self.push_step(receipt.clone())?;
        Ok(receipt)
    }

    /// Resolve the current Pareto-optimal non-revoked candidate for `self.hardware_profile`
    /// (or an alternate hardware profile) via `SuperoptMarketStore`'s `HardwareLateBinder` +
    /// `ParetoResolver` + `LmsRevocationFailover`.
    pub fn resolve_pareto_for_profile(
        &self,
        profile: HardwareProfile,
    ) -> Result<ResolvedMarketCandidate, RsiMarketControllerError> {
        Ok(self.daemon.resolve_pareto_for_hardware_profile(profile)?)
    }

    /// Resolve the current Pareto-optimal non-revoked candidate for this controller's configured
    /// [`HardwareProfile`].
    pub fn resolve_current_pareto(
        &self,
    ) -> Result<ResolvedMarketCandidate, RsiMarketControllerError> {
        self.resolve_pareto_for_profile(self.hardware_profile)
    }

    /// Authenticate and apply an SP 800-208 LMS-signed revocation. If the currently active
    /// `FoundrySpecHandle` winner is revoked, immediately resolve the non-revoked Pareto fallback
    /// through [`FoundryDaemon::resolve_pareto_for_hardware_profile`] and atomically roll back
    /// both [`SuperoptMarketStore`] and [`FoundrySpecHandle`] to monotonic generation `g + 1`
    /// with `active_rx_region_count == 1` and zero RX leaks.
    ///
    /// Fails closed on forged/tampered revocation signatures (`E_REVOCATION_SIG_INVALID`), when
    /// no active handle is bound (`E_RSI_MARKET_NOT_ACTIVE`), or when zero non-revoked fallback
    /// candidates remain (`E_NO_ADMITTED_IMPL`).
    pub fn apply_revocation_and_rollback(
        &mut self,
        round: u32,
        signed: &SignedPolicyRevocation,
    ) -> Result<RsiRevocationRollbackReceipt, RsiMarketControllerError> {
        let (prev_gen, prev_artifact) = match self.daemon.handle() {
            Some(h) => (h.logical_generation(), *h.active_artifact_blake3()),
            None => {
                return Err(RsiMarketControllerError::controller(
                    E_RSI_MARKET_NOT_ACTIVE,
                    "cannot process revocation rollback before an initial candidate is bound",
                ));
            }
        };

        // 1. Authenticate & apply SP 800-208 LMS-signed revocation (fail closed on bad signature).
        let applied = self.daemon.apply_signed_revocation(signed)?;

        // 2. Resolve non-revoked Pareto fallback through HardwareLateBinder + LmsRevocationFailover.
        let resolved = self
            .daemon
            .resolve_pareto_for_hardware_profile(self.hardware_profile)?;

        if resolved.cert.artifact_blake3() == &prev_artifact || !resolved.failed_over {
            return Err(RsiMarketControllerError::controller(
                E_RSI_MARKET_TARGET_NOT_REVOKED,
                format!(
                    "revocation `{}` did not disqualify active artifact `{}`",
                    applied.revocation_id,
                    encode_hex(&prev_artifact)
                ),
            ));
        }

        // 3. Atomically roll back BOTH SuperoptMarketStore and FoundrySpecHandle (monotonic gen!).
        let new_gen = self.daemon.rollback_active_slot(round)?;
        let active_rx = self.daemon.mem().active_rx_region_count();
        let revoked_rx = self.daemon.mem().revoked_rx_region_count();
        if active_rx != 1 {
            return Err(RsiMarketControllerError::controller(
                E_RSI_MARKET_RX_LEAK,
                format!(
                    "expected active_rx_region_count == 1 after revocation rollback, got {active_rx}"
                ),
            ));
        }

        let new_artifact = self.active_artifact_blake3().ok_or_else(|| {
            RsiMarketControllerError::controller(
                E_RSI_MARKET_NOT_ACTIVE,
                "handle missing after rollback",
            )
        })?;
        if &new_artifact != resolved.cert.artifact_blake3() {
            return Err(RsiMarketControllerError::controller(
                E_RSI_MARKET_FALLBACK_MISMATCH,
                format!(
                    "rolled-back handle artifact `{}` != resolved Pareto fallback `{}`",
                    encode_hex(&new_artifact),
                    encode_hex(resolved.cert.artifact_blake3())
                ),
            ));
        }

        self.rollbacks_count = self.rollbacks_count.saturating_add(1);
        let rollback_receipt = RsiRevocationRollbackReceipt {
            revocation_id: applied.revocation_id.clone(),
            revoked_artifact_blake3_hex: encode_hex(&prev_artifact),
            fallback_artifact_blake3_hex: encode_hex(&new_artifact),
            previous_generation: prev_gen,
            new_generation: new_gen,
            active_rx_region_count: active_rx,
            revoked_rx_region_count: revoked_rx,
            hardware_profile: self.hardware_profile.as_str().to_string(),
            revoked_candidates_skipped: resolved.revoked_candidates_skipped,
            failed_over: resolved.failed_over,
        };

        self.push_step(RsiMarketStepReceipt {
            round,
            label: format!("lms_revocation_rollback:{}", applied.revocation_id),
            outcome: RsiMarketStepOutcome::RevokedAndRolledBack,
            logical_generation: new_gen,
            active_artifact_blake3_hex: Some(rollback_receipt.fallback_artifact_blake3_hex.clone()),
            active_rx_region_count: active_rx,
            revoked_rx_region_count: revoked_rx,
            error_code: None,
            packets_processed: 0,
            replay_latency_us: 0,
            revocation_id: Some(applied.revocation_id),
            failed_over: resolved.failed_over,
            revoked_candidates_skipped: resolved.revoked_candidates_skipped,
        })?;

        Ok(rollback_receipt)
    }

    /// Verify the underlying [`FoundryDaemon`] BLAKE3 audit hash-chain and emit a sealed
    /// [`RsiMarketLoopReport`].
    pub fn build_report(&self) -> Result<RsiMarketLoopReport, RsiMarketControllerError> {
        let audit_log = self.daemon.build_audit_log();
        audit_log.verify_hash_chain()?;

        let mut report = RsiMarketLoopReport {
            schema: RSI_MARKET_CONTROLLER_SCHEMA.to_string(),
            spec_id_hex: self.spec_id().to_hex(),
            standard_id: self.daemon.spec().standard_id().to_string(),
            hardware_profile: self.hardware_profile.as_str().to_string(),
            active_generation: self.active_generation(),
            active_artifact_blake3_hex: self.active_artifact_blake3().map(|b| encode_hex(&b)),
            active_rx_region_count: self.active_rx_region_count(),
            revoked_rx_region_count: self.revoked_rx_region_count(),
            installed_or_swapped_count: self.installed_or_swapped_count,
            rejected_count: self.rejected_count,
            rollbacks_count: self.rollbacks_count,
            audit_log_head_blake3_hex: audit_log.head_blake3_hex,
            steps: self.steps.clone(),
            report_blake3: String::new(),
        };
        report.report_blake3 = report.compute_canonical_blake3();
        Ok(report)
    }
}
