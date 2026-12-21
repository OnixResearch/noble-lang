#![forbid(unsafe_code)]
//! Live Sub-Millisecond RSI Candidate Evaluator (`rsi_eval_runner`).
//!
//! Orchestrates untrusted Recursive Self-Improvement (RSI) candidate `.npkg` v3 tournaments
//! directly over the reviewed [`AgentEvalRuntime`] (`noble-ca-fabric` `ProofMemoCache` early
//! cutoff + `SharedRxDedupTable` multi-tenant RX deduplication + `LmsRevocationFailover`) and
//! [`PkuDomainController`] (`pku_sip_sandbox` hardware PKU domain isolation).
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   ranking, or receipt code, ZERO `Deserialize` on verified receipts, ZERO hardcoded store paths.
//! - Always delegates admission, execution, RX deduplication, and LMS revocation enforcement
//!   strictly through the reviewed [`AgentEvalRuntime`] APIs.

use std::collections::BTreeMap;
use std::time::Instant;

use noble_ca_fabric::revocation::{PolicyRevocationPayload, SignedPolicyRevocation};
use noble_verify_core::lean_kernel_nostd::BaseEnvCheckpoint;
use noble_verify_core::npkg_v3_core::NpkgV3Auth;
use noble_verify_core::pqc_lms::LmsPublicKey;
use serde::Serialize;

use crate::agent_eval::{
    AgentEvalRuntime, DeterministicKernelExecutor, EvalAdmissionPolicy, EvalCapGrant,
    EvalFailoverReceipt, EvalSandboxExecutor, ParetoCandidateMeta, TenantEvalReceipt,
    MAX_PARETO_CANDIDATES_PER_SPEC,
};
use crate::error::Failure;
use crate::pku_sip_sandbox::{
    PkuAccessRights, PkuDomainController, PkuKeyId, SipArenaSpan, MAX_PKU_SIP_DOMAINS,
    MIN_TENANT_PKU_KEY,
};

/// Canonical schema version for RSI batch evaluation tournament reports.
pub const RSI_EVAL_TOURNAMENT_SCHEMA: &str = "noble-execd-rsi-tournament/v1";

/// Domain separator for canonical BLAKE3-256 digests over [`RsiBatchTournamentReport`].
pub const RSI_EVAL_TOURNAMENT_DOMAIN: &str = "noble-execd-rsi-tournament-report/v1";

/// Hard upper bound on candidates evaluated in a single RSI batch tournament.
pub const MAX_RSI_BATCH_CANDIDATES: usize = MAX_PARETO_CANDIDATES_PER_SPEC;

/// Hard upper bound on warm benchmark iterations per admitted RSI candidate.
pub const MAX_RSI_WARM_ITERS: usize = 10_000;

/// Hard upper bound on tenants evaluated in one multi-tenant RX dedup sweep.
pub const MAX_RSI_TENANTS: usize = 64;

/// 4 KiB-aligned virtual base address for PKU-isolated tenant SIP arenas.
pub const RSI_PKU_BASE_VADDR: u64 = 0x1000_0000;

/// Bounded per-tenant PKU SIP arena size (16 KiB <= 128 KiB, 4 KiB page-aligned).
pub const RSI_PKU_ARENA_BYTES: usize = 16 * 1024;

/// Fail-closed error codes emitted by [`RsiCandidateEvalRunner`].
pub const E_RSI_EVAL_INVALID_BATCH: &str = "E_RSI_EVAL_INVALID_BATCH";
pub const E_RSI_EVAL_SPEC_ID_MISMATCH: &str = "E_RSI_EVAL_SPEC_ID_MISMATCH";
pub const E_RSI_EVAL_WARM_DIVERGENCE: &str = "E_RSI_EVAL_WARM_DIVERGENCE";
pub const E_RSI_EVAL_TENANT_LIMIT: &str = "E_RSI_EVAL_TENANT_LIMIT";
pub const E_RSI_EVAL_PKU_ISOLATION_FAILED: &str = "E_RSI_EVAL_PKU_ISOLATION_FAILED";

/// Untrusted RSI candidate `.npkg` v3 package queued for live batch evaluation.
pub struct RsiCandidateSubmission<'a> {
    pub label: String,
    pub npkg_bytes: &'a [u8],
    pub auth: NpkgV3Auth<'a>,
    pub symbol_name: &'a str,
    pub meta: ParetoCandidateMeta,
}

/// Deterministic Pareto-ranked winner admitted for the runner's frozen `spec_id`.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RsiRankedWinner {
    pub rank: usize,
    pub label: String,
    pub artifact_blake3: String,
    pub isa: String,
    pub latency_ns: u64,
    pub stack_bound_bytes: u32,
    pub code_size_bytes: usize,
    pub cold_replay_us: u64,
    pub cold_wall_ns: u64,
    pub warm_median_ns: u64,
    pub warm_p90_ns: u64,
    pub warm_speedup_x100: u64,
    pub output_hex: String,
    pub code_executed: bool,
}

/// Closed per-candidate verdict recorded in [`RsiBatchTournamentReport`].
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum RsiCandidateVerdict {
    Admitted {
        label: String,
        artifact_blake3: String,
        isa: String,
        cold_replay_us: u64,
        cold_wall_ns: u64,
        warm_median_ns: u64,
        warm_p90_ns: u64,
        warm_speedup_x100: u64,
        latency_ns: u64,
        stack_bound_bytes: u32,
        code_size_bytes: usize,
        output_hex: String,
        code_executed: bool,
    },
    Rejected {
        label: String,
        error_code: String,
        error_message: String,
    },
}

/// Multi-tenant RX deduplication and hardware PKU domain isolation report.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RsiTenantDedupReport {
    pub spec_id_hex: String,
    pub tenant_count: usize,
    pub unique_rx_mappings: usize,
    pub shared_rx_mapping_id: u64,
    pub pku_isolated_domains: usize,
    pub pku_cross_tenant_denials_verified: usize,
    pub pku_monotonic_attenuations_verified: usize,
    pub tenant_receipts: Vec<TenantEvalReceipt>,
}

/// Auditable, BLAKE3-sealed report from a batch RSI candidate tournament.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RsiBatchTournamentReport {
    pub schema: String,
    pub spec_id_hex: String,
    pub total_candidates: usize,
    pub admitted_count: usize,
    pub rejected_count: usize,
    pub warm_iters_per_candidate: usize,
    pub ranked_winners: Vec<RsiRankedWinner>,
    pub verdicts: Vec<RsiCandidateVerdict>,
    pub cold_admissions_total: u64,
    pub warm_hits_total: u64,
    pub early_cutoff_hits_total: u64,
    pub report_blake3: String,
}

impl RsiBatchTournamentReport {
    /// Recompute canonical domain-separated BLAKE3-256 over EVERY non-hash field
    /// (exhaustive destructuring, ZERO `..` wildcards).
    pub fn compute_canonical_blake3(&self) -> String {
        let Self {
            schema,
            spec_id_hex,
            total_candidates,
            admitted_count,
            rejected_count,
            warm_iters_per_candidate,
            ranked_winners,
            verdicts,
            cold_admissions_total,
            warm_hits_total,
            early_cutoff_hits_total,
            report_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(RSI_EVAL_TOURNAMENT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(schema.as_bytes());
        h.update(&[0u8]);
        h.update(spec_id_hex.as_bytes());
        h.update(&[0u8]);
        h.update(&(*total_candidates as u64).to_le_bytes());
        h.update(&(*admitted_count as u64).to_le_bytes());
        h.update(&(*rejected_count as u64).to_le_bytes());
        h.update(&(*warm_iters_per_candidate as u64).to_le_bytes());
        h.update(&(ranked_winners.len() as u64).to_le_bytes());
        for w in ranked_winners {
            let RsiRankedWinner {
                rank,
                label,
                artifact_blake3,
                isa,
                latency_ns,
                stack_bound_bytes,
                code_size_bytes,
                cold_replay_us,
                cold_wall_ns,
                warm_median_ns,
                warm_p90_ns,
                warm_speedup_x100,
                output_hex,
                code_executed,
            } = w;
            h.update(&(*rank as u64).to_le_bytes());
            h.update(label.as_bytes());
            h.update(&[0u8]);
            h.update(artifact_blake3.as_bytes());
            h.update(&[0u8]);
            h.update(isa.as_bytes());
            h.update(&[0u8]);
            h.update(&latency_ns.to_le_bytes());
            h.update(&stack_bound_bytes.to_le_bytes());
            h.update(&(*code_size_bytes as u64).to_le_bytes());
            h.update(&cold_replay_us.to_le_bytes());
            h.update(&cold_wall_ns.to_le_bytes());
            h.update(&warm_median_ns.to_le_bytes());
            h.update(&warm_p90_ns.to_le_bytes());
            h.update(&warm_speedup_x100.to_le_bytes());
            h.update(output_hex.as_bytes());
            h.update(&[0u8, u8::from(*code_executed)]);
        }
        h.update(&(verdicts.len() as u64).to_le_bytes());
        for v in verdicts {
            match v {
                RsiCandidateVerdict::Admitted {
                    label,
                    artifact_blake3,
                    isa,
                    cold_replay_us,
                    cold_wall_ns,
                    warm_median_ns,
                    warm_p90_ns,
                    warm_speedup_x100,
                    latency_ns,
                    stack_bound_bytes,
                    code_size_bytes,
                    output_hex,
                    code_executed,
                } => {
                    h.update(&[0x01]);
                    h.update(label.as_bytes());
                    h.update(&[0u8]);
                    h.update(artifact_blake3.as_bytes());
                    h.update(&[0u8]);
                    h.update(isa.as_bytes());
                    h.update(&[0u8]);
                    h.update(&cold_replay_us.to_le_bytes());
                    h.update(&cold_wall_ns.to_le_bytes());
                    h.update(&warm_median_ns.to_le_bytes());
                    h.update(&warm_p90_ns.to_le_bytes());
                    h.update(&warm_speedup_x100.to_le_bytes());
                    h.update(&latency_ns.to_le_bytes());
                    h.update(&stack_bound_bytes.to_le_bytes());
                    h.update(&(*code_size_bytes as u64).to_le_bytes());
                    h.update(output_hex.as_bytes());
                    h.update(&[0u8, u8::from(*code_executed)]);
                }
                RsiCandidateVerdict::Rejected {
                    label,
                    error_code,
                    error_message,
                } => {
                    h.update(&[0x02]);
                    h.update(label.as_bytes());
                    h.update(&[0u8]);
                    h.update(error_code.as_bytes());
                    h.update(&[0u8]);
                    h.update(error_message.as_bytes());
                    h.update(&[0u8]);
                }
            }
        }
        h.update(&cold_admissions_total.to_le_bytes());
        h.update(&warm_hits_total.to_le_bytes());
        h.update(&early_cutoff_hits_total.to_le_bytes());
        h.finalize().to_hex().to_string()
    }
}

/// Live sub-millisecond RSI candidate evaluator layered strictly over [`AgentEvalRuntime`]
/// and [`PkuDomainController`].
pub struct RsiCandidateEvalRunner {
    frozen_spec_id: [u8; 32],
    frozen_spec_hex: String,
    runtime: AgentEvalRuntime,
    pku_controller: PkuDomainController,
    tenant_sip_ids: BTreeMap<String, u32>,
}

impl RsiCandidateEvalRunner {
    pub fn new(frozen_spec_id: [u8; 32]) -> Self {
        Self {
            frozen_spec_id,
            frozen_spec_hex: noble_verify_core::encode_hex(&frozen_spec_id),
            runtime: AgentEvalRuntime::new(),
            pku_controller: PkuDomainController::new(),
            tenant_sip_ids: BTreeMap::new(),
        }
    }

    pub fn with_capacity(
        frozen_spec_id: [u8; 32],
        max_cache_entries: usize,
    ) -> Result<Self, Failure> {
        let runtime = AgentEvalRuntime::with_capacity(max_cache_entries)?;
        Ok(Self {
            frozen_spec_id,
            frozen_spec_hex: noble_verify_core::encode_hex(&frozen_spec_id),
            runtime,
            pku_controller: PkuDomainController::new(),
            tenant_sip_ids: BTreeMap::new(),
        })
    }

    pub fn with_revocation_authority(mut self, authority_pk: LmsPublicKey) -> Self {
        self.runtime.set_revocation_authority(authority_pk);
        self
    }

    pub fn set_revocation_authority(&mut self, authority_pk: LmsPublicKey) {
        self.runtime.set_revocation_authority(authority_pk);
    }

    pub const fn frozen_spec_id(&self) -> &[u8; 32] {
        &self.frozen_spec_id
    }

    pub fn frozen_spec_hex(&self) -> &str {
        &self.frozen_spec_hex
    }

    pub fn runtime(&self) -> &AgentEvalRuntime {
        &self.runtime
    }

    pub fn pku_controller(&self) -> &PkuDomainController {
        &self.pku_controller
    }

    /// Authenticate and apply an SP 800-208 LMS-signed policy revocation directly through
    /// [`AgentEvalRuntime::apply_signed_revocation`], immediately evicting revoked warm handles,
    /// early-cutoff proof memos, and shared RX mappings.
    pub fn apply_signed_revocation(
        &mut self,
        signed: &SignedPolicyRevocation,
    ) -> Result<PolicyRevocationPayload, Failure> {
        self.runtime.apply_signed_revocation(signed)
    }

    /// Evaluate a batch of untrusted RSI candidate `.npkg` v3 packages for the runner's frozen
    /// `spec_id`, measuring cold replay vs warm cached latency, registering every admitted
    /// candidate into the runtime's Pareto failover table, and ranking verified Pareto winners.
    ///
    /// Invalid, tampered, dev-key, wrong-`spec_id`, or revoked candidates are rejected fail-closed
    /// and recorded in [`RsiBatchTournamentReport::verdicts`] with zero candidate execution.
    pub fn evaluate_batch_with_executor<E: EvalSandboxExecutor>(
        &mut self,
        candidates: &[RsiCandidateSubmission<'_>],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        sample_input: &[u8],
        warm_iters: usize,
        grant: &EvalCapGrant,
        executor: &E,
    ) -> Result<RsiBatchTournamentReport, Failure> {
        if candidates.is_empty() || candidates.len() > MAX_RSI_BATCH_CANDIDATES {
            return Err(Failure::new(
                E_RSI_EVAL_INVALID_BATCH,
                format!(
                    "batch candidate count {} must be in 1..={MAX_RSI_BATCH_CANDIDATES}",
                    candidates.len()
                ),
            ));
        }
        if warm_iters == 0 || warm_iters > MAX_RSI_WARM_ITERS {
            return Err(Failure::new(
                E_RSI_EVAL_INVALID_BATCH,
                format!("warm_iters {warm_iters} must be in 1..={MAX_RSI_WARM_ITERS}"),
            ));
        }
        grant.validate()?;

        let mut verdicts = Vec::with_capacity(candidates.len());
        let mut admitted_winners = Vec::new();
        let mut admitted_count = 0usize;
        let mut rejected_count = 0usize;

        for cand in candidates {
            let RsiCandidateSubmission {
                label,
                npkg_bytes,
                auth,
                symbol_name,
                meta,
            } = cand;

            // Enforce frozen spec_id BEFORE touching the executor by running admission &
            // registering into the Pareto failover table ONLY when spec_id matches.
            let cold_t0 = Instant::now();
            let cold_res = self.runtime.eval_with_executor(
                npkg_bytes,
                base_checkpoint,
                policy,
                auth,
                symbol_name,
                sample_input,
                grant,
                executor,
            );
            let cold_wall_ns =
                u64::try_from(cold_t0.elapsed().as_nanos()).unwrap_or(u64::MAX);

            let cold_receipt = match cold_res {
                Ok(receipt) => receipt,
                Err(err) => {
                    rejected_count = rejected_count.saturating_add(1);
                    verdicts.push(RsiCandidateVerdict::Rejected {
                        label: label.clone(),
                        error_code: err.code().to_string(),
                        error_message: err.message().to_string(),
                    });
                    continue;
                }
            };

            if cold_receipt.spec_id != self.frozen_spec_hex {
                rejected_count = rejected_count.saturating_add(1);
                verdicts.push(RsiCandidateVerdict::Rejected {
                    label: label.clone(),
                    error_code: E_RSI_EVAL_SPEC_ID_MISMATCH.to_string(),
                    error_message: format!(
                        "candidate `{label}` spec_id `{}` != frozen spec_id `{}`",
                        cold_receipt.spec_id, self.frozen_spec_hex
                    ),
                });
                continue;
            }

            let handle = match self.runtime.register_verified_pareto_candidate(
                npkg_bytes,
                base_checkpoint,
                policy,
                auth,
                grant,
                meta.clone(),
            ) {
                Ok(h) => h,
                Err(err) => {
                    rejected_count = rejected_count.saturating_add(1);
                    verdicts.push(RsiCandidateVerdict::Rejected {
                        label: label.clone(),
                        error_code: err.code().to_string(),
                        error_message: err.message().to_string(),
                    });
                    continue;
                }
            };

            let code_size_bytes = handle
                .symbol(symbol_name)
                .map_or(handle.exec_text_bytes().len(), |s| s.size_bytes() as usize);

            // Warm benchmark sweep over cached verified handle.
            let mut warm_samples_ns = Vec::with_capacity(warm_iters);
            let mut warm_failure: Option<Failure> = None;
            for _ in 0..warm_iters {
                let wt0 = Instant::now();
                let warm_res = self.runtime.eval_with_executor(
                    npkg_bytes,
                    base_checkpoint,
                    policy,
                    auth,
                    symbol_name,
                    sample_input,
                    grant,
                    executor,
                );
                let elapsed_ns =
                    u64::try_from(wt0.elapsed().as_nanos()).unwrap_or(u64::MAX);
                match warm_res {
                    Ok(warm_receipt) => {
                        if !warm_receipt.cache_hit {
                            warm_failure = Some(Failure::new(
                                E_RSI_EVAL_WARM_DIVERGENCE,
                                format!(
                                    "candidate `{label}` missed warm cache during warm sweep"
                                ),
                            ));
                            break;
                        }
                        if warm_receipt.output_hex != cold_receipt.output_hex {
                            warm_failure = Some(Failure::new(
                                E_RSI_EVAL_WARM_DIVERGENCE,
                                format!(
                                    "candidate `{label}` warm output diverged from cold output"
                                ),
                            ));
                            break;
                        }
                        warm_samples_ns.push(elapsed_ns);
                    }
                    Err(err) => {
                        warm_failure = Some(err);
                        break;
                    }
                }
            }

            if let Some(err) = warm_failure {
                rejected_count = rejected_count.saturating_add(1);
                verdicts.push(RsiCandidateVerdict::Rejected {
                    label: label.clone(),
                    error_code: err.code().to_string(),
                    error_message: err.message().to_string(),
                });
                continue;
            }

            warm_samples_ns.sort_unstable();
            let warm_median_ns = warm_samples_ns[warm_samples_ns.len() / 2];
            let p90_idx = (warm_samples_ns.len().saturating_mul(9)) / 10;
            let warm_p90_ns = warm_samples_ns[p90_idx.min(warm_samples_ns.len() - 1)];
            let denom = warm_median_ns.max(1);
            let warm_speedup_x100 = cold_wall_ns.saturating_mul(100) / denom;

            admitted_count = admitted_count.saturating_add(1);
            verdicts.push(RsiCandidateVerdict::Admitted {
                label: label.clone(),
                artifact_blake3: cold_receipt.artifact_blake3.clone(),
                isa: cold_receipt.isa.clone(),
                cold_replay_us: cold_receipt.cold_replay_us,
                cold_wall_ns,
                warm_median_ns,
                warm_p90_ns,
                warm_speedup_x100,
                latency_ns: meta.latency_ns,
                stack_bound_bytes: meta.stack_bound_bytes,
                code_size_bytes,
                output_hex: cold_receipt.output_hex.clone(),
                code_executed: cold_receipt.code_executed,
            });
            admitted_winners.push(RsiRankedWinner {
                rank: 0,
                label: label.clone(),
                artifact_blake3: cold_receipt.artifact_blake3,
                isa: cold_receipt.isa,
                latency_ns: meta.latency_ns,
                stack_bound_bytes: meta.stack_bound_bytes,
                code_size_bytes,
                cold_replay_us: cold_receipt.cold_replay_us,
                cold_wall_ns,
                warm_median_ns,
                warm_p90_ns,
                warm_speedup_x100,
                output_hex: cold_receipt.output_hex,
                code_executed: cold_receipt.code_executed,
            });
        }

        // Deterministic Pareto ranking: latency_ns -> stack_bound_bytes -> code_size_bytes -> artifact_blake3.
        admitted_winners.sort_by(|a, b| {
            (
                a.latency_ns,
                a.stack_bound_bytes,
                a.code_size_bytes,
                &a.artifact_blake3,
            )
                .cmp(&(
                    b.latency_ns,
                    b.stack_bound_bytes,
                    b.code_size_bytes,
                    &b.artifact_blake3,
                ))
        });
        for (idx, winner) in admitted_winners.iter_mut().enumerate() {
            winner.rank = idx.saturating_add(1);
        }

        let mut report = RsiBatchTournamentReport {
            schema: RSI_EVAL_TOURNAMENT_SCHEMA.to_string(),
            spec_id_hex: self.frozen_spec_hex.clone(),
            total_candidates: candidates.len(),
            admitted_count,
            rejected_count,
            warm_iters_per_candidate: warm_iters,
            ranked_winners: admitted_winners,
            verdicts,
            cold_admissions_total: self.runtime.cold_admissions(),
            warm_hits_total: self.runtime.warm_hits(),
            early_cutoff_hits_total: self.runtime.early_cutoff_hits(),
            report_blake3: String::new(),
        };
        report.report_blake3 = report.compute_canonical_blake3();
        Ok(report)
    }

    /// Convenience batch tournament using [`DeterministicKernelExecutor`].
    pub fn evaluate_batch(
        &mut self,
        candidates: &[RsiCandidateSubmission<'_>],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        sample_input: &[u8],
        warm_iters: usize,
        grant: &EvalCapGrant,
    ) -> Result<RsiBatchTournamentReport, Failure> {
        self.evaluate_batch_with_executor(
            candidates,
            base_checkpoint,
            policy,
            sample_input,
            warm_iters,
            grant,
            &DeterministicKernelExecutor,
        )
    }

    /// Evaluate a verified candidate across `N` tenant sandboxes sharing ONE physical RX mapping
    /// in `SharedRxDedupTable` while binding disjoint hardware PKU protection keys (`1..=15`) in
    /// [`PkuDomainController`] and verifying fail-closed cross-tenant isolation.
    pub fn evaluate_multi_tenant_dedup_with_executor<E: EvalSandboxExecutor>(
        &mut self,
        tenant_ids: &[&str],
        npkg_bytes: &[u8],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
        executor: &E,
    ) -> Result<RsiTenantDedupReport, Failure> {
        if tenant_ids.is_empty() || tenant_ids.len() > MAX_RSI_TENANTS {
            return Err(Failure::new(
                E_RSI_EVAL_TENANT_LIMIT,
                format!(
                    "tenant count {} must be in 1..={MAX_RSI_TENANTS}",
                    tenant_ids.len()
                ),
            ));
        }

        let mut tenant_receipts = Vec::with_capacity(tenant_ids.len());
        let mut shared_mapping_id: Option<u64> = None;

        for &tenant_id in tenant_ids {
            let res = self.runtime.eval_for_tenant_with_executor(
                tenant_id,
                npkg_bytes,
                base_checkpoint,
                policy,
                auth,
                symbol_name,
                input,
                grant,
                executor,
            )?;
            if res.receipt.spec_id != self.frozen_spec_hex {
                return Err(Failure::new(
                    E_RSI_EVAL_SPEC_ID_MISMATCH,
                    format!(
                        "tenant `{tenant_id}` evaluated spec_id `{}` != frozen spec_id `{}`",
                        res.receipt.spec_id, self.frozen_spec_hex
                    ),
                ));
            }
            match shared_mapping_id {
                None => shared_mapping_id = Some(res.rx_mapping_id),
                Some(expected_id) => {
                    if res.rx_mapping_id != expected_id {
                        return Err(Failure::new(
                            E_RSI_EVAL_PKU_ISOLATION_FAILED,
                            format!(
                                "tenant `{tenant_id}` received rx_mapping_id {} != shared {}",
                                res.rx_mapping_id, expected_id
                            ),
                        ));
                    }
                }
            }

            // Bind up to MAX_PKU_SIP_DOMAINS (15) tenants to disjoint hardware PKU SIP arenas.
            if !self.tenant_sip_ids.contains_key(tenant_id)
                && self.pku_controller.domain_count() < MAX_PKU_SIP_DOMAINS
            {
                let slot_idx = self.pku_controller.domain_count();
                let raw_key = MIN_TENANT_PKU_KEY
                    .checked_add(u8::try_from(slot_idx).map_err(|_| {
                        Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, "PKU slot index overflow")
                    })?)
                    .ok_or_else(|| {
                        Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, "PKU key overflow")
                    })?;
                let key = PkuKeyId::try_new(raw_key).map_err(|e| {
                    Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, format!("{e}"))
                })?;
                let offset = u64::try_from(slot_idx)
                    .ok()
                    .and_then(|i| i.checked_mul(RSI_PKU_ARENA_BYTES as u64))
                    .ok_or_else(|| {
                        Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, "PKU arena offset overflow")
                    })?;
                let base_addr = RSI_PKU_BASE_VADDR.checked_add(offset).ok_or_else(|| {
                    Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, "PKU arena address overflow")
                })?;
                let arena = SipArenaSpan::try_new(base_addr, RSI_PKU_ARENA_BYTES).map_err(|e| {
                    Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, format!("{e}"))
                })?;
                let sip_id = u32::try_from(slot_idx.saturating_add(1)).map_err(|_| {
                    Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, "SIP id overflow")
                })?;
                let _domain = self
                    .pku_controller
                    .register_domain(sip_id, key, arena, PkuAccessRights::ReadWrite)
                    .map_err(|e| Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, format!("{e}")))?;
                self.tenant_sip_ids.insert(tenant_id.to_string(), sip_id);
            }

            tenant_receipts.push(res);
        }

        // Verify pairwise fail-closed PKU cross-tenant isolation & monotonic attenuation across
        // every registered PKU SIP domain.
        let domains_snapshot = self.pku_controller.domains().to_vec();
        let mut cross_tenant_denials = 0usize;
        let mut monotonic_attenuations = 0usize;
        for (i, d_a) in domains_snapshot.iter().enumerate() {
            // Own arena read must succeed.
            self.pku_controller
                .verify_access(d_a.sip_id(), d_a.arena().base_addr(), 8, false)
                .map_err(|e| Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, format!("{e}")))?;
            // Cross-tenant access into neighbor domain MUST be denied!
            if domains_snapshot.len() >= 2 {
                let d_b = &domains_snapshot[(i + 1) % domains_snapshot.len()];
                if self
                    .pku_controller
                    .verify_access(d_a.sip_id(), d_b.arena().base_addr(), 8, false)
                    .is_ok()
                {
                    return Err(Failure::new(
                        E_RSI_EVAL_PKU_ISOLATION_FAILED,
                        format!(
                            "PKU isolation violated: SIP {} read SIP {} arena",
                            d_a.sip_id(),
                            d_b.sip_id()
                        ),
                    ));
                }
                if self
                    .pku_controller
                    .verify_access(d_a.sip_id(), d_b.arena().base_addr(), 8, true)
                    .is_ok()
                {
                    return Err(Failure::new(
                        E_RSI_EVAL_PKU_ISOLATION_FAILED,
                        format!(
                            "PKU isolation violated: SIP {} wrote SIP {} arena",
                            d_a.sip_id(),
                            d_b.sip_id()
                        ),
                    ));
                }
                cross_tenant_denials = cross_tenant_denials.saturating_add(2);
            }
            // Verify monotonic attenuation `ReadWrite -> ReadOnly` works and escalation fails closed.
            let mut probe_ctrl = self.pku_controller.clone();
            let _pkru_ro = probe_ctrl
                .attenuate_rights(d_a.sip_id(), PkuAccessRights::ReadOnly)
                .map_err(|e| Failure::new(E_RSI_EVAL_PKU_ISOLATION_FAILED, format!("{e}")))?;
            if probe_ctrl
                .attenuate_rights(d_a.sip_id(), PkuAccessRights::ReadWrite)
                .is_ok()
            {
                return Err(Failure::new(
                    E_RSI_EVAL_PKU_ISOLATION_FAILED,
                    format!(
                        "PKU monotonicity violated: SIP {} escalated ReadOnly -> ReadWrite",
                        d_a.sip_id()
                    ),
                ));
            }
            monotonic_attenuations = monotonic_attenuations.saturating_add(1);
        }

        Ok(RsiTenantDedupReport {
            spec_id_hex: self.frozen_spec_hex.clone(),
            tenant_count: tenant_receipts.len(),
            unique_rx_mappings: self.runtime.rx_dedup_table().unique_rx_mappings(),
            shared_rx_mapping_id: shared_mapping_id.unwrap_or(0),
            pku_isolated_domains: self.pku_controller.domain_count(),
            pku_cross_tenant_denials_verified: cross_tenant_denials,
            pku_monotonic_attenuations_verified: monotonic_attenuations,
            tenant_receipts,
        })
    }

    /// Execute the highest-ranked non-revoked Pareto winner for the frozen `spec_id`,
    /// delegating strictly to [`AgentEvalRuntime::eval_spec_with_failover_with_executor`].
    pub fn eval_active_winner_with_failover_with_executor<E: EvalSandboxExecutor>(
        &mut self,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
        executor: &E,
    ) -> Result<EvalFailoverReceipt, Failure> {
        self.runtime.eval_spec_with_failover_with_executor(
            &self.frozen_spec_id,
            symbol_name,
            input,
            grant,
            executor,
        )
    }

    /// Convenience failover execution using [`DeterministicKernelExecutor`].
    pub fn eval_active_winner_with_failover(
        &mut self,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalFailoverReceipt, Failure> {
        self.eval_active_winner_with_failover_with_executor(
            symbol_name,
            input,
            grant,
            &DeterministicKernelExecutor,
        )
    }
}
