#![forbid(unsafe_code)]
//! Permissionless Content-Addressed `spec_id` Superoptimization Market Store Adapter
//! (`noble-iroh-store`).
//!
//! Wires together:
//! 1. 4 KiB `bao-tree` incremental BLAKE3 Merkle streaming (`crate::bao_stream_verify`) —
//!    rejecting any 1-bit chunk-0 (or chunk `k`) tamper immediately on packet #1 BEFORE
//!    buffering the rest of the stream or touching the proof kernel;
//! 2. Unconditional `#![no_std]` `NoStdLeanKernel` `.npkg` v3 embedded `NLD1` replay
//!    (`noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_code_bound`) with mandatory
//!    consumer-owned `expected_statements` AND per-symbol code bindings, so every admitted
//!    theorem is about the candidate's exact bytes under the consumer's pinned definitions;
//! 3. Zero-trust bounded-capacity `SpecMarketIndex` (`noble_store_core::spec_market`) with
//!    non-dev SP 800-208 LMS/HSS key custody (`DEV_CI_LMS_PUBKEY_BLAKE3` rejected fail-closed),
//!    monotonic non-widening refinement subtyping (`nsto_subtype_edges`), deterministic
//!    Pareto/objective tournament selection, and atomic rollback history.
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.

use std::collections::BTreeMap;
use std::fmt;
use std::time::Instant;

use noble_ca_fabric::late_binder::{HardwareLateBinder, HardwareProfile};
use noble_ca_fabric::pareto_resolver::ParetoCandidate;
use noble_ca_fabric::revocation::{
    LmsRevocationFailover, PolicyRevocationPayload, ProvedImplRecord, SignedPolicyRevocation,
};
use noble_ca_fabric::{E_NO_ADMITTED_IMPL, E_REVOCATION_SIG_INVALID};
use noble_store_core::core::IsaTarget;
use noble_store_core::spec_market::{
    CandidateAdmissionInput, CandidateAuthProof, ConsumerMeasuredPerf, FrozenSpecId,
    MarketRollbackReceipt, MarketSlotKey, MarketTournamentOutcome, SelectionObjective,
    SpecMarketError, SpecMarketIndex, TargetIsa, VerifiedCandidateCert, VerifiedReplayEvidence,
    MAX_MARKET_SLOTS, MAX_ROLLBACK_HISTORY_PER_SLOT,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_replay_code_bound, NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3Error,
};
use noble_verify_core::pqc_lms::LmsPublicKey;
use noble_verify_core::vcgen_refine_pipeline::refinements::RefinementCalleeContract;

use crate::bao_stream_verify::{
    encode_bao_stream, BaoEncodedStream, BaoStreamError, BaoStreamErrorKind, BaoStreamVerifier,
};

/// Hard upper bound on verified `.npkg` v3 blobs cached in [`SuperoptMarketStore`].
pub const MAX_MARKET_CACHED_ARTIFACTS: usize =
    MAX_MARKET_SLOTS * (MAX_ROLLBACK_HISTORY_PER_SLOT + 1);

/// Hard upper bound on applied SP 800-208 LMS revocations retained by [`SuperoptMarketStore`].
pub const MAX_MARKET_REVOCATIONS: usize = 256;

/// Canonical checker identity recorded for `NoStdLeanKernel` code-bound market admissions.
pub const MARKET_CHECKER_ID: &str = "noble-nostd-lean-kernel/v1";

/// Denial code when an artifact referenced by a winning cert is missing from the local cache.
pub const E_SUPEROPT_ARTIFACT_NOT_CACHED: &str = "E_SUPEROPT_ARTIFACT_NOT_CACHED";
/// Denial code when the local verified artifact cache hits its hard bound.
pub const E_SUPEROPT_CACHE_FULL: &str = "E_SUPEROPT_CACHE_FULL";

/// Closed error classification for [`SuperoptMarketStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SuperoptMarketErrorKind {
    Bao(crate::bao_stream_verify::BaoStreamErrorKind),
    NpkgV3(noble_verify_core::npkg_v3_core::NpkgV3ErrorKind),
    Market(noble_store_core::spec_market::SpecMarketErrorKind),
    ArtifactNotCached,
    CacheFull,
    RevocationSigInvalid,
    NoAdmittedImpl,
}

/// Fail-closed structured error returned by [`SuperoptMarketStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuperoptMarketError {
    pub kind: SuperoptMarketErrorKind,
    pub code: &'static str,
    pub message: String,
    pub packets_processed_before_reject: usize,
}

impl SuperoptMarketError {
    fn from_bao(err: BaoStreamError, packets_processed: usize) -> Self {
        Self {
            kind: SuperoptMarketErrorKind::Bao(err.kind),
            code: err.code,
            message: err.message,
            packets_processed_before_reject: packets_processed,
        }
    }

    fn from_v3(err: NpkgV3Error, packets_processed: usize) -> Self {
        Self {
            kind: SuperoptMarketErrorKind::NpkgV3(err.kind),
            code: err.code,
            message: err.message,
            packets_processed_before_reject: packets_processed,
        }
    }

    fn from_market(err: SpecMarketError, packets_processed: usize) -> Self {
        Self {
            kind: SuperoptMarketErrorKind::Market(err.kind),
            code: err.code,
            message: err.message,
            packets_processed_before_reject: packets_processed,
        }
    }
}

impl fmt::Display for SuperoptMarketError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}: {} (packets_processed={})",
            self.code, self.message, self.packets_processed_before_reject
        )
    }
}

impl std::error::Error for SuperoptMarketError {}

/// Permissionless candidate submission delivered over a 4 KiB Bao-verified stream.
pub struct SuperoptCandidateSubmission<'a> {
    pub expected_spec_id: FrozenSpecId,
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub target_isa: TargetIsa,
    pub objective: SelectionObjective,
    pub consumer_perf: ConsumerMeasuredPerf,
    pub fuel_bound: u64,
    pub callee_contract: RefinementCalleeContract,
    pub expected_bao_root: [u8; 32],
    pub stream: &'a BaoEncodedStream,
    pub v3_auth: NpkgV3Auth<'a>,
    /// Consumer statements AND code bindings (required by the type, audit C1/C2).
    pub policy: NpkgV3AdmissionPolicy<'a>,
    pub market_auth: CandidateAuthProof<'a>,
}

/// Verified submission receipt returned ONLY after Bao streaming, live `NoStdLeanKernel`
/// consumer-statement-bound replay, non-dev auth, subtype monotonicity, and tournament promotion
/// all succeed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuperoptSubmissionReceipt {
    pub outcome: MarketTournamentOutcome,
    pub bao_root: [u8; 32],
    pub npkg_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub generation: u64,
    pub winner_cert_blake3: [u8; 32],
    pub replayed_symbol_count: usize,
    pub replay_latency_us: u64,
}

#[derive(Clone, Debug)]
struct CachedVerifiedArtifact {
    bao_root: [u8; 32],
    npkg_v3_bytes: Vec<u8>,
}

/// Code-bound candidate record retained in [`SuperoptMarketStore`] for hardware-profile-aware
/// Pareto selection (`ParetoResolver` + `HardwareLateBinder`) and LMS revocation failover.
#[derive(Clone, Debug, PartialEq, Eq)]
struct AdmittedMarketCandidate {
    cert: VerifiedCandidateCert,
    isa_profile: NpkgCoreIsaProfile,
}

/// Hardware-profile-resolved, non-revoked code-bound candidate selected by
/// [`SuperoptMarketStore::resolve_pareto_for_hardware_profile`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedMarketCandidate {
    pub profile: HardwareProfile,
    pub cert: VerifiedCandidateCert,
    pub isa_profile: NpkgCoreIsaProfile,
    pub failed_over: bool,
    pub revoked_candidates_skipped: usize,
}

fn npkg_profile_to_store_isa(isa: NpkgCoreIsaProfile) -> IsaTarget {
    match isa {
        NpkgCoreIsaProfile::X86_64Baseline => IsaTarget::X86_64Baseline,
        NpkgCoreIsaProfile::X86_64Avx2 => IsaTarget::X86_64Avx2,
        NpkgCoreIsaProfile::X86_64Avx512Vl => IsaTarget::X86_64Avx512,
        NpkgCoreIsaProfile::Aarch64Neon => IsaTarget::Aarch64,
        // Riscv64 is not a supported x86/wasm hardware profile in HostIsaCapability; map conservatively.
        NpkgCoreIsaProfile::Riscv64 => IsaTarget::Aarch64,
        NpkgCoreIsaProfile::Wasm32 => IsaTarget::Wasm32,
    }
}

fn target_sem_id_for_isa(isa: NpkgCoreIsaProfile) -> &'static str {
    match isa {
        NpkgCoreIsaProfile::X86_64Baseline => "x86_64_baseline_target_sem/v1",
        NpkgCoreIsaProfile::X86_64Avx2 => "x86_64_avx2_target_sem/v1",
        NpkgCoreIsaProfile::X86_64Avx512Vl => "x86_64_avx512_target_sem/v1",
        NpkgCoreIsaProfile::Aarch64Neon => "aarch64_neon_target_sem/v1",
        NpkgCoreIsaProfile::Riscv64 => "riscv64_target_sem/v1",
        NpkgCoreIsaProfile::Wasm32 => "wasm32_target_sem/v1",
    }
}

fn candidate_to_pareto(rec: &AdmittedMarketCandidate) -> ParetoCandidate {
    let art_hex = hex::encode(rec.cert.artifact_blake3());
    ParetoCandidate {
        label: format!("{}:{}", rec.isa_profile.as_str(), &art_hex[..12]),
        spec_id: rec.cert.spec_id().to_hex(),
        artifact_blake3: art_hex,
        isa_required: npkg_profile_to_store_isa(rec.isa_profile),
        target_sem_id: target_sem_id_for_isa(rec.isa_profile).to_string(),
        checker_id: MARKET_CHECKER_ID.to_string(),
        latency_ns: rec.cert.latency_ns(),
        stack_bound_bytes: rec.cert.peak_stack_bytes(),
        code_size_bytes: rec.cert.code_bytes(),
    }
}

fn is_record_revoked(
    revocations: &[PolicyRevocationPayload],
    cert: &VerifiedCandidateCert,
    isa_profile: NpkgCoreIsaProfile,
) -> bool {
    if revocations.is_empty() {
        return false;
    }
    let art_hex = hex::encode(cert.artifact_blake3());
    let text_hex = hex::encode(cert.exec_text_blake3());
    let store_isa = npkg_profile_to_store_isa(isa_profile).as_str();
    let npkg_isa = isa_profile.as_str();
    let sem_id = target_sem_id_for_isa(isa_profile);
    for rev in revocations {
        if rev
            .revoked_artifact_blake3s
            .iter()
            .any(|d| d == &art_hex || d == &text_hex)
        {
            return true;
        }
        if rev
            .revoked_isas
            .iter()
            .any(|i| i == store_isa || i == npkg_isa)
        {
            return true;
        }
        if rev.revoked_target_sem_ids.iter().any(|s| s == sem_id) {
            return true;
        }
        if rev
            .revoked_checker_ids
            .iter()
            .any(|c| c == MARKET_CHECKER_ID)
        {
            return true;
        }
    }
    false
}

/// Zero-trust permissionless `spec_id` superoptimization market store.
#[derive(Clone, Debug)]
pub struct SuperoptMarketStore {
    index: SpecMarketIndex,
    verified_blobs: BTreeMap<[u8; 32], CachedVerifiedArtifact>,
    admitted_candidates: BTreeMap<FrozenSpecId, Vec<AdmittedMarketCandidate>>,
    revocation_authority_pk: Option<LmsPublicKey>,
    applied_revocations: Vec<PolicyRevocationPayload>,
    max_cached_artifacts: usize,
    rejected_submissions: u64,
    accepted_submissions: u64,
}

impl Default for SuperoptMarketStore {
    fn default() -> Self {
        Self::new()
    }
}

impl SuperoptMarketStore {
    pub fn new() -> Self {
        Self {
            index: SpecMarketIndex::new(),
            verified_blobs: BTreeMap::new(),
            admitted_candidates: BTreeMap::new(),
            revocation_authority_pk: None,
            applied_revocations: Vec::new(),
            max_cached_artifacts: MAX_MARKET_CACHED_ARTIFACTS,
            rejected_submissions: 0,
            accepted_submissions: 0,
        }
    }

    /// Pin an SP 800-208 LMS revocation authority public key on this market store.
    pub fn with_revocation_authority(mut self, authority_pk: LmsPublicKey) -> Self {
        self.revocation_authority_pk = Some(authority_pk);
        self
    }

    /// Set/update the pinned SP 800-208 LMS revocation authority public key.
    pub fn set_revocation_authority(&mut self, authority_pk: LmsPublicKey) {
        self.revocation_authority_pk = Some(authority_pk);
    }

    pub fn applied_revocations(&self) -> &[PolicyRevocationPayload] {
        &self.applied_revocations
    }

    /// Authenticate and apply an SP 800-208 LMS-signed [`SignedPolicyRevocation`].
    /// Fails closed with `E_REVOCATION_SIG_INVALID` if no authority is pinned or if the
    /// signature/key/payload fails verification.
    pub fn apply_signed_revocation(
        &mut self,
        signed: &SignedPolicyRevocation,
    ) -> Result<PolicyRevocationPayload, SuperoptMarketError> {
        let Some(ref authority_pk) = self.revocation_authority_pk else {
            return Err(SuperoptMarketError {
                kind: SuperoptMarketErrorKind::RevocationSigInvalid,
                code: E_REVOCATION_SIG_INVALID,
                message: "no pinned SP 800-208 LMS revocation authority configured on SuperoptMarketStore"
                    .to_string(),
                packets_processed_before_reject: 0,
            });
        };
        if self.applied_revocations.len() >= MAX_MARKET_REVOCATIONS {
            return Err(SuperoptMarketError {
                kind: SuperoptMarketErrorKind::CacheFull,
                code: E_SUPEROPT_CACHE_FULL,
                message: format!(
                    "market revocation registry reached hard cap {MAX_MARKET_REVOCATIONS}"
                ),
                packets_processed_before_reject: 0,
            });
        }
        let payload = signed.verify_against(authority_pk).map_err(|e| SuperoptMarketError {
            kind: SuperoptMarketErrorKind::RevocationSigInvalid,
            code: E_REVOCATION_SIG_INVALID,
            message: format!("{e}"),
            packets_processed_before_reject: 0,
        })?;
        self.applied_revocations.push(payload.clone());
        Ok(payload)
    }

    /// Construct a bounded market store with explicit tighter slot, rollback-history, and
    /// artifact-cache caps. Fails closed if any cap is `0` or exceeds its global hard bound.
    pub fn with_caps(
        max_slots: usize,
        max_rollback_history: usize,
        max_cached_artifacts: usize,
    ) -> Result<Self, SuperoptMarketError> {
        let index = SpecMarketIndex::with_caps(max_slots, max_rollback_history)
            .map_err(|err| SuperoptMarketError::from_market(err, 0))?;
        if max_cached_artifacts == 0 || max_cached_artifacts > MAX_MARKET_CACHED_ARTIFACTS {
            return Err(SuperoptMarketError::from_market(
                SpecMarketError::new(
                    noble_store_core::spec_market::SpecMarketErrorKind::InvalidCapacity,
                    format!(
                        "max_cached_artifacts ({max_cached_artifacts}) must be in 1..={MAX_MARKET_CACHED_ARTIFACTS}"
                    ),
                ),
                0,
            ));
        }
        Ok(Self {
            index,
            verified_blobs: BTreeMap::new(),
            admitted_candidates: BTreeMap::new(),
            revocation_authority_pk: None,
            applied_revocations: Vec::new(),
            max_cached_artifacts,
            rejected_submissions: 0,
            accepted_submissions: 0,
        })
    }

    pub fn index(&self) -> &SpecMarketIndex {
        &self.index
    }

    pub const fn rejected_submissions(&self) -> u64 {
        self.rejected_submissions
    }

    pub const fn accepted_submissions(&self) -> u64 {
        self.accepted_submissions
    }

    pub fn cached_artifact_count(&self) -> usize {
        self.verified_blobs.len()
    }

    /// Evict ONLY cached blobs that are NOT referenced as the active winner OR in rollback
    /// history of ANY slot. Never deletes a referenced active or rollback-history blob.
    pub fn evict_unreferenced_blobs(&mut self) -> usize {
        let unreferenced: Vec<[u8; 32]> = self
            .verified_blobs
            .keys()
            .copied()
            .filter(|digest| !self.index.is_artifact_referenced(digest))
            .collect();
        let count = unreferenced.len();
        for digest in unreferenced {
            self.verified_blobs.remove(&digest);
        }
        count
    }

    pub fn winner(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<&VerifiedCandidateCert> {
        self.index.winner(spec_id, target_isa)
    }

    pub fn slot_generation(&self, spec_id: FrozenSpecId, target_isa: TargetIsa) -> Option<u64> {
        self.index.slot_generation(spec_id, target_isa)
    }

    /// Submit an untrusted `.npkg` v3 candidate delivered as a 4 KiB Bao stream.
    ///
    /// Execution order (strictly fail-closed at every boundary):
    /// 1. Incremental 4 KiB `BaoStreamVerifier` — rejects 1-bit chunk-0 tamper on packet #1
    ///    with `E_BAO_ROOT_MISMATCH` before buffering remaining packets or calling the kernel;
    /// 2. Mandatory consumer-owned `expected_statements` guard (`E_NPKG_V3_UNBOUND_STATEMENT`)
    ///    and code-binding guard (`E_NPKG_V3_BINDING_REQUIRED`);
    /// 3. Unconditional `#![no_std]` `NoStdLeanKernel` CIC replay via
    ///    `verify_npkg_v3_and_replay_code_bound` (plus Verus `.npkg` v3 layout & dev-key firewall);
    /// 4. Sealed [`VerifiedReplayEvidence::from_code_bound_replay`] admission into [`SpecMarketIndex`]
    ///    checking `spec_id`, `contract_id`, `abi_id`, non-dev LMS/HSS or pinned-spec auth,
    ///    monotonic non-widening subtype edges (`nsto_subtype_edges`), and Pareto/objective
    ///    strict improvement!
    pub fn submit_candidate_bao_stream(
        &mut self,
        request: SuperoptCandidateSubmission<'_>,
    ) -> Result<SuperoptSubmissionReceipt, SuperoptMarketError> {
        let SuperoptCandidateSubmission {
            expected_spec_id,
            expected_contract_id,
            expected_abi_id,
            target_isa,
            objective,
            consumer_perf,
            fuel_bound,
            callee_contract,
            expected_bao_root,
            stream,
            v3_auth,
            policy,
            market_auth,
        } = request;

        // Stage 1: Incremental 4 KiB Bao stream verification (fail immediately on packet #1 tamper)
        let mut verifier = match BaoStreamVerifier::new(expected_bao_root, stream.total_len) {
            Ok(v) => v,
            Err(err) => {
                self.rejected_submissions = self.rejected_submissions.saturating_add(1);
                return Err(SuperoptMarketError::from_bao(err, 0));
            }
        };
        if stream.chunk_count != verifier.chunk_count() {
            self.rejected_submissions = self.rejected_submissions.saturating_add(1);
            return Err(SuperoptMarketError::from_bao(
                BaoStreamError::new(
                    BaoStreamErrorKind::LengthMismatch,
                    format!(
                        "stream chunk_count {} != expected {} for total_len={}",
                        stream.chunk_count,
                        verifier.chunk_count(),
                        stream.total_len
                    ),
                ),
                0,
            ));
        }

        let mut packets_processed = 0usize;
        for packet in &stream.packets {
            packets_processed = packets_processed.saturating_add(1);
            if let Err(err) = verifier.verify_chunk(packet) {
                self.rejected_submissions = self.rejected_submissions.saturating_add(1);
                return Err(SuperoptMarketError::from_bao(err, packets_processed));
            }
        }

        let npkg_bytes = match verifier.finish() {
            Ok(bytes) => bytes,
            Err(err) => {
                self.rejected_submissions = self.rejected_submissions.saturating_add(1);
                return Err(SuperoptMarketError::from_bao(err, packets_processed));
            }
        };

        // Stage 2: consumer-owned statements AND code bindings are required fields of
        // `NpkgV3AdmissionPolicy`, so an unbound submission does not compile; maps that miss a
        // symbol are refused by the replay below.

        // Stage 3: Live `#![no_std]` NoStdLeanKernel CIC replay of 100% of embedded NLD1 deltas
        let replay_start = Instant::now();
        let code_bound = match verify_npkg_v3_and_replay_code_bound(&npkg_bytes, &v3_auth, &policy) {
            Ok(v) => v,
            Err(err) => {
                self.rejected_submissions = self.rejected_submissions.saturating_add(1);
                return Err(SuperoptMarketError::from_v3(err, packets_processed));
            }
        };
        let replay_latency_us = replay_start.elapsed().as_micros() as u64;

        let replay_evidence = VerifiedReplayEvidence::from_code_bound_replay(&code_bound);
        let replayed_symbol_count = replay_evidence.replayed_symbol_count();
        let artifact_blake3 = *replay_evidence.artifact_blake3();
        let exec_text_blake3 = *code_bound.view().structure().exec_text_blake3();
        let primary_isa_profile = code_bound
            .view()
            .structure()
            .proof_entries()
            .first()
            .map(|p| p.isa_profile())
            .unwrap_or(match target_isa {
                TargetIsa::X86_64 => NpkgCoreIsaProfile::X86_64Baseline,
                TargetIsa::Aarch64 => NpkgCoreIsaProfile::Aarch64Neon,
                TargetIsa::Riscv64 => NpkgCoreIsaProfile::Riscv64,
                TargetIsa::Wasm32 | TargetIsa::Ecp5Rtl => NpkgCoreIsaProfile::Wasm32,
            });
        let npkg_blake3 = *blake3::hash(&npkg_bytes).as_bytes();

        // Fail-closed: refuse to admit a candidate whose artifact, exec_text, ISA, target_sem_id,
        // or checker_id is already revoked by an applied SP 800-208 LMS revocation.
        if !self.applied_revocations.is_empty() {
            let art_hex = hex::encode(artifact_blake3);
            let text_hex = hex::encode(exec_text_blake3);
            let store_isa = npkg_profile_to_store_isa(primary_isa_profile).as_str();
            let npkg_isa = primary_isa_profile.as_str();
            let sem_id = target_sem_id_for_isa(primary_isa_profile);
            let already_revoked = self.applied_revocations.iter().any(|rev| {
                rev.revoked_artifact_blake3s
                    .iter()
                    .any(|d| d == &art_hex || d == &text_hex)
                    || rev
                        .revoked_isas
                        .iter()
                        .any(|i| i == store_isa || i == npkg_isa)
                    || rev.revoked_target_sem_ids.iter().any(|s| s == sem_id)
                    || rev
                        .revoked_checker_ids
                        .iter()
                        .any(|c| c == MARKET_CHECKER_ID)
            });
            if already_revoked {
                self.rejected_submissions = self.rejected_submissions.saturating_add(1);
                return Err(SuperoptMarketError {
                    kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                    code: E_NO_ADMITTED_IMPL,
                    message: format!(
                        "candidate `{art_hex}` (isa={npkg_isa}) is disqualified by an active LMS policy revocation"
                    ),
                    packets_processed_before_reject: packets_processed,
                });
            }
        }

        // Evict any unreferenced blobs BEFORE capacity enforcement so prior rollbacks or
        // evictions can NEVER jam the cache with E_SUPEROPT_CACHE_FULL.
        let _evicted_before_cap = self.evict_unreferenced_blobs();

        // If promoting this candidate will evict a uniquely-referenced oldest rollback-history
        // entry from the same slot, the net cached blob count remains <= max_cached_artifacts.
        let will_free_unreferenced_on_promote = self
            .index
            .slot_oldest_eviction_candidate(expected_spec_id, target_isa)
            .is_some_and(|evict_cand| {
                evict_cand != artifact_blake3
                    && self.verified_blobs.contains_key(&evict_cand)
                    && self.index.artifact_reference_count(&evict_cand) == 1
            });

        // Enforce bounded artifact cache cap before mutating index state
        if !self.verified_blobs.contains_key(&artifact_blake3)
            && self.verified_blobs.len() >= self.max_cached_artifacts
            && !will_free_unreferenced_on_promote
        {
            self.rejected_submissions = self.rejected_submissions.saturating_add(1);
            return Err(SuperoptMarketError {
                kind: SuperoptMarketErrorKind::CacheFull,
                code: E_SUPEROPT_CACHE_FULL,
                message: format!(
                    "verified artifact cache reached hard cap {}",
                    self.max_cached_artifacts
                ),
                packets_processed_before_reject: packets_processed,
            });
        }

        // Stage 4: Zero-trust SpecMarketIndex admission + subtype monotonicity + tournament
        let outcome = match self.index.register_or_compete(
            objective,
            CandidateAdmissionInput {
                expected_spec_id,
                expected_contract_id,
                expected_abi_id,
                target_isa,
                consumer_perf,
                fuel_bound,
                callee_contract,
                replay_evidence: &replay_evidence,
                auth: market_auth,
            },
        ) {
            Ok(out) => out,
            Err(err) => {
                self.rejected_submissions = self.rejected_submissions.saturating_add(1);
                return Err(SuperoptMarketError::from_market(err, packets_processed));
            }
        };

        let (generation, winner_cert_blake3, evicted_artifact) = match &outcome {
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation,
                cert_blake3,
                artifact_blake3: _,
            } => (*generation, *cert_blake3, None),
            MarketTournamentOutcome::Promoted {
                key: _,
                old_generation: _,
                new_generation,
                old_cert_blake3: _,
                new_cert_blake3,
                new_artifact_blake3: _,
                upgrade_cert_blake3: _,
                evicted_oldest_artifact_blake3,
            } => (*new_generation, *new_cert_blake3, *evicted_oldest_artifact_blake3),
        };

        // Only evict the displaced history blob if ZERO slots (active OR rollback history) still
        // reference it! Remove before inserting so len stays <= max_cached_artifacts.
        if let Some(evicted) = evicted_artifact {
            if evicted != artifact_blake3 && !self.index.is_artifact_referenced(&evicted) {
                self.verified_blobs.remove(&evicted);
            }
        }
        self.verified_blobs.insert(
            artifact_blake3,
            CachedVerifiedArtifact {
                bao_root: expected_bao_root,
                npkg_v3_bytes: npkg_bytes,
            },
        );
        if let Some(winner_cert) = self.index.winner(expected_spec_id, target_isa).cloned() {
            let list = self
                .admitted_candidates
                .entry(expected_spec_id)
                .or_default();
            if let Some(existing) = list
                .iter_mut()
                .find(|c| c.cert.artifact_blake3() == winner_cert.artifact_blake3())
            {
                existing.cert = winner_cert;
                existing.isa_profile = primary_isa_profile;
            } else {
                list.push(AdmittedMarketCandidate {
                    cert: winner_cert,
                    isa_profile: primary_isa_profile,
                });
            }
            let cached_ref = &self.verified_blobs;
            list.retain(|c| cached_ref.contains_key(c.cert.artifact_blake3()));
        }
        self.accepted_submissions = self.accepted_submissions.saturating_add(1);

        Ok(SuperoptSubmissionReceipt {
            outcome,
            bao_root: expected_bao_root,
            npkg_blake3,
            artifact_blake3,
            generation,
            winner_cert_blake3,
            replayed_symbol_count,
            replay_latency_us,
        })
    }

    /// Serve the current verified winner for `(FrozenSpecId, TargetIsa)` as a 4 KiB Bao stream
    /// ready for fail-closed incremental streaming into a consumer `SpecHandle`.
    pub fn serve_winner_bao_stream(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Result<(VerifiedCandidateCert, BaoEncodedStream), SuperoptMarketError> {
        let cert = self.index.winner(spec_id, target_isa).ok_or_else(|| {
            SuperoptMarketError::from_market(
                SpecMarketError::new(
                    noble_store_core::spec_market::SpecMarketErrorKind::SlotNotFound,
                    format!(
                        "no winner registered for ({}, {})",
                        spec_id.to_hex(),
                        target_isa.as_str()
                    ),
                ),
                0,
            )
        })?;
        if !self.applied_revocations.is_empty() {
            let isa_prof = self
                .admitted_candidates
                .get(&spec_id)
                .and_then(|list| {
                    list.iter()
                        .find(|c| c.cert.artifact_blake3() == cert.artifact_blake3())
                        .map(|c| c.isa_profile)
                })
                .unwrap_or(match target_isa {
                    TargetIsa::X86_64 => NpkgCoreIsaProfile::X86_64Baseline,
                    TargetIsa::Aarch64 => NpkgCoreIsaProfile::Aarch64Neon,
                    TargetIsa::Riscv64 => NpkgCoreIsaProfile::Riscv64,
                    TargetIsa::Wasm32 | TargetIsa::Ecp5Rtl => NpkgCoreIsaProfile::Wasm32,
                });
            if is_record_revoked(&self.applied_revocations, cert, isa_prof) {
                return Err(SuperoptMarketError {
                    kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                    code: E_NO_ADMITTED_IMPL,
                    message: format!(
                        "active winner for ({}, {}) is revoked by SP 800-208 LMS policy revocation",
                        spec_id.to_hex(),
                        target_isa.as_str()
                    ),
                    packets_processed_before_reject: 0,
                });
            }
        }
        let cached = self
            .verified_blobs
            .get(cert.artifact_blake3())
            .ok_or_else(|| SuperoptMarketError {
                kind: SuperoptMarketErrorKind::ArtifactNotCached,
                code: E_SUPEROPT_ARTIFACT_NOT_CACHED,
                message: "winning candidate artifact is not cached in SuperoptMarketStore"
                    .to_string(),
                packets_processed_before_reject: 0,
            })?;
        let stream = encode_bao_stream(&cached.npkg_v3_bytes)
            .map_err(|err| SuperoptMarketError::from_bao(err, 0))?;
        if stream.root_hash != cached.bao_root {
            return Err(SuperoptMarketError::from_bao(
                BaoStreamError::new(
                    crate::bao_stream_verify::BaoStreamErrorKind::RootMismatch,
                    "cached artifact Bao root diverged from verified submission root",
                ),
                0,
            ));
        }
        Ok((cert.clone(), stream))
    }

    /// Atomically roll back a market slot to its previous verified winner and immediately
    /// clean up any rolled-back blob no longer referenced by ANY slot's active winner or
    /// rollback history.
    pub fn rollback_slot(
        &mut self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Result<MarketRollbackReceipt, SuperoptMarketError> {
        let receipt = self
            .index
            .rollback(spec_id, target_isa)
            .map_err(|err| SuperoptMarketError::from_market(err, 0))?;
        if !self
            .index
            .is_artifact_referenced(&receipt.rolled_back_artifact_blake3)
        {
            self.verified_blobs
                .remove(&receipt.rolled_back_artifact_blake3);
        }
        Ok(receipt)
    }

    pub fn slot_key(spec_id: FrozenSpecId, target_isa: TargetIsa) -> MarketSlotKey {
        MarketSlotKey::new(spec_id, target_isa)
    }

    /// Resolve the Pareto-optimal non-revoked code-bound candidate for `(spec_id, profile)` using
    /// `noble-ca-fabric`'s [`HardwareLateBinder`], [`ParetoResolver`](noble_ca_fabric::pareto_resolver::ParetoResolver),
    /// and [`LmsRevocationFailover`].
    ///
    /// Strictly enforces:
    /// - Only real `NpkgV3CodeBound`-admitted candidates cached in `self.verified_blobs` are eligible;
    /// - Strict hardware-profile ISA compatibility (`profile.supports_npkg_isa` & `supports_market_isa`);
    /// - SP 800-208 LMS policy revocations (`E_NO_ADMITTED_IMPL` fail-closed when none remain);
    /// - Deterministic Pareto ranking `(latency_ns, peak_stack_bytes, code_bytes)`.
    pub fn resolve_pareto_for_hardware_profile(
        &self,
        spec_id: FrozenSpecId,
        profile: HardwareProfile,
    ) -> Result<ResolvedMarketCandidate, SuperoptMarketError> {
        let Some(records) = self.admitted_candidates.get(&spec_id) else {
            return Err(SuperoptMarketError {
                kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                code: E_NO_ADMITTED_IMPL,
                message: format!(
                    "no code-bound candidates admitted for spec_id `{}`",
                    spec_id.to_hex()
                ),
                packets_processed_before_reject: 0,
            });
        };

        let compatible: Vec<&AdmittedMarketCandidate> = records
            .iter()
            .filter(|rec| {
                self.verified_blobs.contains_key(rec.cert.artifact_blake3())
                    && profile.supports_market_isa(rec.cert.target_isa())
                    && profile.supports_npkg_isa(rec.isa_profile)
            })
            .collect();

        if compatible.is_empty() {
            return Err(SuperoptMarketError {
                kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                code: E_NO_ADMITTED_IMPL,
                message: format!(
                    "no code-bound candidates compatible with profile `{}` for spec_id `{}`",
                    profile.as_str(),
                    spec_id.to_hex()
                ),
                packets_processed_before_reject: 0,
            });
        }

        let revoked_skipped = compatible
            .iter()
            .filter(|rec| is_record_revoked(&self.applied_revocations, &rec.cert, rec.isa_profile))
            .count();

        let pareto_list: Vec<ParetoCandidate> = compatible
            .iter()
            .filter(|rec| !is_record_revoked(&self.applied_revocations, &rec.cert, rec.isa_profile))
            .map(|rec| candidate_to_pareto(rec))
            .collect();

        // Cross-check through `HardwareLateBinder` (which delegates to `ParetoResolver`) AND
        // `LmsRevocationFailover` when an authority key is pinned.
        let spec_hex = spec_id.to_hex();
        let binder = HardwareLateBinder::new(profile);
        let selected_pareto = binder
            .select_best_candidate(&spec_hex, &pareto_list, &self.applied_revocations)
            .map_err(|e| SuperoptMarketError {
                kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                code: E_NO_ADMITTED_IMPL,
                message: format!("{e}"),
                packets_processed_before_reject: 0,
            })?;

        if let Some(ref authority_pk) = self.revocation_authority_pk {
            let proved_records: Vec<ProvedImplRecord> = pareto_list
                .iter()
                .map(ParetoCandidate::to_proved_impl_record)
                .collect();
            let mut failover =
                LmsRevocationFailover::new(spec_hex.clone(), authority_pk.clone(), proved_records)
                    .map_err(|e| SuperoptMarketError {
                        kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                        code: E_NO_ADMITTED_IMPL,
                        message: format!("{e}"),
                        packets_processed_before_reject: 0,
                    })?;
            for rev in &self.applied_revocations {
                let _ = failover
                    .apply_verified_payload(rev.clone())
                    .map_err(|e| SuperoptMarketError {
                        kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                        code: E_NO_ADMITTED_IMPL,
                        message: format!("{e}"),
                        packets_processed_before_reject: 0,
                    })?;
            }
            if failover.active().is_none() {
                return Err(SuperoptMarketError {
                    kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                    code: E_NO_ADMITTED_IMPL,
                    message: format!(
                        "all candidates for spec_id `{spec_hex}` on profile `{}` are revoked",
                        profile.as_str()
                    ),
                    packets_processed_before_reject: 0,
                });
            }
        }

        let matched = compatible
            .iter()
            .find(|rec| hex::encode(rec.cert.artifact_blake3()) == selected_pareto.artifact_blake3)
            .ok_or_else(|| SuperoptMarketError {
                kind: SuperoptMarketErrorKind::NoAdmittedImpl,
                code: E_NO_ADMITTED_IMPL,
                message: "selected Pareto candidate missing from compatible set".to_string(),
                packets_processed_before_reject: 0,
            })?;

        Ok(ResolvedMarketCandidate {
            profile,
            cert: matched.cert.clone(),
            isa_profile: matched.isa_profile,
            failed_over: revoked_skipped > 0,
            revoked_candidates_skipped: revoked_skipped,
        })
    }

    /// Resolve the Pareto-optimal non-revoked code-bound candidate for `(spec_id, profile)` and
    /// stream its verified `.npkg` v3 payload over 4 KiB Bao-verified streaming.
    pub fn serve_pareto_winner_for_hardware_profile(
        &self,
        spec_id: FrozenSpecId,
        profile: HardwareProfile,
    ) -> Result<(ResolvedMarketCandidate, BaoEncodedStream), SuperoptMarketError> {
        let resolved = self.resolve_pareto_for_hardware_profile(spec_id, profile)?;
        let cached = self
            .verified_blobs
            .get(resolved.cert.artifact_blake3())
            .ok_or_else(|| SuperoptMarketError {
                kind: SuperoptMarketErrorKind::ArtifactNotCached,
                code: E_SUPEROPT_ARTIFACT_NOT_CACHED,
                message: "resolved Pareto candidate artifact is not cached".to_string(),
                packets_processed_before_reject: 0,
            })?;
        let stream = encode_bao_stream(&cached.npkg_v3_bytes)
            .map_err(|err| SuperoptMarketError::from_bao(err, 0))?;
        if stream.root_hash != cached.bao_root {
            return Err(SuperoptMarketError::from_bao(
                BaoStreamError::new(
                    crate::bao_stream_verify::BaoStreamErrorKind::RootMismatch,
                    "cached artifact Bao root diverged from verified submission root",
                ),
                0,
            ));
        }
        Ok((resolved, stream))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_verify_core::npkg_v3_core::{E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_UNBOUND_STATEMENT};

    use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};

    use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
    use noble_store_core::spec_market::{
        E_MARKET_AUTH_FAILED, E_MARKET_DEV_KEY_FORBIDDEN, E_MARKET_INVALID_CAPACITY,
        E_MARKET_NOT_STRICTLY_IMPROVING, E_MARKET_SPEC_ID_MISMATCH, E_MARKET_STACK_WIDENED,
    };
    use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol, ReleaseKeyCustodyProfile,
        E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_REPLAY_FAILED, E_NPKG_V3_SPEC_ID_MISMATCH,
        E_RELEASE_DEV_KEY_FORBIDDEN,
    };
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::pqc_lms::{
        shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
        LMS_TREE_HEIGHT,
    };
    use noble_verify_core::vcgen_refine_pipeline::refinements::RefinePrimType;
    use noble_verify_core::{BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits};

    use crate::bao_stream_verify::E_BAO_ROOT_MISMATCH;

    const D_PBLC: [u8; 2] = [0x80, 0x80];
    const D_MESG: [u8; 2] = [0x81, 0x81];
    const D_LEAF: [u8; 2] = [0x82, 0x82];
    const D_INTR: [u8; 2] = [0x83, 0x83];

    fn shake256_32(input: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        shake256(input, &mut out);
        out
    }

    fn lmots_chain_step(
        tree_i: &[u8; 16],
        q_be: &[u8; 4],
        i: u16,
        j: u8,
        x: &[u8; 32],
    ) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(x);
        shake256_32(&buf)
    }

    fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
        let mut sum: u16 = 0;
        for &b in q_hash {
            sum = sum.wrapping_add(255u16.wrapping_sub(u16::from(b)));
        }
        let mut out = [0u8; LMOTS_P];
        out[0..32].copy_from_slice(q_hash);
        out[32..34].copy_from_slice(&sum.to_be_bytes());
        out
    }

    struct MiniH5Signer {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: Vec<[u8; 32]>,
    }

    impl MiniH5Signer {
        fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn new(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let max_leaves: u32 = 32;
            let mut nodes = vec![[0u8; 32]; 64];
            for q in 0..max_leaves {
                let q_be = q.to_be_bytes();
                let mut kc_in = Vec::with_capacity(22 + LMOTS_P * 32);
                kc_in.extend_from_slice(&tree_i);
                kc_in.extend_from_slice(&q_be);
                kc_in.extend_from_slice(&D_PBLC);
                for i in 0..LMOTS_P {
                    let mut tmp = Self::derive_secret(&seed, &tree_i, q, i as u16);
                    for j in 0..255u8 {
                        tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    kc_in.extend_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_in);
                let mut leaf_in = [0u8; 54];
                leaf_in[0..16].copy_from_slice(&tree_i);
                leaf_in[16..20].copy_from_slice(&(max_leaves + q).to_be_bytes());
                leaf_in[20..22].copy_from_slice(&D_LEAF);
                leaf_in[22..54].copy_from_slice(&kc);
                nodes[(max_leaves + q) as usize] = shake256_32(&leaf_in);
            }
            for r in (1..32usize).rev() {
                let mut intr_in = [0u8; 86];
                intr_in[0..16].copy_from_slice(&tree_i);
                intr_in[16..20].copy_from_slice(&(r as u32).to_be_bytes());
                intr_in[20..22].copy_from_slice(&D_INTR);
                intr_in[22..54].copy_from_slice(&nodes[2 * r]);
                intr_in[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr_in);
            }
            Self {
                tree_i,
                seed,
                nodes,
            }
        }

        fn dev_ci_default() -> Self {
            let mut tree_i = [0u8; 16];
            for (i, b) in tree_i.iter_mut().enumerate() {
                *b = ((i * 11 + 3) & 0xff) as u8;
            }
            let mut seed = [0u8; 32];
            for (i, b) in seed.iter_mut().enumerate() {
                *b = ((i * 17 + 5) & 0xff) as u8;
            }
            Self::new(tree_i, seed)
        }

        fn public_key(&self) -> LmsPublicKey {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            LmsPublicKey::from_bytes(&raw).expect("valid H5 LMS pubkey")
        }

        fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
            let q_be = q.to_be_bytes();
            let mut q_in = Vec::with_capacity(54 + msg.len());
            q_in.extend_from_slice(&self.tree_i);
            q_in.extend_from_slice(&q_be);
            q_in.extend_from_slice(&D_MESG);
            q_in.extend_from_slice(&c);
            q_in.extend_from_slice(msg);
            let q_hash = shake256_32(&q_in);
            let q_cksm = lmots_q_with_cksm(&q_hash);

            let mut sig_bytes = Vec::with_capacity(1292);
            sig_bytes.extend_from_slice(&q_be);
            sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            sig_bytes.extend_from_slice(&c);
            for (i, &a) in q_cksm.iter().enumerate() {
                let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                sig_bytes.extend_from_slice(&tmp);
            }
            sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_num = (32 + q) as usize;
            for _ in 0..LMS_TREE_HEIGHT {
                let sibling = if node_num % 2 == 1 {
                    node_num - 1
                } else {
                    node_num + 1
                };
                sig_bytes.extend_from_slice(&self.nodes[sibling]);
                node_num /= 2;
            }
            LmsSignature::from_bytes(&sig_bytes).expect("valid H5 LMS signature")
        }
    }

    /// Real Lean 4.35 code-bound fixture: every candidate's symbol is a fixture code variant with
    /// a theorem about exactly those bytes under the consumer's pinned definitions.
    struct MarketFixture {
        code: &'static CodeBindFixture,
        checkpoint: &'static BaseEnvCheckpoint,
        expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
        bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    }

    fn build_fixture() -> MarketFixture {
        let code = CodeBindFixture::get();
        let (expected_stmts, bindings) = code.x86_policy_maps(&[(
            NpkgCoreIsaProfile::X86_64Avx2.as_str(),
            "noble_superopt_fn",
        )]);
        MarketFixture {
            code,
            checkpoint: &code.checkpoint,
            expected_stmts,
            bindings,
        }
    }

    fn build_npkg_v3_candidate(
        fx: &MarketFixture,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        exec_text: &[u8],
        stack_bound: u32,
        target_root: &str,
        payload_tag: u8,
    ) -> (Vec<u8>, [u8; 32]) {
        build_npkg_v3_candidate_with_proof(
            fx,
            spec_id,
            contract_id,
            abi_id,
            exec_text,
            exec_text,
            stack_bound,
            target_root,
            payload_tag,
        )
    }

    fn build_bound_x86_64_elf64(exec_text: &[u8], ro_end: usize, payload_tag: u8) -> Vec<u8> {
        assert!(ro_end >= 4096 && ro_end % 4096 == 0);
        let mut buf = vec![0u8; ro_end + exec_text.len()];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
        buf[24..32].copy_from_slice(&(ro_end as u64).to_le_bytes()); // e_entry
        buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

        let p0 = 64usize;
        buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
        buf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
        buf[256..ro_end].fill(payload_tag);

        let p1 = p0 + 56;
        let clen = exec_text.len() as u64;
        buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        buf[p1 + 8..p1 + 16].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p1 + 16..p1 + 24].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p1 + 24..p1 + 32].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
        buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
        buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
        buf[ro_end..ro_end + exec_text.len()].copy_from_slice(exec_text);
        buf
    }

    /// Like [`build_npkg_v3_candidate`], but carries the proof built for `proof_code`, so a test
    /// can pair bytes with a theorem about other bytes.
    fn build_npkg_v3_candidate_with_proof(
        fx: &MarketFixture,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        exec_text: &[u8],
        proof_code: &[u8],
        stack_bound: u32,
        target_root: &str,
        payload_tag: u8,
    ) -> (Vec<u8>, [u8; 32]) {
        // Make payload > 8 KiB ELF64 bound to exact exec_text so Bao spans >= 3 4 KiB chunks.
        let payload = build_bound_x86_64_elf64(exec_text, 8192, payload_tag);
        let artifact_blake3 = *blake3::hash(&payload).as_bytes();
        let syms = [NpkgV3BuildSymbol {
            name: "noble_superopt_fn",
            exec_offset: 0,
            size_bytes: exec_text.len() as u32,
            stack_bound_bytes: stack_bound,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: *spec_id.as_bytes(),
            target_root,
            nld1_bytes: &fx.code.proof_for(proof_code).nld1,
        }];
        let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: *spec_id.as_bytes(),
            contract_id,
            abi_id,
            metadata_bytes: b"{}",
            exec_text_bytes: exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build npkg v3");
        (npkg, artifact_blake3)
    }

    fn make_contract(
        in_pred: &str,
        out_pred: &str,
        max_stack_bytes: u64,
        max_insn_bound: u64,
    ) -> RefinementCalleeContract {
        RefinementCalleeContract {
            param_types: vec![parse_canonical_refined_type(RefinePrimType::U64, in_pred).unwrap()],
            return_type: parse_canonical_refined_type(RefinePrimType::U64, out_pred).unwrap(),
            max_stack_bytes,
            max_insn_bound,
        }
    }

    #[test]
    fn superopt_market_end_to_end_admission_and_all_fail_closed_rejections() {
        let fx = build_fixture();
        let spec_id = FrozenSpecId::from_bytes([0x51; 32]);
        let contract_id = [0x62; 32];
        let abi_id = [0x73; 32];

        let mut store = SuperoptMarketStore::new();

        // 1. Baseline v1 submission over multi-chunk 4 KiB Bao stream
        let (v1_bytes, v1_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(64),
            128,
            X86_ROOT,
            0x01,
        );
        let v1_stream = encode_bao_stream(&v1_bytes).expect("encode v1 bao");
        assert!(v1_stream.chunk_count >= 3);

        let r1 = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 900,
                    peak_stack_bytes: 128,
                },
                fuel_bound: 300,
                callee_contract: make_contract("self <= 100", "self <= 50", 128, 300),
                expected_bao_root: v1_stream.root_hash,
                stream: &v1_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v1_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v1_artifact,
                },
            })
            .expect("v1 install");
        assert_eq!(r1.generation, 1);
        assert_eq!(r1.replayed_symbol_count, 1);

        // 2. Reject 1-bit Bao chunk-0 tamper IMMEDIATELY on packet #1!
        let (v2_bytes, v2_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            64,
            X86_ROOT,
            0x02,
        );
        let v2_stream = encode_bao_stream(&v2_bytes).expect("encode v2 bao");
        let mut tampered_stream = v2_stream.clone();
        tampered_stream.packets[0].data[7] ^= 0x01;
        let err_bao = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &tampered_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("1-bit Bao chunk-0 tamper must fail on packet #1");
        assert_eq!(err_bao.code, E_BAO_ROOT_MISMATCH);
        assert_eq!(err_bao.packets_processed_before_reject, 1);

        // 3. Reject a candidate whose statements the consumer did not supply (omitting the
        //    statements entirely does not compile).
        let err_unbound = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &BTreeMap::new(),
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("unbound candidate must be rejected");
        assert_eq!(err_unbound.code, E_NPKG_V3_UNBOUND_STATEMENT);

        // 3b. Reject a statement-only candidate (no code binding for its symbol): the theorem
        // need not mention the candidate's bytes (audit C1). Omitting the bindings entirely does
        // not compile.
        let err_statement_only = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &BTreeMap::new(),
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("statement-only candidate must be rejected");
        assert_eq!(err_statement_only.code, E_NPKG_V3_BINDING_REQUIRED);

        // 3c. Reject a candidate whose bytes differ from the bytes its proof is about.
        let honest_32 = x86_nop_padded(32);
        let mut swapped_32 = honest_32.clone();
        swapped_32[0] = 0xcc;
        let (swapped_bytes, swapped_artifact) = build_npkg_v3_candidate_with_proof(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &swapped_32,
            &honest_32,
            64,
            X86_ROOT,
            0x0a,
        );
        let swapped_stream = encode_bao_stream(&swapped_bytes).expect("encode swapped");
        let err_swapped = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: swapped_stream.root_hash,
                stream: &swapped_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(swapped_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: swapped_artifact,
                },
            })
            .expect_err("candidate with bytes other than the proved bytes must be rejected");
        assert_eq!(err_swapped.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

        // 4. Reject forged NLD1 theorem root
        let (forged_bytes, forged_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            64,
            "ForgedRootThm",
            0x03,
        );
        let forged_stream = encode_bao_stream(&forged_bytes).expect("encode forged");
        let err_forged = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: forged_stream.root_hash,
                stream: &forged_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(forged_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: forged_artifact,
                },
            })
            .expect_err("forged proof root must fail replay");
        assert_eq!(err_forged.code, E_NPKG_V3_REPLAY_FAILED);

        // 5. Reject DEV_CI_LMS_PUBKEY_BLAKE3 (both at v3_auth and market_auth)
        let dev_signer = MiniH5Signer::dev_ci_default();
        let dev_pk = dev_signer.public_key();
        let dev_sig = dev_signer.sign(0, [0x77; 32], b"dev-msg");
        let err_dev_v3 = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                    pubkey: &dev_pk,
                    signature: &dev_sig,
                    custody: ReleaseKeyCustodyProfile::ProductionRelease,
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &dev_pk,
                    signature: &dev_sig,
                },
            })
            .expect_err("dev key must fail closed");
        assert_eq!(err_dev_v3.code, E_RELEASE_DEV_KEY_FORBIDDEN);
        assert_eq!(err_dev_v3.code, E_MARKET_DEV_KEY_FORBIDDEN);

        // 6. Reject wrong spec_id candidate
        let wrong_spec = FrozenSpecId::from_bytes([0xee; 32]);
        let (wrong_bytes, wrong_artifact) = build_npkg_v3_candidate(
            &fx,
            wrong_spec,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            64,
            X86_ROOT,
            0x04,
        );
        let wrong_stream = encode_bao_stream(&wrong_bytes).expect("encode wrong spec");
        let err_wrong_spec = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: wrong_stream.root_hash,
                stream: &wrong_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: None,
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(wrong_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: wrong_artifact,
                },
            })
            .expect_err("wrong spec_id must fail closed");
        assert!(
            err_wrong_spec.code == E_MARKET_SPEC_ID_MISMATCH
                || err_wrong_spec.code == E_NPKG_V3_SPEC_ID_MISMATCH
        );

        // 7. Reject non-dominating / regressing candidate (slower latency 950 > 900)
        let err_regress = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 950,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("regressing candidate must be rejected");
        assert_eq!(err_regress.code, E_MARKET_NOT_STRICTLY_IMPROVING);

        // 8. Reject widened stack candidate
        let (wide_bytes, wide_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            256,
            X86_ROOT,
            0x05,
        );
        let wide_stream = encode_bao_stream(&wide_bytes).expect("encode wide");
        let err_wide = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 200,
                    peak_stack_bytes: 256,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 256, 150),
                expected_bao_root: wide_stream.root_hash,
                stream: &wide_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(wide_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: wide_artifact,
                },
            })
            .expect_err("widened stack must be rejected");
        assert_eq!(err_wide.code, E_MARKET_STACK_WIDENED);

        // 9. Reject forged/unrelated production LMS signature replay over v2
        let prod_signer = MiniH5Signer::new([0x21; 16], [0x43; 32]);
        let prod_pk = prod_signer.public_key();
        let unrelated_sig = prod_signer.sign(0, [0x99; 32], b"unrelated-signed-message");
        let err_replay = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &unrelated_sig,
                },
            })
            .expect_err("unrelated LMS signature replay must be rejected fail-closed");
        assert_eq!(err_replay.code, E_MARKET_AUTH_FAILED);

        // 10. Positive promotion: verified faster v2 promotes generation 1 -> 2 and serves over Bao!
        let r2 = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect("v2 promotion");
        assert_eq!(r2.generation, 2);
        assert_eq!(store.slot_generation(spec_id, TargetIsa::X86_64), Some(2));
        assert_eq!(store.rejected_submissions(), 10);
        assert_eq!(store.accepted_submissions(), 2);

        // Serve winner over verified 4 KiB Bao stream
        let (winner_cert, served_stream) = store
            .serve_winner_bao_stream(spec_id, TargetIsa::X86_64)
            .expect("serve winner");
        assert_eq!(winner_cert.latency_ns(), 300);
        assert_eq!(winner_cert.code_bytes(), 32);
        assert_eq!(served_stream.root_hash, v2_stream.root_hash);

        // Rollback 2 -> 3 (restoring v1 artifact), evicting unreferenced v2 blob, and serving v1
        let rb = store
            .rollback_slot(spec_id, TargetIsa::X86_64)
            .expect("rollback");
        assert_eq!(rb.restored_from_generation, 1);
        assert_eq!(rb.new_generation, 3);
        assert_eq!(store.cached_artifact_count(), 1);
        let (restored_cert, restored_stream) = store
            .serve_winner_bao_stream(spec_id, TargetIsa::X86_64)
            .expect("serve restored");
        assert_eq!(restored_cert.latency_ns(), 900);
        assert_eq!(restored_stream.root_hash, v1_stream.root_hash);
    }

    #[test]
    fn p1_cache_eviction_preserves_referenced_blobs_and_never_jams_across_rollbacks() {
        // with_caps(0, ..) must fail closed
        assert_eq!(
            SuperoptMarketStore::with_caps(0, 1, 2).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SuperoptMarketStore::with_caps(1, 0, 2).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SuperoptMarketStore::with_caps(1, 1, 0).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );

        let fx = build_fixture();
        let contract_id = [0x62; 32];
        let abi_id = [0x73; 32];
        let spec_a = FrozenSpecId::from_bytes([0xa1; 32]);
        let spec_b = FrozenSpecId::from_bytes([0xb2; 32]);

        // Part A: Tight cache cap (1 slot, 1 rollback history, max 2 cached blobs).
        // Repeated promotions + rollbacks MUST NEVER jam with E_SUPEROPT_CACHE_FULL!
        let mut tight = SuperoptMarketStore::with_caps(1, 1, 2).expect("tight caps");
        let (b1, a1) = build_npkg_v3_candidate(
            &fx,
            spec_a,
            contract_id,
            abi_id,
            &x86_nop_padded(64),
            128,
            X86_ROOT,
            0x10,
        );
        let s1 = encode_bao_stream(&b1).unwrap();
        tight
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_a,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::MinLatency,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 1000,
                    peak_stack_bytes: 128,
                },
                fuel_bound: 300,
                callee_contract: make_contract("self <= 100", "self <= 50", 128, 300),
                expected_bao_root: s1.root_hash,
                stream: &s1,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_a.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(a1),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_a,
                    expected_artifact_blake3: a1,
                },
            })
            .expect("install initial");
        assert_eq!(tight.cached_artifact_count(), 1);

        // Promote v2 -> v3 -> rollback -> promote v4 -> promote v5 -> rollback
        // Cache capacity is 2; must never hit E_SUPEROPT_CACHE_FULL!
        for (step, (lat, tag)) in [(800u64, 0x11u8), (600, 0x12), (400, 0x13), (200, 0x14)]
            .into_iter()
            .enumerate()
        {
            let (bytes, art) = build_npkg_v3_candidate(
                &fx,
                spec_a,
                contract_id,
                abi_id,
                &x86_nop_padded(64),
                128,
                X86_ROOT,
                tag,
            );
            let stream = encode_bao_stream(&bytes).unwrap();
            tight
                .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                    expected_spec_id: spec_a,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    objective: SelectionObjective::MinLatency,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: lat,
                        peak_stack_bytes: 128,
                    },
                    fuel_bound: 300,
                    callee_contract: make_contract("self <= 100", "self <= 50", 128, 300),
                    expected_bao_root: stream.root_hash,
                    stream: &stream,
                    v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                        expected_spec_id: Some(*spec_a.as_bytes()),
                        expected_exec_text_blake3: None,
                        expected_artifact_blake3: Some(art),
                    },
                    policy: NpkgV3AdmissionPolicy {
                        base_checkpoint: &fx.checkpoint,
                        expected_symbol_spec_ids: None,
                        expected_statements: &fx.expected_stmts,
                        symbol_bindings: &fx.bindings,
                        limits: KernelCheckLimits::default_nostd(),
                    },
                    market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_a,
                        expected_artifact_blake3: art,
                    },
                })
                .expect("tight-cap promote must not jam");
            assert!(tight.cached_artifact_count() <= 2);
            if step == 1 || step == 3 {
                tight
                    .rollback_slot(spec_a, TargetIsa::X86_64)
                    .expect("rollback must succeed and clean up unreferenced blob");
                assert_eq!(tight.cached_artifact_count(), 1);
                let _ = tight
                    .serve_winner_bao_stream(spec_a, TargetIsa::X86_64)
                    .expect("restored winner must still be cached and servable");
            }
        }

        // Part B: Shared artifact_blake3 across two slots MUST NOT be deleted when evicted from Slot A's history!
        let mut shared = SuperoptMarketStore::with_caps(2, 1, 4).expect("shared caps");
        // Both spec_a and spec_b build with identical payload bytes (same payload_tag + exec_text),
        // producing the same artifact_blake3 while targeting distinct spec_ids.
        let (sa_v1_bytes, shared_art) = build_npkg_v3_candidate(
            &fx,
            spec_a,
            contract_id,
            abi_id,
            &x86_nop_padded(64),
            128,
            X86_ROOT,
            0x77,
        );
        let (sb_v1_bytes, sb_art) = build_npkg_v3_candidate(
            &fx,
            spec_b,
            contract_id,
            abi_id,
            &x86_nop_padded(64),
            128,
            X86_ROOT,
            0x77,
        );
        assert_eq!(shared_art, sb_art);
        let sa_v1_stream = encode_bao_stream(&sa_v1_bytes).unwrap();
        let sb_v1_stream = encode_bao_stream(&sb_v1_bytes).unwrap();

        for (sid, st, art) in [
            (spec_a, &sa_v1_stream, shared_art),
            (spec_b, &sb_v1_stream, sb_art),
        ] {
            shared
                .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                    expected_spec_id: sid,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    objective: SelectionObjective::MinLatency,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 900,
                        peak_stack_bytes: 128,
                    },
                    fuel_bound: 300,
                    callee_contract: make_contract("self <= 100", "self <= 50", 128, 300),
                    expected_bao_root: st.root_hash,
                    stream: st,
                    v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                        expected_spec_id: Some(*sid.as_bytes()),
                        expected_exec_text_blake3: None,
                        expected_artifact_blake3: Some(art),
                    },
                    policy: NpkgV3AdmissionPolicy {
                        base_checkpoint: &fx.checkpoint,
                        expected_symbol_spec_ids: None,
                        expected_statements: &fx.expected_stmts,
                        symbol_bindings: &fx.bindings,
                        limits: KernelCheckLimits::default_nostd(),
                    },
                    market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: sid,
                        expected_artifact_blake3: art,
                    },
                })
                .expect("install shared");
        }

        // Promote spec_a twice so shared_art is evicted from spec_a's rollback history (cap=1).
        for (lat, tag) in [(500u64, 0x78u8), (200u64, 0x79u8)] {
            let (bytes, art) = build_npkg_v3_candidate(
                &fx,
                spec_a,
                contract_id,
                abi_id,
                &x86_nop_padded(64),
                128,
                X86_ROOT,
                tag,
            );
            let stream = encode_bao_stream(&bytes).unwrap();
            shared
                .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                    expected_spec_id: spec_a,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    objective: SelectionObjective::MinLatency,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: lat,
                        peak_stack_bytes: 128,
                    },
                    fuel_bound: 300,
                    callee_contract: make_contract("self <= 100", "self <= 50", 128, 300),
                    expected_bao_root: stream.root_hash,
                    stream: &stream,
                    v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                        expected_spec_id: Some(*spec_a.as_bytes()),
                        expected_exec_text_blake3: None,
                        expected_artifact_blake3: Some(art),
                    },
                    policy: NpkgV3AdmissionPolicy {
                        base_checkpoint: &fx.checkpoint,
                        expected_symbol_spec_ids: None,
                        expected_statements: &fx.expected_stmts,
                        symbol_bindings: &fx.bindings,
                        limits: KernelCheckLimits::default_nostd(),
                    },
                    market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_a,
                        expected_artifact_blake3: art,
                    },
                })
                .expect("promote spec_a");
        }

        // spec_b MUST STILL be able to serve shared_art (never evicted while still referenced!)
        let (sb_winner, _sb_served) = shared
            .serve_winner_bao_stream(spec_b, TargetIsa::X86_64)
            .expect("shared artifact must NOT be evicted while still referenced by spec_b");
        assert_eq!(sb_winner.artifact_blake3(), &shared_art);
    }
}
