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
    VerifiedPolicyRevocation,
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
use noble_verify_ext::vcgen_refine_pipeline::refinements::RefinementCalleeContract;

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
    verified_revocations: Vec<VerifiedPolicyRevocation>,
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
            verified_revocations: Vec::new(),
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
        let verified_rev = signed.verify_against_sealed(authority_pk).map_err(|e| SuperoptMarketError {
            kind: SuperoptMarketErrorKind::RevocationSigInvalid,
            code: E_REVOCATION_SIG_INVALID,
            message: format!("{e}"),
            packets_processed_before_reject: 0,
        })?;
        let payload = verified_rev.payload().clone();
        self.applied_revocations.push(payload.clone());
        self.verified_revocations.push(verified_rev);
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
            verified_revocations: Vec::new(),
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
            for rev in &self.verified_revocations {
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

