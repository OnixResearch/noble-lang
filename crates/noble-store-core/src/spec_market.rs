#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Zero-Trust Content-Addressed `spec_id` Superoptimization Market Core.
//!
//! Pillar #5 of Noble v2.0:
//! - Applications pin a [`FrozenSpecId`] (`[u8; 32]`), never a mutable package name or version tag.
//! - Permissionless superoptimizers compete for `(FrozenSpecId, TargetIsa)` slots by submitting
//!   `.npkg` v3 artifacts verified by live `#![no_std]` `NoStdLeanKernel` CIC replay.
//! - [`VerifiedCandidateCert`] has strictly PRIVATE fields, ZERO `Deserialize`, ZERO `Default`,
//!   and is minted SOLELY by [`admit_candidate`] after checking:
//!   1. Exact `spec_id`, `contract_id`, and `abi_id` constant-time binding,
//!   2. Non-dev SP 800-208 LMS/HSS authentication (rejecting `DEV_CI_LMS_PUBKEY_BLAKE3` with
//!      `E_RELEASE_DEV_KEY_FORBIDDEN`) or keyless pinned-spec proof-replay binding,
//!   3. `statement_bound == true` AND `nld1_replayed == true` derived strictly from a sealed
//!      [`VerifiedReplayEvidence`] constructed from [`NpkgV3SpecVerifiedView`],
//!   4. Monotonic non-widening subtype verification via [`VerifiedNstoUpgradeCert`]
//!      (`candidate.peak_stack_bytes <= incumbent.peak_stack_bytes`,
//!      `candidate.fuel_bound <= incumbent.fuel_bound`, contravariant inputs, covariant outputs).
//! - [`SpecMarketIndex`] enforces deterministic bounded-capacity Pareto / strict-improvement
//!   tournament selection (`MinLatency`, `MinCodeBytes`, `ParetoDominates`), strictly monotonic
//!   generations (`gen + 1`), and bounded rollback history.
//!
//! Security & TCB Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` wildcards.

use alloc::{
    collections::BTreeMap,
    format,
    string::String,
    vec::Vec,
};
use core::fmt;

use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    enforce_release_hss_key_custody, enforce_release_lms_key_custody, NpkgV3SpecVerifiedView,
    ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3, E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_core::pqc_lms::{
    ct_root_eq, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature,
    LmsPublicKey, LmsSignature,
};
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    RefinementCalleeContract, E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

use crate::core::{encode_hex_lower, Blake3Hex32, SpecId};
use crate::nsto_subtype_edges::VerifiedNstoUpgradeCert;

/// Domain separator for canonical `VerifiedCandidateCert` BLAKE3 commitment.
pub const SPEC_MARKET_CERT_DOMAIN: &str = "noble-spec-market-cert/v1";

/// Domain separator for canonical LMS/HSS candidate admission signing message.
///
/// Binds `spec_id`, `contract_id`, `abi_id`, `artifact_blake3`, `exec_text_blake3`,
/// `proof_table_blake3`, `target_isa`, verified `exec_text_len`/`code_bytes`,
/// `consumer_measured_latency_ns`, `peak_stack_bytes`, `fuel_bound`, and
/// `callee_contract_id` inside `admit_candidate` so signatures can never be replayed
/// across candidates or tampered metrics.
pub const SPEC_MARKET_CANDIDATE_SIG_DOMAIN: &str = "noble-spec-market-candidate-sig/v1";

/// Domain separator for `SpecMarketIndex` slot state digest.
pub const SPEC_MARKET_SLOT_DOMAIN: &str = "noble-spec-market-slot/v1";

/// Hard capacity cap on distinct `(FrozenSpecId, TargetIsa)` market slots (zero unbounded growth).
pub const MAX_MARKET_SLOTS: usize = 256;

/// Hard capacity cap on retained rollback history entries per slot (zero unbounded growth).
pub const MAX_ROLLBACK_HISTORY_PER_SLOT: usize = 16;

/// Fail-closed error codes emitted by the `spec_id` superoptimization market core.
pub const E_MARKET_INVALID_DIGEST: &str = "E_MARKET_INVALID_DIGEST";
pub const E_MARKET_SPEC_ID_MISMATCH: &str = "E_MARKET_SPEC_ID_MISMATCH";
pub const E_MARKET_CONTRACT_OR_ABI_MISMATCH: &str = "E_MARKET_CONTRACT_OR_ABI_MISMATCH";
pub const E_MARKET_STATEMENT_UNBOUND: &str = "E_MARKET_STATEMENT_UNBOUND";
pub const E_MARKET_NLD1_NOT_REPLAYED: &str = "E_MARKET_NLD1_NOT_REPLAYED";
pub const E_MARKET_AUTH_FAILED: &str = "E_MARKET_AUTH_FAILED";
pub const E_MARKET_DEV_KEY_FORBIDDEN: &str = E_RELEASE_DEV_KEY_FORBIDDEN;
pub const E_MARKET_STACK_BELOW_PROVEN: &str = "E_MARKET_STACK_BELOW_PROVEN";
pub const E_MARKET_CODE_BYTES_INVALID: &str = "E_MARKET_CODE_BYTES_INVALID";
pub const E_MARKET_CONTRACT_RESOURCE_MISMATCH: &str = "E_MARKET_CONTRACT_RESOURCE_MISMATCH";
pub const E_MARKET_STACK_WIDENED: &str = "E_MARKET_STACK_WIDENED";
pub const E_MARKET_FUEL_WIDENED: &str = "E_MARKET_FUEL_WIDENED";
pub const E_MARKET_SUBTYPE_VARIANCE_VIOLATION: &str = E_NSTO_SUBTYPE_VARIANCE_VIOLATION;
pub const E_MARKET_NOT_STRICTLY_IMPROVING: &str = "E_MARKET_NOT_STRICTLY_IMPROVING";
pub const E_MARKET_OBJECTIVE_MISMATCH: &str = "E_MARKET_OBJECTIVE_MISMATCH";
pub const E_MARKET_CAPACITY_EXCEEDED: &str = "E_MARKET_CAPACITY_EXCEEDED";
pub const E_MARKET_INVALID_CAPACITY: &str = "E_MARKET_INVALID_CAPACITY";
pub const E_MARKET_GENERATION_OVERFLOW: &str = "E_MARKET_GENERATION_OVERFLOW";
pub const E_MARKET_SLOT_NOT_FOUND: &str = "E_MARKET_SLOT_NOT_FOUND";
pub const E_MARKET_NO_ROLLBACK_HISTORY: &str = "E_MARKET_NO_ROLLBACK_HISTORY";
pub const E_MARKET_DUPLICATE_ARTIFACT: &str = "E_MARKET_DUPLICATE_ARTIFACT";
pub const E_MARKET_ISA_MISMATCH: &str = "E_MARKET_ISA_MISMATCH";

/// Closed machine-readable error kind for `spec_id` superoptimization market operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecMarketErrorKind {
    InvalidDigest,
    SpecIdMismatch,
    ContractOrAbiMismatch,
    StatementUnbound,
    Nld1NotReplayed,
    AuthFailed,
    DevKeyForbidden,
    StackBelowProven,
    CodeBytesInvalid,
    ContractResourceMismatch,
    StackWidened,
    FuelWidened,
    SubtypeVarianceViolation,
    NotStrictlyImproving,
    ObjectiveMismatch,
    CapacityExceeded,
    InvalidCapacity,
    GenerationOverflow,
    SlotNotFound,
    NoRollbackHistory,
    DuplicateArtifact,
    IsaMismatch,
}

impl SpecMarketErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::InvalidDigest => E_MARKET_INVALID_DIGEST,
            Self::SpecIdMismatch => E_MARKET_SPEC_ID_MISMATCH,
            Self::ContractOrAbiMismatch => E_MARKET_CONTRACT_OR_ABI_MISMATCH,
            Self::StatementUnbound => E_MARKET_STATEMENT_UNBOUND,
            Self::Nld1NotReplayed => E_MARKET_NLD1_NOT_REPLAYED,
            Self::AuthFailed => E_MARKET_AUTH_FAILED,
            Self::DevKeyForbidden => E_MARKET_DEV_KEY_FORBIDDEN,
            Self::StackBelowProven => E_MARKET_STACK_BELOW_PROVEN,
            Self::CodeBytesInvalid => E_MARKET_CODE_BYTES_INVALID,
            Self::ContractResourceMismatch => E_MARKET_CONTRACT_RESOURCE_MISMATCH,
            Self::StackWidened => E_MARKET_STACK_WIDENED,
            Self::FuelWidened => E_MARKET_FUEL_WIDENED,
            Self::SubtypeVarianceViolation => E_MARKET_SUBTYPE_VARIANCE_VIOLATION,
            Self::NotStrictlyImproving => E_MARKET_NOT_STRICTLY_IMPROVING,
            Self::ObjectiveMismatch => E_MARKET_OBJECTIVE_MISMATCH,
            Self::CapacityExceeded => E_MARKET_CAPACITY_EXCEEDED,
            Self::InvalidCapacity => E_MARKET_INVALID_CAPACITY,
            Self::GenerationOverflow => E_MARKET_GENERATION_OVERFLOW,
            Self::SlotNotFound => E_MARKET_SLOT_NOT_FOUND,
            Self::NoRollbackHistory => E_MARKET_NO_ROLLBACK_HISTORY,
            Self::DuplicateArtifact => E_MARKET_DUPLICATE_ARTIFACT,
            Self::IsaMismatch => E_MARKET_ISA_MISMATCH,
        }
    }
}

/// Structured fail-closed error returned by `spec_market` admission and tournament selection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecMarketError {
    pub kind: SpecMarketErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl SpecMarketError {
    pub fn new(kind: SpecMarketErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for SpecMarketError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for SpecMarketError {}

/// Immutable content-addressed Layer-1 specification identity (`spec_id`).
///
/// `FrozenSpecId` represents a frozen Dual-Spec Dossier identity that implementation agents
/// and permissionless superoptimizers may target but NEVER mutate.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FrozenSpecId([u8; 32]);

impl FrozenSpecId {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn from_spec_id(spec_id: &SpecId) -> Self {
        Self(*spec_id.as_digest().as_bytes())
    }

    pub fn parse_hex(s: &str) -> Result<Self, SpecMarketError> {
        let digest = Blake3Hex32::parse_hex(s).map_err(|e| {
            SpecMarketError::new(
                SpecMarketErrorKind::InvalidDigest,
                format!("invalid FrozenSpecId hex: {e}"),
            )
        })?;
        Ok(Self(*digest.as_bytes()))
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        encode_hex_lower(&self.0)
    }

    pub const fn to_spec_id(&self) -> SpecId {
        SpecId::from_digest(Blake3Hex32::from_bytes(self.0))
    }
}

impl fmt::Debug for FrozenSpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FrozenSpecId({})", self.to_hex())
    }
}

impl fmt::Display for FrozenSpecId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Closed hardware / execution target ISA enum for the `spec_id` superoptimization market.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetIsa {
    X86_64,
    Aarch64,
    Riscv64,
    Wasm32,
    Ecp5Rtl,
}

impl TargetIsa {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
            Self::Riscv64 => "riscv64",
            Self::Wasm32 => "wasm32",
            Self::Ecp5Rtl => "ecp5_rtl",
        }
    }

    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 2,
            Self::Riscv64 => 3,
            Self::Wasm32 => 4,
            Self::Ecp5Rtl => 5,
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "x86_64" | "x86_64_baseline" | "x86_64_avx2" | "x86_64_avx512" => Some(Self::X86_64),
            "aarch64" => Some(Self::Aarch64),
            "riscv64" | "riscv64_rv64gc" => Some(Self::Riscv64),
            "wasm32" => Some(Self::Wasm32),
            "ecp5_rtl" => Some(Self::Ecp5Rtl),
            _ => None,
        }
    }

    pub const fn from_npkg_isa_profile(profile: NpkgCoreIsaProfile) -> Self {
        match profile {
            NpkgCoreIsaProfile::X86_64Baseline
            | NpkgCoreIsaProfile::X86_64Avx2
            | NpkgCoreIsaProfile::X86_64Avx512Vl => Self::X86_64,
            NpkgCoreIsaProfile::Aarch64Neon => Self::Aarch64,
            NpkgCoreIsaProfile::Riscv64 => Self::Riscv64,
            NpkgCoreIsaProfile::Wasm32 => Self::Wasm32,
        }
    }
}

/// Consumer-measured (or LMS/HSS-signed benchmark) performance and stack resource bounds.
///
/// `code_bytes` is intentionally ABSENT from this input struct: [`admit_candidate`] binds
/// `code_bytes` directly from the verified `.npkg` v3 `exec_text_len` so an untrusted
/// submitter can NEVER self-report a smaller code size.
/// `consumer_measured_latency_ns` and `peak_stack_bytes` are cryptographically bound into
/// [`canonical_candidate_signing_message`] along with `fuel_bound` and `callee_contract`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConsumerMeasuredPerf {
    pub consumer_measured_latency_ns: u64,
    pub peak_stack_bytes: u32,
}

/// Verified deterministic performance and resource metrics attached to an admitted candidate.
///
/// - `consumer_measured_latency_ns`: explicitly labeled consumer-measured / signed-benchmark metric.
/// - `code_bytes`: derived strictly from verified `.npkg` v3 `exec_text_len` (never self-reported).
/// - `peak_stack_bytes`: checked `>= max_symbol_stack_bound`, matched to `callee_contract`, and
///   bound into the canonical LMS/HSS signing message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerfMetric {
    pub consumer_measured_latency_ns: u64,
    pub code_bytes: u32,
    pub peak_stack_bytes: u32,
}

/// Closed consumer objective function governing tournament winner promotion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectionObjective {
    /// Strictly lower consumer-measured latency (`candidate < incumbent`).
    MinLatency,
    /// Strictly smaller verified code footprint (`candidate.code_bytes < incumbent.code_bytes`).
    MinCodeBytes,
    /// Candidate is `<=` incumbent on EVERY dimension `(consumer_measured_latency_ns, code_bytes,
    /// peak_stack_bytes, fuel_bound)` and strictly `<` on at least one dimension.
    ParetoDominates,
}

impl SelectionObjective {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MinLatency => "min_latency",
            Self::MinCodeBytes => "min_code_bytes",
            Self::ParetoDominates => "pareto_dominates",
        }
    }

    pub const fn strictly_improves(
        self,
        candidate_perf: PerfMetric,
        candidate_fuel: u64,
        incumbent_perf: PerfMetric,
        incumbent_fuel: u64,
    ) -> bool {
        match self {
            Self::MinLatency => {
                candidate_perf.consumer_measured_latency_ns
                    < incumbent_perf.consumer_measured_latency_ns
            }
            Self::MinCodeBytes => candidate_perf.code_bytes < incumbent_perf.code_bytes,
            Self::ParetoDominates => {
                let no_regression = candidate_perf.consumer_measured_latency_ns
                    <= incumbent_perf.consumer_measured_latency_ns
                    && candidate_perf.code_bytes <= incumbent_perf.code_bytes
                    && candidate_perf.peak_stack_bytes <= incumbent_perf.peak_stack_bytes
                    && candidate_fuel <= incumbent_fuel;
                let strict_gain = candidate_perf.consumer_measured_latency_ns
                    < incumbent_perf.consumer_measured_latency_ns
                    || candidate_perf.code_bytes < incumbent_perf.code_bytes
                    || candidate_perf.peak_stack_bytes < incumbent_perf.peak_stack_bytes
                    || candidate_fuel < incumbent_fuel;
                no_regression && strict_gain
            }
        }
    }
}

/// Closed provenance tag recording which non-dev authentication path authorized a candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CandidateAuthKind {
    ProductionLmsSignature,
    ProductionHssSignature,
    PinnedSpecProofReplay,
}

impl CandidateAuthKind {
    pub const fn wire_byte(self) -> u8 {
        match self {
            Self::ProductionLmsSignature => 1,
            Self::ProductionHssSignature => 2,
            Self::PinnedSpecProofReplay => 3,
        }
    }
}

/// Closed authentication proof supplied to [`admit_candidate`].
///
/// Production LMS/HSS arms enforce `ReleaseKeyCustodyProfile::ProductionRelease`, rejecting
/// [`DEV_CI_LMS_PUBKEY_BLAKE3`] fail-closed with [`E_MARKET_DEV_KEY_FORBIDDEN`], and ALWAYS
/// verify the signature over the canonical message reconstructed internally by [`admit_candidate`]
/// via [`canonical_candidate_signing_message`] (NEVER an untrusted caller-supplied message!).
#[derive(Clone, Debug)]
pub enum CandidateAuthProof<'a> {
    /// Non-dev 1-level SP 800-208 LMS signature over the internally reconstructed canonical message.
    PinnedLmsSignature {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
    },
    /// Non-dev 2-level SP 800-208 HSS signature over the internally reconstructed canonical message.
    PinnedHssSignature {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
    },
    /// Keyless zero-trust mode pinned strictly to `(expected_spec_id, expected_artifact_blake3)`.
    PinnedSpecProofReplay {
        expected_spec_id: FrozenSpecId,
        expected_artifact_blake3: [u8; 32],
    },
}

/// Sealed, private-constructor replay witness extracted SOLELY from a live-replayed
/// [`NpkgV3SpecVerifiedView`].
///
/// Guarantees that `statement_bound` and `nld1_replayed` are NEVER self-reported booleans from
/// untrusted disk/wire JSON: they can ONLY come from [`noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_nld1`].
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedReplayEvidence {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    exec_text_len: u64,
    max_symbol_stack_bound: u32,
    replayed_symbol_count: usize,
    statement_bound: bool,
    nld1_replayed: bool,
    observed_isas: Vec<TargetIsa>,
}

impl VerifiedReplayEvidence {
    /// Extract a sealed replay witness directly from a live `#![no_std]` `NoStdLeanKernel`
    /// [`NpkgV3SpecVerifiedView`].
    pub fn from_npkg_v3_view(view: &NpkgV3SpecVerifiedView<'_>) -> Self {
        let s = view.structure();
        let mut max_stack = 0u32;
        let mut observed_isas = Vec::with_capacity(s.proof_entries().len());
        for entry in s.proof_entries() {
            if entry.stack_bound_bytes() > max_stack {
                max_stack = entry.stack_bound_bytes();
            }
            let isa = TargetIsa::from_npkg_isa_profile(entry.isa_profile());
            if !observed_isas.contains(&isa) {
                observed_isas.push(isa);
            }
        }
        Self {
            spec_id: FrozenSpecId::from_bytes(*s.spec_id()),
            contract_id: *s.contract_id(),
            abi_id: *s.abi_id(),
            artifact_blake3: *s.artifact_blake3(),
            exec_text_blake3: *s.exec_text_blake3(),
            proof_table_blake3: *s.proof_table_blake3(),
            exec_text_len: s.exec_text_len(),
            max_symbol_stack_bound: max_stack,
            replayed_symbol_count: view.replayed_symbol_count(),
            statement_bound: view.statement_bound(),
            nld1_replayed: view.live_replayed(),
            observed_isas,
        }
    }

    pub const fn spec_id(&self) -> FrozenSpecId {
        self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn proof_table_blake3(&self) -> &[u8; 32] {
        &self.proof_table_blake3
    }

    pub const fn exec_text_len(&self) -> u64 {
        self.exec_text_len
    }

    pub const fn max_symbol_stack_bound(&self) -> u32 {
        self.max_symbol_stack_bound
    }

    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    pub const fn nld1_replayed(&self) -> bool {
        self.nld1_replayed
    }

    pub fn observed_isas(&self) -> &[TargetIsa] {
        &self.observed_isas
    }
}

/// Complete admission request passed to [`admit_candidate`] or [`SpecMarketIndex::register_or_compete`].
#[derive(Clone, Debug)]
pub struct CandidateAdmissionInput<'a> {
    pub expected_spec_id: FrozenSpecId,
    pub expected_contract_id: [u8; 32],
    pub expected_abi_id: [u8; 32],
    pub target_isa: TargetIsa,
    pub consumer_perf: ConsumerMeasuredPerf,
    pub fuel_bound: u64,
    pub callee_contract: RefinementCalleeContract,
    pub replay_evidence: &'a VerifiedReplayEvidence,
    pub auth: CandidateAuthProof<'a>,
}

/// Sealed, private-constructor verified superoptimization market candidate certificate.
///
/// Constructible SOLELY by [`admit_candidate`]. Intentionally implements ZERO `Deserialize`
/// and ZERO `Default` to make unverified candidates unrepresentable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCandidateCert {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    proof_table_blake3: [u8; 32],
    target_isa: TargetIsa,
    perf: PerfMetric,
    fuel_bound: u64,
    statement_bound: bool,
    nld1_replayed: bool,
    replayed_symbol_count: usize,
    auth_kind: CandidateAuthKind,
    callee_contract: RefinementCalleeContract,
    upgrade_cert_blake3: Option<[u8; 32]>,
    cert_blake3: [u8; 32],
}

impl VerifiedCandidateCert {
    pub const fn spec_id(&self) -> FrozenSpecId {
        self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn proof_table_blake3(&self) -> &[u8; 32] {
        &self.proof_table_blake3
    }

    pub const fn target_isa(&self) -> TargetIsa {
        self.target_isa
    }

    pub const fn perf(&self) -> PerfMetric {
        self.perf
    }

    pub const fn consumer_measured_latency_ns(&self) -> u64 {
        self.perf.consumer_measured_latency_ns
    }

    pub const fn latency_ns(&self) -> u64 {
        self.perf.consumer_measured_latency_ns
    }

    pub const fn code_bytes(&self) -> u32 {
        self.perf.code_bytes
    }

    pub const fn peak_stack_bytes(&self) -> u32 {
        self.perf.peak_stack_bytes
    }

    pub const fn fuel_bound(&self) -> u64 {
        self.fuel_bound
    }

    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    pub const fn nld1_replayed(&self) -> bool {
        self.nld1_replayed
    }

    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    pub const fn auth_kind(&self) -> CandidateAuthKind {
        self.auth_kind
    }

    pub fn callee_contract(&self) -> &RefinementCalleeContract {
        &self.callee_contract
    }

    pub const fn upgrade_cert_blake3(&self) -> Option<[u8; 32]> {
        self.upgrade_cert_blake3
    }

    pub const fn cert_blake3(&self) -> &[u8; 32] {
        &self.cert_blake3
    }

    pub fn cert_blake3_hex(&self) -> String {
        encode_hex_lower(&self.cert_blake3)
    }
}

fn derive_verified_code_bytes(exec_text_len: u64) -> Result<u32, SpecMarketError> {
    if exec_text_len == 0 {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::CodeBytesInvalid,
            "verified .npkg v3 exec_text_len must be > 0",
        ));
    }
    u32::try_from(exec_text_len).map_err(|_| {
        SpecMarketError::new(
            SpecMarketErrorKind::CodeBytesInvalid,
            format!(
                "verified .npkg v3 exec_text_len ({exec_text_len}) exceeds u32::MAX ({})",
                u32::MAX
            ),
        )
    })
}

/// Explicit canonical fields hashed into [`canonical_candidate_signing_message_from_parts`].
#[derive(Clone, Copy, Debug)]
pub struct CanonicalCandidateSigningParts<'a> {
    pub spec_id: FrozenSpecId,
    pub contract_id: &'a [u8; 32],
    pub abi_id: &'a [u8; 32],
    pub artifact_blake3: &'a [u8; 32],
    pub exec_text_blake3: &'a [u8; 32],
    pub proof_table_blake3: &'a [u8; 32],
    pub exec_text_len: u64,
    pub target_isa: TargetIsa,
    pub perf: PerfMetric,
    pub fuel_bound: u64,
    pub callee_contract_id: &'a [u8; 32],
}

/// Deterministically construct the canonical domain-separated signing message over exact
/// candidate digests, target ISA, verified `exec_text_len` / `code_bytes`, consumer-measured
/// performance metrics, `fuel_bound`, and canonical `callee_contract_id`.
///
/// Used internally by [`admit_candidate`] when verifying [`CandidateAuthProof::PinnedLmsSignature`]
/// and [`CandidateAuthProof::PinnedHssSignature`] so no signature can ever be replayed across
/// unrelated messages, candidates, or altered metrics.
pub fn canonical_candidate_signing_message_from_parts(
    parts: CanonicalCandidateSigningParts<'_>,
) -> Vec<u8> {
    let CanonicalCandidateSigningParts {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        exec_text_len,
        target_isa,
        perf,
        fuel_bound,
        callee_contract_id,
    } = parts;
    let PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    } = perf;
    let mut msg = Vec::with_capacity(SPEC_MARKET_CANDIDATE_SIG_DOMAIN.len() + 1 + 32 * 7 + 1 + 32);
    msg.extend_from_slice(SPEC_MARKET_CANDIDATE_SIG_DOMAIN.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(spec_id.as_bytes());
    msg.extend_from_slice(contract_id);
    msg.extend_from_slice(abi_id);
    msg.extend_from_slice(artifact_blake3);
    msg.extend_from_slice(exec_text_blake3);
    msg.extend_from_slice(proof_table_blake3);
    msg.push(target_isa.wire_byte());
    msg.extend_from_slice(&exec_text_len.to_le_bytes());
    msg.extend_from_slice(&consumer_measured_latency_ns.to_le_bytes());
    msg.extend_from_slice(&code_bytes.to_le_bytes());
    msg.extend_from_slice(&peak_stack_bytes.to_le_bytes());
    msg.extend_from_slice(&fuel_bound.to_le_bytes());
    msg.extend_from_slice(callee_contract_id);
    msg
}

/// Deterministically reconstruct the exact canonical LMS/HSS signing message for a candidate
/// directly from its [`VerifiedReplayEvidence`], [`TargetIsa`], [`ConsumerMeasuredPerf`],
/// `fuel_bound`, and [`RefinementCalleeContract`].
pub fn canonical_candidate_signing_message(
    replay_evidence: &VerifiedReplayEvidence,
    target_isa: TargetIsa,
    consumer_perf: ConsumerMeasuredPerf,
    fuel_bound: u64,
    callee_contract: &RefinementCalleeContract,
) -> Result<Vec<u8>, SpecMarketError> {
    let VerifiedReplayEvidence {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        exec_text_blake3,
        proof_table_blake3,
        exec_text_len,
        max_symbol_stack_bound: _,
        replayed_symbol_count: _,
        statement_bound: _,
        nld1_replayed: _,
        observed_isas: _,
    } = replay_evidence;
    let code_bytes = derive_verified_code_bytes(*exec_text_len)?;
    let ConsumerMeasuredPerf {
        consumer_measured_latency_ns,
        peak_stack_bytes,
    } = consumer_perf;
    let perf = PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    };
    let callee_contract_id = callee_contract.canonical_contract_id().map_err(|e| {
        SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!("canonicalize callee_contract: {e}"),
        )
    })?;
    Ok(canonical_candidate_signing_message_from_parts(
        CanonicalCandidateSigningParts {
            spec_id: *spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            exec_text_blake3,
            proof_table_blake3,
            exec_text_len: *exec_text_len,
            target_isa,
            perf,
            fuel_bound,
            callee_contract_id: &callee_contract_id,
        },
    ))
}

fn compute_candidate_cert_blake3(
    spec_id: FrozenSpecId,
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    exec_text_blake3: &[u8; 32],
    proof_table_blake3: &[u8; 32],
    target_isa: TargetIsa,
    perf: PerfMetric,
    fuel_bound: u64,
    statement_bound: bool,
    nld1_replayed: bool,
    replayed_symbol_count: usize,
    auth_kind: CandidateAuthKind,
    callee_contract_id: &[u8; 32],
    upgrade_cert_blake3: Option<[u8; 32]>,
) -> [u8; 32] {
    let PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    } = perf;
    let mut hasher = blake3::Hasher::new();
    hasher.update(SPEC_MARKET_CERT_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(spec_id.as_bytes());
    hasher.update(contract_id);
    hasher.update(abi_id);
    hasher.update(artifact_blake3);
    hasher.update(exec_text_blake3);
    hasher.update(proof_table_blake3);
    hasher.update(&[target_isa.wire_byte()]);
    hasher.update(&consumer_measured_latency_ns.to_le_bytes());
    hasher.update(&code_bytes.to_le_bytes());
    hasher.update(&peak_stack_bytes.to_le_bytes());
    hasher.update(&fuel_bound.to_le_bytes());
    hasher.update(&[u8::from(statement_bound), u8::from(nld1_replayed)]);
    hasher.update(&(replayed_symbol_count as u64).to_le_bytes());
    hasher.update(&[auth_kind.wire_byte()]);
    hasher.update(callee_contract_id);
    match upgrade_cert_blake3 {
        Some(cert_id) => {
            hasher.update(&[1u8]);
            hasher.update(&cert_id);
        }
        None => {
            hasher.update(&[0u8]);
        }
    }
    *hasher.finalize().as_bytes()
}

/// Checks whether a raw 56-byte SP 800-208 LMS public key matches the forbidden CI dev key.
pub fn is_forbidden_dev_lms_pubkey(pubkey: &LmsPublicKey) -> bool {
    let digest = *blake3::hash(&pubkey.to_bytes()).as_bytes();
    ct_root_eq(&digest, &DEV_CI_LMS_PUBKEY_BLAKE3)
}

/// Sole constructor for [`VerifiedCandidateCert`].
///
/// Fail-closed admission enforces ALL invariants before minting a certificate:
/// 1. `statement_bound == true` AND `nld1_replayed == true` from [`VerifiedReplayEvidence`],
/// 2. Exact constant-time `spec_id`, `contract_id`, and `abi_id` equality,
/// 3. Target ISA consistency with replayed `.npkg` v3 proof entries (when present),
/// 4. Verified `code_bytes` derived strictly from `.npkg` v3 `exec_text_len` (never self-reported),
///    `peak_stack_bytes >= max_symbol_stack_bound`, and exact match against
///    `callee_contract.max_stack_bytes` / `callee_contract.max_insn_bound`,
/// 5. Non-dev LMS/HSS signature verification over the internally reconstructed canonical message
///    ([`canonical_candidate_signing_message_from_parts`], rejecting `DEV_CI_LMS_PUBKEY_BLAKE3`
///    with `E_RELEASE_DEV_KEY_FORBIDDEN` and rejecting any signature replay/metric forgery with
///    `E_MARKET_AUTH_FAILED`) or pinned-spec constant-time digest binding,
/// 6. When replacing an `incumbent`, strict monotonic non-widening subtype verification via
///    [`VerifiedNstoUpgradeCert::prove`] (`candidate.peak_stack_bytes <= incumbent.peak_stack_bytes`,
///    `candidate.fuel_bound <= incumbent.fuel_bound`, contravariant inputs, covariant outputs).
pub fn admit_candidate(
    incumbent: Option<&VerifiedCandidateCert>,
    input: CandidateAdmissionInput<'_>,
) -> Result<VerifiedCandidateCert, SpecMarketError> {
    let CandidateAdmissionInput {
        expected_spec_id,
        expected_contract_id,
        expected_abi_id,
        target_isa,
        consumer_perf,
        fuel_bound,
        callee_contract,
        replay_evidence,
        auth,
    } = input;

    let VerifiedReplayEvidence {
        spec_id: ev_spec_id,
        contract_id: ev_contract_id,
        abi_id: ev_abi_id,
        artifact_blake3: ev_artifact_blake3,
        exec_text_blake3: ev_exec_text_blake3,
        proof_table_blake3: ev_proof_table_blake3,
        exec_text_len: ev_exec_text_len,
        max_symbol_stack_bound: ev_max_symbol_stack_bound,
        replayed_symbol_count: ev_replayed_symbol_count,
        statement_bound: ev_statement_bound,
        nld1_replayed: ev_nld1_replayed,
        observed_isas: ev_observed_isas,
    } = replay_evidence;

    if !*ev_nld1_replayed {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::Nld1NotReplayed,
            "candidate refused: embedded NLD1 proof was not live-replayed by NoStdLeanKernel",
        ));
    }
    if !*ev_statement_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::StatementUnbound,
            "candidate refused: consumer-owned statement binding (statement_bound == true) is mandatory",
        ));
    }

    if !ct_root_eq(ev_spec_id.as_bytes(), expected_spec_id.as_bytes()) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::SpecIdMismatch,
            format!(
                "candidate spec_id {} != expected frozen spec_id {}",
                ev_spec_id.to_hex(),
                expected_spec_id.to_hex()
            ),
        ));
    }
    if !ct_root_eq(ev_contract_id, &expected_contract_id) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractOrAbiMismatch,
            format!(
                "candidate contract_id {} != expected {}",
                encode_hex_lower(ev_contract_id),
                encode_hex_lower(&expected_contract_id)
            ),
        ));
    }
    if !ct_root_eq(ev_abi_id, &expected_abi_id) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractOrAbiMismatch,
            format!(
                "candidate abi_id {} != expected {}",
                encode_hex_lower(ev_abi_id),
                encode_hex_lower(&expected_abi_id)
            ),
        ));
    }

    if !ev_observed_isas.is_empty() && !ev_observed_isas.contains(&target_isa) {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::IsaMismatch,
            format!(
                "candidate proof entries do not cover requested target ISA `{}`",
                target_isa.as_str()
            ),
        ));
    }

    // Bind `code_bytes` strictly from verified `.npkg` v3 `exec_text_len` (never self-reported!).
    let code_bytes = derive_verified_code_bytes(*ev_exec_text_len)?;
    let ConsumerMeasuredPerf {
        consumer_measured_latency_ns,
        peak_stack_bytes,
    } = consumer_perf;
    let perf = PerfMetric {
        consumer_measured_latency_ns,
        code_bytes,
        peak_stack_bytes,
    };

    if peak_stack_bytes < *ev_max_symbol_stack_bound {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::StackBelowProven,
            format!(
                "candidate claimed peak_stack_bytes ({peak_stack_bytes}) < proven symbol stack bound ({ev_max_symbol_stack_bound})"
            ),
        ));
    }
    if callee_contract.max_stack_bytes != peak_stack_bytes as u64
        || callee_contract.max_insn_bound != fuel_bound
    {
        return Err(SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!(
                "callee_contract bounds (stack={}, insn={}) must match candidate metrics (peak_stack_bytes={}, fuel_bound={})",
                callee_contract.max_stack_bytes,
                callee_contract.max_insn_bound,
                peak_stack_bytes,
                fuel_bound
            ),
        ));
    }

    let callee_contract_id = callee_contract.canonical_contract_id().map_err(|e| {
        SpecMarketError::new(
            SpecMarketErrorKind::ContractResourceMismatch,
            format!("canonicalize callee_contract: {e}"),
        )
    })?;

    // Reconstruct the canonical domain-separated signing message strictly inside `admit_candidate`
    // from verified digests, ISA, verified `code_bytes`, consumer-measured latency, stack bound,
    // `fuel_bound`, and `callee_contract_id`. Never trust an arbitrary caller-supplied message!
    let canonical_signing_message = canonical_candidate_signing_message_from_parts(
        CanonicalCandidateSigningParts {
            spec_id: *ev_spec_id,
            contract_id: ev_contract_id,
            abi_id: ev_abi_id,
            artifact_blake3: ev_artifact_blake3,
            exec_text_blake3: ev_exec_text_blake3,
            proof_table_blake3: ev_proof_table_blake3,
            exec_text_len: *ev_exec_text_len,
            target_isa,
            perf,
            fuel_bound,
            callee_contract_id: &callee_contract_id,
        },
    );

    let auth_kind = match auth {
        CandidateAuthProof::PinnedLmsSignature { pubkey, signature } => {
            enforce_release_lms_key_custody(pubkey, ReleaseKeyCustodyProfile::ProductionRelease)
                .map_err(|e| {
                    SpecMarketError::new(SpecMarketErrorKind::DevKeyForbidden, e.message)
                })?;
            verify_lms_signature(pubkey, signature, &canonical_signing_message).map_err(|e| {
                SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    format!("LMS signature verification over canonical candidate message failed: {e}"),
                )
            })?;
            CandidateAuthKind::ProductionLmsSignature
        }
        CandidateAuthProof::PinnedHssSignature { pubkey, signature } => {
            enforce_release_hss_key_custody(pubkey, ReleaseKeyCustodyProfile::ProductionRelease)
                .map_err(|e| {
                    SpecMarketError::new(SpecMarketErrorKind::DevKeyForbidden, e.message)
                })?;
            verify_hss_signature(pubkey, &canonical_signing_message, signature).map_err(|e| {
                SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    format!("HSS signature verification over canonical candidate message failed: {e}"),
                )
            })?;
            CandidateAuthKind::ProductionHssSignature
        }
        CandidateAuthProof::PinnedSpecProofReplay {
            expected_spec_id: pinned_spec,
            expected_artifact_blake3: pinned_artifact,
        } => {
            if !ct_root_eq(pinned_spec.as_bytes(), ev_spec_id.as_bytes()) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::SpecIdMismatch,
                    "pinned-spec auth expected_spec_id mismatch",
                ));
            }
            if !ct_root_eq(&pinned_artifact, ev_artifact_blake3) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::AuthFailed,
                    "pinned-spec auth expected_artifact_blake3 mismatch",
                ));
            }
            CandidateAuthKind::PinnedSpecProofReplay
        }
    };

    let upgrade_cert_blake3 = match incumbent {
        Some(inc) => {
            if !ct_root_eq(inc.spec_id().as_bytes(), ev_spec_id.as_bytes()) {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::SpecIdMismatch,
                    "candidate spec_id disagrees with incumbent spec_id",
                ));
            }
            if inc.target_isa() != target_isa {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::IsaMismatch,
                    format!(
                        "candidate ISA `{}` != incumbent ISA `{}`",
                        target_isa.as_str(),
                        inc.target_isa().as_str()
                    ),
                ));
            }
            if peak_stack_bytes > inc.peak_stack_bytes() {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::StackWidened,
                    format!(
                        "monotonic stack bound violated: candidate peak_stack_bytes ({peak_stack_bytes}) > incumbent ({})",
                        inc.peak_stack_bytes()
                    ),
                ));
            }
            if fuel_bound > inc.fuel_bound() {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::FuelWidened,
                    format!(
                        "monotonic fuel bound violated: candidate fuel_bound ({fuel_bound}) > incumbent ({})",
                        inc.fuel_bound()
                    ),
                ));
            }
            let upgrade_cert =
                VerifiedNstoUpgradeCert::prove(inc.callee_contract(), &callee_contract).map_err(
                    |e| {
                        SpecMarketError::new(
                            SpecMarketErrorKind::SubtypeVarianceViolation,
                            format!("monotonic non-widening subtype upgrade check failed: {e}"),
                        )
                    },
                )?;
            Some(upgrade_cert.certificate_blake3())
        }
        None => None,
    };

    let cert_blake3 = compute_candidate_cert_blake3(
        *ev_spec_id,
        ev_contract_id,
        ev_abi_id,
        ev_artifact_blake3,
        ev_exec_text_blake3,
        ev_proof_table_blake3,
        target_isa,
        perf,
        fuel_bound,
        *ev_statement_bound,
        *ev_nld1_replayed,
        *ev_replayed_symbol_count,
        auth_kind,
        &callee_contract_id,
        upgrade_cert_blake3,
    );

    Ok(VerifiedCandidateCert {
        spec_id: *ev_spec_id,
        contract_id: *ev_contract_id,
        abi_id: *ev_abi_id,
        artifact_blake3: *ev_artifact_blake3,
        exec_text_blake3: *ev_exec_text_blake3,
        proof_table_blake3: *ev_proof_table_blake3,
        target_isa,
        perf,
        fuel_bound,
        statement_bound: *ev_statement_bound,
        nld1_replayed: *ev_nld1_replayed,
        replayed_symbol_count: *ev_replayed_symbol_count,
        auth_kind,
        callee_contract,
        upgrade_cert_blake3,
        cert_blake3,
    })
}

/// Content-addressed key for a market slot: `(FrozenSpecId, TargetIsa)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MarketSlotKey {
    pub spec_id: FrozenSpecId,
    pub target_isa: TargetIsa,
}

impl MarketSlotKey {
    pub const fn new(spec_id: FrozenSpecId, target_isa: TargetIsa) -> Self {
        Self {
            spec_id,
            target_isa,
        }
    }
}

/// Bounded rollback history entry retained when a strictly better candidate wins a slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HistoricalWinner {
    pub generation: u64,
    pub cert: VerifiedCandidateCert,
}

/// Outcome returned when a candidate is admitted into [`SpecMarketIndex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MarketTournamentOutcome {
    InstalledInitial {
        key: MarketSlotKey,
        generation: u64,
        cert_blake3: [u8; 32],
        artifact_blake3: [u8; 32],
    },
    Promoted {
        key: MarketSlotKey,
        old_generation: u64,
        new_generation: u64,
        old_cert_blake3: [u8; 32],
        new_cert_blake3: [u8; 32],
        new_artifact_blake3: [u8; 32],
        upgrade_cert_blake3: [u8; 32],
        evicted_oldest_artifact_blake3: Option<[u8; 32]>,
    },
}

/// Receipt emitted on a bounded atomic rollback inside [`SpecMarketIndex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MarketRollbackReceipt {
    pub key: MarketSlotKey,
    pub previous_generation: u64,
    pub restored_from_generation: u64,
    pub new_generation: u64,
    pub rolled_back_artifact_blake3: [u8; 32],
    pub restored_cert_blake3: [u8; 32],
    pub restored_artifact_blake3: [u8; 32],
}

#[derive(Clone, Debug)]
struct MarketSlotEntry {
    objective: SelectionObjective,
    generation: u64,
    winner: VerifiedCandidateCert,
    history: Vec<HistoricalWinner>,
    rejected_count: u64,
}

/// Deterministic bounded-capacity Pareto / Strict-Improvement Superoptimization Market Index.
///
/// Tracks winning [`VerifiedCandidateCert`]s keyed strictly by `(FrozenSpecId, TargetIsa)` with:
/// - Hard capacity bounds (`MAX_MARKET_SLOTS = 256`, `MAX_ROLLBACK_HISTORY_PER_SLOT = 16`),
/// - Strict generation monotonicity (`gen + 1`, overflow fail-closed),
/// - Monotonic non-widening subtype checks via `nsto_subtype_edges`,
/// - Full rollback history of prior verified winners.
#[derive(Clone, Debug)]
pub struct SpecMarketIndex {
    slots: BTreeMap<MarketSlotKey, MarketSlotEntry>,
    max_slots: usize,
    max_rollback_history: usize,
}

impl Default for SpecMarketIndex {
    fn default() -> Self {
        Self::new()
    }
}

impl SpecMarketIndex {
    pub fn new() -> Self {
        Self {
            slots: BTreeMap::new(),
            max_slots: MAX_MARKET_SLOTS,
            max_rollback_history: MAX_ROLLBACK_HISTORY_PER_SLOT,
        }
    }

    /// Construct a bounded market index with explicit tighter capacity caps.
    ///
    /// Fails closed with [`E_MARKET_INVALID_CAPACITY`] if `max_slots` or `max_rollback_history`
    /// is `0` or exceeds the global hard maxima (`MAX_MARKET_SLOTS` / `MAX_ROLLBACK_HISTORY_PER_SLOT`)
    /// — never silently widening `0` to global maxima!
    pub fn with_caps(
        max_slots: usize,
        max_rollback_history: usize,
    ) -> Result<Self, SpecMarketError> {
        if max_slots == 0 || max_slots > MAX_MARKET_SLOTS {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::InvalidCapacity,
                format!(
                    "max_slots ({max_slots}) must be in 1..={MAX_MARKET_SLOTS}"
                ),
            ));
        }
        if max_rollback_history == 0 || max_rollback_history > MAX_ROLLBACK_HISTORY_PER_SLOT {
            return Err(SpecMarketError::new(
                SpecMarketErrorKind::InvalidCapacity,
                format!(
                    "max_rollback_history ({max_rollback_history}) must be in 1..={MAX_ROLLBACK_HISTORY_PER_SLOT}"
                ),
            ));
        }
        Ok(Self {
            slots: BTreeMap::new(),
            max_slots,
            max_rollback_history,
        })
    }

    pub const fn max_slots(&self) -> usize {
        self.max_slots
    }

    pub const fn max_rollback_history(&self) -> usize {
        self.max_rollback_history
    }

    /// Returns the total number of live references to `artifact_blake3` across ALL slots'
    /// active winners and bounded rollback history entries.
    pub fn artifact_reference_count(&self, artifact_blake3: &[u8; 32]) -> usize {
        let mut count = 0usize;
        for entry in self.slots.values() {
            if ct_root_eq(entry.winner.artifact_blake3(), artifact_blake3) {
                count = count.saturating_add(1);
            }
            for hist in &entry.history {
                if ct_root_eq(hist.cert.artifact_blake3(), artifact_blake3) {
                    count = count.saturating_add(1);
                }
            }
        }
        count
    }

    /// Returns `true` if `artifact_blake3` is currently referenced as the active winner
    /// OR in the rollback history of ANY slot.
    pub fn is_artifact_referenced(&self, artifact_blake3: &[u8; 32]) -> bool {
        self.artifact_reference_count(artifact_blake3) > 0
    }

    /// If promoting a new winner for `(spec_id, target_isa)` would evict the oldest entry from
    /// that slot's bounded rollback history, returns that oldest entry's `artifact_blake3`.
    pub fn slot_oldest_eviction_candidate(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<[u8; 32]> {
        let entry = self.slots.get(&MarketSlotKey::new(spec_id, target_isa))?;
        if entry.history.len() >= self.max_rollback_history {
            entry.history.first().map(|h| *h.cert.artifact_blake3())
        } else {
            None
        }
    }

    pub fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub fn winner(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<&VerifiedCandidateCert> {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| &entry.winner)
    }

    pub fn slot_generation(&self, spec_id: FrozenSpecId, target_isa: TargetIsa) -> Option<u64> {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.generation)
    }

    pub fn slot_objective(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<SelectionObjective> {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.objective)
    }

    pub fn rollback_depth(&self, spec_id: FrozenSpecId, target_isa: TargetIsa) -> usize {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.history.len())
            .unwrap_or(0)
    }

    pub fn rejected_count(&self, spec_id: FrozenSpecId, target_isa: TargetIsa) -> u64 {
        self.slots
            .get(&MarketSlotKey::new(spec_id, target_isa))
            .map(|entry| entry.rejected_count)
            .unwrap_or(0)
    }

    /// Compute a canonical domain-separated BLAKE3 digest of a slot's active winner + generation.
    pub fn slot_state_blake3(
        &self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Option<[u8; 32]> {
        let entry = self.slots.get(&MarketSlotKey::new(spec_id, target_isa))?;
        let mut h = blake3::Hasher::new();
        h.update(SPEC_MARKET_SLOT_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(spec_id.as_bytes());
        h.update(&[target_isa.wire_byte()]);
        h.update(&entry.generation.to_le_bytes());
        h.update(entry.winner.cert_blake3());
        h.update(&(entry.history.len() as u64).to_le_bytes());
        Some(*h.finalize().as_bytes())
    }

    /// Admit an initial winner for `(FrozenSpecId, TargetIsa)` at generation `1`, OR run a
    /// strict-improvement tournament against the current incumbent and promote to `gen + 1`.
    pub fn register_or_compete(
        &mut self,
        objective: SelectionObjective,
        input: CandidateAdmissionInput<'_>,
    ) -> Result<MarketTournamentOutcome, SpecMarketError> {
        let key = MarketSlotKey::new(input.expected_spec_id, input.target_isa);

        if let Some(existing) = self.slots.get_mut(&key) {
            if existing.objective != objective {
                existing.rejected_count = existing.rejected_count.saturating_add(1);
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::ObjectiveMismatch,
                    format!(
                        "slot objective `{}` cannot be overridden by `{}`",
                        existing.objective.as_str(),
                        objective.as_str()
                    ),
                ));
            }
            let candidate_cert = match admit_candidate(Some(&existing.winner), input) {
                Ok(cert) => cert,
                Err(err) => {
                    existing.rejected_count = existing.rejected_count.saturating_add(1);
                    return Err(err);
                }
            };

            if ct_root_eq(
                existing.winner.artifact_blake3(),
                candidate_cert.artifact_blake3(),
            ) && ct_root_eq(
                existing.winner.exec_text_blake3(),
                candidate_cert.exec_text_blake3(),
            ) {
                existing.rejected_count = existing.rejected_count.saturating_add(1);
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::DuplicateArtifact,
                    "candidate artifact_blake3 and exec_text_blake3 are identical to current incumbent",
                ));
            }

            if !existing.objective.strictly_improves(
                candidate_cert.perf(),
                candidate_cert.fuel_bound(),
                existing.winner.perf(),
                existing.winner.fuel_bound(),
            ) {
                existing.rejected_count = existing.rejected_count.saturating_add(1);
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::NotStrictlyImproving,
                    format!(
                        "candidate does not strictly improve incumbent under `{}` (cand={:?}/fuel={} vs inc={:?}/fuel={})",
                        existing.objective.as_str(),
                        candidate_cert.perf(),
                        candidate_cert.fuel_bound(),
                        existing.winner.perf(),
                        existing.winner.fuel_bound()
                    ),
                ));
            }

            let old_generation = existing.generation;
            let new_generation = old_generation.checked_add(1).ok_or_else(|| {
                SpecMarketError::new(
                    SpecMarketErrorKind::GenerationOverflow,
                    "slot generation overflow",
                )
            })?;

            let upgrade_cert_blake3 = candidate_cert.upgrade_cert_blake3().ok_or_else(|| {
                SpecMarketError::new(
                    SpecMarketErrorKind::SubtypeVarianceViolation,
                    "missing upgrade_cert_blake3 on incumbent replacement",
                )
            })?;

            let old_cert_blake3 = *existing.winner.cert_blake3();
            let new_cert_blake3 = *candidate_cert.cert_blake3();
            let new_artifact_blake3 = *candidate_cert.artifact_blake3();

            let mut evicted_oldest_artifact_blake3 = None;
            if existing.history.len() >= self.max_rollback_history {
                let evicted = existing.history.remove(0);
                evicted_oldest_artifact_blake3 = Some(*evicted.cert.artifact_blake3());
            }
            let prev_winner = core::mem::replace(&mut existing.winner, candidate_cert);
            existing.history.push(HistoricalWinner {
                generation: old_generation,
                cert: prev_winner,
            });
            existing.generation = new_generation;

            Ok(MarketTournamentOutcome::Promoted {
                key,
                old_generation,
                new_generation,
                old_cert_blake3,
                new_cert_blake3,
                new_artifact_blake3,
                upgrade_cert_blake3,
                evicted_oldest_artifact_blake3,
            })
        } else {
            if self.slots.len() >= self.max_slots {
                return Err(SpecMarketError::new(
                    SpecMarketErrorKind::CapacityExceeded,
                    format!(
                        "SpecMarketIndex reached hard capacity cap of {} slots",
                        self.max_slots
                    ),
                ));
            }
            let initial_cert = admit_candidate(None, input)?;
            let cert_blake3 = *initial_cert.cert_blake3();
            let artifact_blake3 = *initial_cert.artifact_blake3();
            self.slots.insert(
                key,
                MarketSlotEntry {
                    objective,
                    generation: 1,
                    winner: initial_cert,
                    history: Vec::new(),
                    rejected_count: 0,
                },
            );
            Ok(MarketTournamentOutcome::InstalledInitial {
                key,
                generation: 1,
                cert_blake3,
                artifact_blake3,
            })
        }
    }

    /// Atomically roll back a slot to the most recent prior verified winner in bounded history,
    /// preserving strict generation monotonicity (`gen + 1`).
    pub fn rollback(
        &mut self,
        spec_id: FrozenSpecId,
        target_isa: TargetIsa,
    ) -> Result<MarketRollbackReceipt, SpecMarketError> {
        let key = MarketSlotKey::new(spec_id, target_isa);
        let entry = self.slots.get_mut(&key).ok_or_else(|| {
            SpecMarketError::new(
                SpecMarketErrorKind::SlotNotFound,
                format!(
                    "no market slot registered for ({}, {})",
                    spec_id.to_hex(),
                    target_isa.as_str()
                ),
            )
        })?;
        let prior = entry.history.pop().ok_or_else(|| {
            SpecMarketError::new(
                SpecMarketErrorKind::NoRollbackHistory,
                "cannot rollback slot: rollback history is empty",
            )
        })?;
        let previous_generation = entry.generation;
        let new_generation = previous_generation.checked_add(1).ok_or_else(|| {
            SpecMarketError::new(
                SpecMarketErrorKind::GenerationOverflow,
                "slot generation overflow during rollback",
            )
        })?;
        let restored_cert_blake3 = *prior.cert.cert_blake3();
        let restored_artifact_blake3 = *prior.cert.artifact_blake3();
        let rolled_back_artifact_blake3 = *entry.winner.artifact_blake3();
        entry.winner = prior.cert;
        entry.generation = new_generation;
        Ok(MarketRollbackReceipt {
            key,
            previous_generation,
            restored_from_generation: prior.generation,
            new_generation,
            rolled_back_artifact_blake3,
            restored_cert_blake3,
            restored_artifact_blake3,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{
        boxed::Box,
        collections::BTreeSet,
        string::ToString,
        vec,
    };
    use noble_verify_core::npkg_core::{NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, verify_npkg_v3_and_replay_nld1, NpkgV3Auth, NpkgV3BuildInputs,
        NpkgV3BuildSymbol, NpkgV3ReplayPolicy,
    };
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::pqc_lms::{
        shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
        LMS_TREE_HEIGHT,
    };
    use noble_verify_core::vcgen_refine_pipeline::refinements::RefinePrimType;
    use noble_verify_core::{
        checkpoint_base_env, encode_delta_from_text_export, BaseCheckpointRoots, BaseEnvCheckpoint,
        KernelCheckLimits,
    };

    use crate::nsto_subtype_edges::parse_canonical_refined_type;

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

    struct TestFixture {
        checkpoint: BaseEnvCheckpoint,
        nld1: Vec<u8>,
        expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
    }

    fn build_test_fixture() -> TestFixture {
        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
            "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
        );
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint");
        let base_decls: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
        let full = format!(
            "{base_ndjson}{{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"MarketThm\"}}}}\n\
             {{\"ie\":7,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":4,\"value\":7}}}}\n"
        );
        let nld1 = encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
            .expect("nld1");
        let expected_stmt_ast = OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::Sort(0)),
            body: Box::new(OptionBNoStdExprAst::ForallE {
                ty: Box::new(OptionBNoStdExprAst::BVar(0)),
                body: Box::new(OptionBNoStdExprAst::BVar(1)),
            }),
        };
        let mut expected_stmts = BTreeMap::new();
        expected_stmts.insert(
            (
                NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
                "noble_market_kernel".to_string(),
            ),
            expected_stmt_ast,
        );
        TestFixture {
            checkpoint,
            nld1,
            expected_stmts,
        }
    }

    fn make_replayed_evidence(
        fx: &TestFixture,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        exec_text: &[u8],
        stack_bound: u32,
        bind_statements: bool,
    ) -> (Vec<u8>, VerifiedReplayEvidence) {
        let mut payload = vec![0u8; 64];
        let exec_digest = *blake3::hash(exec_text).as_bytes();
        payload[0..32].copy_from_slice(&exec_digest);
        payload[32..36].copy_from_slice(&stack_bound.to_le_bytes());
        let syms = [NpkgV3BuildSymbol {
            name: "noble_market_kernel",
            exec_offset: 0,
            size_bytes: exec_text.len() as u32,
            stack_bound_bytes: stack_bound,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: *spec_id.as_bytes(),
            target_root: "MarketThm",
            nld1_bytes: &fx.nld1,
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
        let policy = NpkgV3ReplayPolicy {
            base_checkpoint: &fx.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: if bind_statements {
                Some(&fx.expected_stmts)
            } else {
                None
            },
            limits: KernelCheckLimits::default_nostd(),
        };
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*spec_id.as_bytes()),
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };
        let view = verify_npkg_v3_and_replay_nld1(&npkg, &auth, &policy).expect("replay v3");
        let evidence = VerifiedReplayEvidence::from_npkg_v3_view(&view);
        (npkg, evidence)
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
    fn market_tournament_enforces_subtype_monotonicity_pareto_and_rollback() {
        let fx = build_test_fixture();
        let spec_id = FrozenSpecId::from_bytes([0x42; 32]);
        let contract_id = [0x24; 32];
        let abi_id = [0x99; 32];

        let mut market = SpecMarketIndex::new();

        // v1 baseline: latency 500ns, verified code 64B, stack 128B, fuel 200
        let (_npkg1, ev1) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0x90; 64], 128, true);
        let c1 = make_contract("self <= 100", "self <= 50", 128, 200);
        let out1 = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 500,
                        peak_stack_bytes: 128,
                    },
                    fuel_bound: 200,
                    callee_contract: c1,
                    replay_evidence: &ev1,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev1.artifact_blake3(),
                    },
                },
            )
            .expect("v1 install");
        assert!(matches!(
            out1,
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation: 1,
                cert_blake3: _,
                artifact_blake3: _,
            }
        ));
        assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(1));
        assert_eq!(market.winner(spec_id, TargetIsa::X86_64).unwrap().code_bytes(), 64);

        // Negative: unbound statement (`expected_statements: None`) MUST fail closed
        let (_npkg_unbound, ev_unbound) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0xc3; 32], 64, false);
        let c_fast = make_contract("self <= 200", "self <= 40", 64, 150);
        let err_unbound = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 200,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 150,
                    callee_contract: c_fast.clone(),
                    replay_evidence: &ev_unbound,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_unbound.artifact_blake3(),
                    },
                },
            )
            .expect_err("unbound replay must be rejected");
        assert_eq!(err_unbound.code, E_MARKET_STATEMENT_UNBOUND);
        assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(1));

        // Negative: widened peak_stack_bytes (256 > 128) rejected fail-closed
        let (_npkg_wide_stack, ev_wide_stack) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0xc3; 48], 256, true);
        let c_wide_stack = make_contract("self <= 200", "self <= 40", 256, 150);
        let err_stack = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 100,
                        peak_stack_bytes: 256,
                    },
                    fuel_bound: 150,
                    callee_contract: c_wide_stack,
                    replay_evidence: &ev_wide_stack,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_wide_stack.artifact_blake3(),
                    },
                },
            )
            .expect_err("widened stack must be rejected");
        assert_eq!(err_stack.code, E_MARKET_STACK_WIDENED);

        // Negative: widened fuel_bound (250 > 200) rejected fail-closed
        let (_npkg_wide_fuel, ev_wide_fuel) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0xc3; 40], 64, true);
        let c_wide_fuel = make_contract("self <= 200", "self <= 40", 64, 250);
        let err_fuel = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 100,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 250,
                    callee_contract: c_wide_fuel,
                    replay_evidence: &ev_wide_fuel,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_wide_fuel.artifact_blake3(),
                    },
                },
            )
            .expect_err("widened fuel must be rejected");
        assert_eq!(err_fuel.code, E_MARKET_FUEL_WIDENED);

        // Negative: weakened subtype variance (covariant output self <= 80 does NOT imply self <= 50)
        let (_npkg_bad_sub, ev_bad_sub) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0xc3; 36], 64, true);
        let c_bad_sub = make_contract("self <= 200", "self <= 80", 64, 150);
        let err_sub = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 150,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 150,
                    callee_contract: c_bad_sub,
                    replay_evidence: &ev_bad_sub,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_bad_sub.artifact_blake3(),
                    },
                },
            )
            .expect_err("weakened subtype variance must be rejected");
        assert_eq!(err_sub.code, E_MARKET_SUBTYPE_VARIANCE_VIOLATION);

        // Negative: non-dominating candidate (faster latency 200ns, but larger verified code 80 > 64)
        let (_npkg_nondom, ev_nondom) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0x90; 80], 64, true);
        let err_nondom = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 200,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 150,
                    callee_contract: c_fast.clone(),
                    replay_evidence: &ev_nondom,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_id,
                        expected_artifact_blake3: *ev_nondom.artifact_blake3(),
                    },
                },
            )
            .expect_err("non-Pareto-dominating candidate must be rejected");
        assert_eq!(err_nondom.code, E_MARKET_NOT_STRICTLY_IMPROVING);

        // Positive: Pareto-dominating v2 with non-dev production LMS signature over canonical message
        let (_npkg2, ev2) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0xc3; 32], 64, true);
        let v2_perf = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 200,
            peak_stack_bytes: 64,
        };
        let canonical_msg_v2 = canonical_candidate_signing_message(
            &ev2,
            TargetIsa::X86_64,
            v2_perf,
            150,
            &c_fast,
        )
        .expect("canonical signing message");
        let prod_signer = MiniH5Signer::new([0x31; 16], [0x57; 32]);
        let prod_pk = prod_signer.public_key();
        assert!(!is_forbidden_dev_lms_pubkey(&prod_pk));
        let prod_sig = prod_signer.sign(0, [0x12; 32], &canonical_msg_v2);

        // First verify dev-CI key is rejected fail-closed with E_RELEASE_DEV_KEY_FORBIDDEN!
        let dev_signer = MiniH5Signer::dev_ci_default();
        let dev_pk = dev_signer.public_key();
        assert!(is_forbidden_dev_lms_pubkey(&dev_pk));
        let dev_sig = dev_signer.sign(0, [0x34; 32], &canonical_msg_v2);
        let err_dev = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: v2_perf,
                    fuel_bound: 150,
                    callee_contract: c_fast.clone(),
                    replay_evidence: &ev2,
                    auth: CandidateAuthProof::PinnedLmsSignature {
                        pubkey: &dev_pk,
                        signature: &dev_sig,
                    },
                },
            )
            .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 must be rejected");
        assert_eq!(err_dev.code, E_MARKET_DEV_KEY_FORBIDDEN);

        // Now promote with production non-dev LMS key
        let out2 = market
            .register_or_compete(
                SelectionObjective::ParetoDominates,
                CandidateAdmissionInput {
                    expected_spec_id: spec_id,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: v2_perf,
                    fuel_bound: 150,
                    callee_contract: c_fast,
                    replay_evidence: &ev2,
                    auth: CandidateAuthProof::PinnedLmsSignature {
                        pubkey: &prod_pk,
                        signature: &prod_sig,
                    },
                },
            )
            .expect("v2 promotion");
        match out2 {
            MarketTournamentOutcome::Promoted {
                key: _,
                old_generation,
                new_generation,
                old_cert_blake3: _,
                new_cert_blake3: _,
                new_artifact_blake3: _,
                upgrade_cert_blake3: _,
                evicted_oldest_artifact_blake3: _,
            } => {
                assert_eq!(old_generation, 1);
                assert_eq!(new_generation, 2);
            }
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation: _,
                cert_blake3: _,
                artifact_blake3: _,
            } => panic!("expected Promoted"),
        }
        assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(2));
        assert_eq!(market.rollback_depth(spec_id, TargetIsa::X86_64), 1);
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).unwrap().latency_ns(),
            200
        );
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).unwrap().code_bytes(),
            32
        );

        // Rollback restores v1 winner with strictly monotonic generation (2 -> 3)
        let rb = market
            .rollback(spec_id, TargetIsa::X86_64)
            .expect("rollback");
        assert_eq!(rb.previous_generation, 2);
        assert_eq!(rb.restored_from_generation, 1);
        assert_eq!(rb.new_generation, 3);
        assert_eq!(rb.rolled_back_artifact_blake3, *ev2.artifact_blake3());
        assert_eq!(rb.restored_artifact_blake3, *ev1.artifact_blake3());
        assert_eq!(
            market.winner(spec_id, TargetIsa::X86_64).unwrap().latency_ns(),
            500
        );
        assert_eq!(market.rollback_depth(spec_id, TargetIsa::X86_64), 0);
    }

    #[test]
    fn p0_lms_and_hss_signature_replay_forgery_rejected_fail_closed() {
        let fx = build_test_fixture();
        let spec_id = FrozenSpecId::from_bytes([0x66; 32]);
        let contract_id = [0x77; 32];
        let abi_id = [0x88; 32];

        let (_npkg_a, ev_a) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0x90; 48], 64, true);
        let (_npkg_b, ev_b) =
            make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &[0xc3; 48], 64, true);
        assert_ne!(ev_a.artifact_blake3(), ev_b.artifact_blake3());

        let perf_a = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 400,
            peak_stack_bytes: 64,
        };
        let contract_a = make_contract("self <= 100", "self <= 50", 64, 200);
        let canonical_a = canonical_candidate_signing_message(
            &ev_a,
            TargetIsa::X86_64,
            perf_a,
            200,
            &contract_a,
        )
        .expect("canonical A");

        // 1. Real production LMS key signs an UNRELATED message -> MUST reject fail-closed!
        let prod_lms = MiniH5Signer::new([0x41; 16], [0x61; 32]);
        let prod_lms_pk = prod_lms.public_key();
        assert!(!is_forbidden_dev_lms_pubkey(&prod_lms_pk));
        let unrelated_sig = prod_lms.sign(0, [0x01; 32], b"unrelated-arbitrary-message");
        let err_unrelated = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &unrelated_sig,
                },
            },
        )
        .expect_err("LMS signature over unrelated message MUST be rejected");
        assert_eq!(err_unrelated.code, E_MARKET_AUTH_FAILED);

        // 2. Real production LMS key signs Candidate A -> replay on Candidate B (different artifact_blake3) MUST fail!
        let sig_a = prod_lms.sign(1, [0x02; 32], &canonical_a);
        let err_cross_artifact = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_b,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &sig_a,
                },
            },
        )
        .expect_err("replaying Candidate A LMS sig on Candidate B MUST fail closed");
        assert_eq!(err_cross_artifact.code, E_MARKET_AUTH_FAILED);

        // 3. Forging consumer_measured_latency_ns = 0 with Candidate A's signature MUST fail!
        let err_forged_latency = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 0,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &sig_a,
                },
            },
        )
        .expect_err("forging latency_ns = 0 under valid Candidate A LMS sig MUST fail closed");
        assert_eq!(err_forged_latency.code, E_MARKET_AUTH_FAILED);

        // 4. Forging fuel_bound = 1 (even updating callee_contract to match) under Candidate A's signature MUST fail!
        let contract_forged_fuel = make_contract("self <= 100", "self <= 50", 64, 1);
        let err_forged_fuel = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 1,
                callee_contract: contract_forged_fuel,
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_lms_pk,
                    signature: &sig_a,
                },
            },
        )
        .expect_err("forging fuel_bound = 1 under valid Candidate A LMS sig MUST fail closed");
        assert_eq!(err_forged_fuel.code, E_MARKET_AUTH_FAILED);

        // 5. Real production 2-level HSS signature: positive on exact Candidate A, replay rejected on Candidate B / forged latency!
        let hss_root = MiniH5Signer::new([0x51; 16], [0x71; 32]);
        let hss_child = MiniH5Signer::new([0x52; 16], [0x72; 32]);
        let hss_pk = HssPublicKey::from_top_lms_pubkey(hss_root.public_key());
        let child_pk = hss_child.public_key();
        let sig0 = hss_root.sign(0, [0x03; 32], &child_pk.to_bytes());
        let sig1_a = hss_child.sign(0, [0x04; 32], &canonical_a);
        let hss_sig_a = HssSignature::from_parts(sig0, child_pk, sig1_a).expect("HSS sig A");

        let admitted_hss = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a.clone(),
                replay_evidence: &ev_a,
                auth: CandidateAuthProof::PinnedHssSignature {
                    pubkey: &hss_pk,
                    signature: &hss_sig_a,
                },
            },
        )
        .expect("canonical HSS signature on Candidate A must succeed");
        assert_eq!(admitted_hss.auth_kind(), CandidateAuthKind::ProductionHssSignature);
        assert_eq!(admitted_hss.code_bytes(), 48);

        let err_hss_replay = admit_candidate(
            None,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_a,
                fuel_bound: 200,
                callee_contract: contract_a,
                replay_evidence: &ev_b,
                auth: CandidateAuthProof::PinnedHssSignature {
                    pubkey: &hss_pk,
                    signature: &hss_sig_a,
                },
            },
        )
        .expect_err("replaying Candidate A HSS sig on Candidate B MUST fail closed");
        assert_eq!(err_hss_replay.code, E_MARKET_AUTH_FAILED);
    }

    #[test]
    fn market_enforces_bounded_slot_capacity_rejects_zero_caps_and_min_latency_objective() {
        // P1: with_caps(0, _) and with_caps(_, 0) MUST fail closed, never widen to MAX!
        assert_eq!(
            SpecMarketIndex::with_caps(0, 0).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(0, 2).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(2, 0).unwrap_err().code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(MAX_MARKET_SLOTS + 1, 1)
                .unwrap_err()
                .code,
            E_MARKET_INVALID_CAPACITY
        );
        assert_eq!(
            SpecMarketIndex::with_caps(1, MAX_ROLLBACK_HISTORY_PER_SLOT + 1)
                .unwrap_err()
                .code,
            E_MARKET_INVALID_CAPACITY
        );

        let fx = build_test_fixture();
        let contract_id = [0x11; 32];
        let abi_id = [0x22; 32];
        let mut market = SpecMarketIndex::with_caps(1, 2).expect("valid caps");

        let spec_a = FrozenSpecId::from_bytes([0xaa; 32]);
        let (_n1, ev1) =
            make_replayed_evidence(&fx, spec_a, contract_id, abi_id, &[0x90; 48], 64, true);
        let c1 = make_contract("self <= 10", "self <= 10", 64, 100);
        market
            .register_or_compete(
                SelectionObjective::MinLatency,
                CandidateAdmissionInput {
                    expected_spec_id: spec_a,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 400,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 100,
                    callee_contract: c1.clone(),
                    replay_evidence: &ev1,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_a,
                        expected_artifact_blake3: *ev1.artifact_blake3(),
                    },
                },
            )
            .expect("install slot A");

        // Second distinct slot exceeds max_slots=1 -> E_MARKET_CAPACITY_EXCEEDED
        let spec_b = FrozenSpecId::from_bytes([0xbb; 32]);
        let (_n2, ev2) =
            make_replayed_evidence(&fx, spec_b, contract_id, abi_id, &[0x90; 48], 64, true);
        let cap_err = market
            .register_or_compete(
                SelectionObjective::MinLatency,
                CandidateAdmissionInput {
                    expected_spec_id: spec_b,
                    expected_contract_id: contract_id,
                    expected_abi_id: abi_id,
                    target_isa: TargetIsa::X86_64,
                    consumer_perf: ConsumerMeasuredPerf {
                        consumer_measured_latency_ns: 300,
                        peak_stack_bytes: 64,
                    },
                    fuel_bound: 100,
                    callee_contract: c1,
                    replay_evidence: &ev2,
                    auth: CandidateAuthProof::PinnedSpecProofReplay {
                        expected_spec_id: spec_b,
                        expected_artifact_blake3: *ev2.artifact_blake3(),
                    },
                },
            )
            .expect_err("slot capacity cap must fail closed");
        assert_eq!(cap_err.code, E_MARKET_CAPACITY_EXCEEDED);
    }
}
