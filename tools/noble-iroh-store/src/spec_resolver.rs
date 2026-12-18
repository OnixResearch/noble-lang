#![forbid(unsafe_code)]
//! First-class `@spec_id` / `@abi_id` live resolution & monotonic zero-rebuild hot-swap.
//!
//! Strictly outside Noble's TCB. Unison-style stores hash *implementations*
//! (`hash(impl)`), so every optimization churns every caller's hash. Noble callers
//! bind to the 3-layer caller identity `(spec_id, contract_id, abi_id)`; any number of
//! `impl_cert`s may compete underneath one `abi_id`, and a strictly better verified
//! implementation is hot-swapped into the local slot with ZERO caller identity churn.
//!
//! Fail-closed admission pipeline for every candidate (local `DiskStore`, live Iroh QUIC
//! peer, or direct wire bytes):
//! 1. Index-key / size / BLAKE3 blob-integrity checks (never quarantining an honest hash
//!    on transport corruption).
//! 2. Strict `ImplBundle` parse (1-bit artifact tamper -> `ArtifactTampered`, quarantined).
//! 3. Exact caller-identity equality: `SpecMismatch` / `ContractMismatch` / `AbiMismatch`
//!    on cross-spec substitution (quarantined).
//! 4. `AdmissionVerifierPort` verdict (rejected / research-only -> quarantined).
//! 5. Receipt-identity binding + forged cost-claim check (`claimed < proven`, quarantined).
//! 6. `VerifiedImplSlot::admit` (private-constructor slot), then a monotonic strict
//!    Pareto-dominance check on receipt-proven `(proven_step_bound_at_min,
//!    proven_stack_bytes)` BEFORE `SlotTablePort::install_or_swap`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use crate::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32, BlobStorePort,
    BundleHash, ContractId, CoreError, DocIndexEntry, DocIndexPort, DocKey, ImplBundle,
    SlotTablePort, SpecId, SwapOutcome, SyncRejectionReason, VerifiedImplSlot, MAX_BUNDLE_BYTES,
    MAX_DOCS_PER_ABI,
};

/// Domain separator for the caller-facing identity binding digest.
pub const SPEC_CALLER_BINDING_DOMAIN: &[u8] = b"noble-spec-resolver/caller-binding/v1";
/// Hard cap on candidates evaluated per source in one resolution pass.
pub const MAX_SPEC_CANDIDATES_PER_SOURCE: usize = MAX_DOCS_PER_ABI;
/// Hard cap on candidate sources consulted in one resolution pass.
pub const MAX_SPEC_SOURCES_PER_RESOLUTION: usize = 16;
/// Hard cap on quarantined `(SpecIdentity, BundleHash)` entries retained (FIFO eviction).
pub const MAX_SPEC_QUARANTINE_ENTRIES: usize = 4096;
/// Hard cap on distinct pinned `abi_id -> SpecIdentity` bindings.
pub const MAX_PINNED_SPEC_IDENTITIES: usize = 4096;

// ---------------------------------------------------------------------------
// Caller identity & rank
// ---------------------------------------------------------------------------

/// Caller-facing 3-layer identity `(spec_id, contract_id, abi_id)` that callers link
/// against. Implementations (`artifact_blake3` / `bundle_blake3`) are deliberately NOT
/// part of this identity.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SpecIdentity {
    spec_id: SpecId,
    contract_id: ContractId,
    abi_id: AbiId,
}

impl SpecIdentity {
    pub const fn new(spec_id: SpecId, contract_id: ContractId, abi_id: AbiId) -> Self {
        Self {
            spec_id,
            contract_id,
            abi_id,
        }
    }

    /// Strictly parse three 64-char lowercase BLAKE3 hex identities.
    pub fn parse_hex(spec_hex: &str, contract_hex: &str, abi_hex: &str) -> Result<Self, CoreError> {
        Ok(Self::new(
            SpecId::parse_hex(spec_hex)?,
            ContractId::parse_hex(contract_hex)?,
            AbiId::parse_hex(abi_hex)?,
        ))
    }

    /// Identity claimed by an (unverified) `ImplBundle`.
    pub fn of_bundle(bundle: &ImplBundle) -> Self {
        Self::new(
            bundle.spec_id().clone(),
            bundle.contract_id().clone(),
            bundle.abi_id().clone(),
        )
    }

    /// Identity certified into an admitted `VerifiedImplSlot`.
    pub fn of_slot(slot: &VerifiedImplSlot) -> Self {
        Self::new(
            slot.spec_id().clone(),
            slot.contract_id().clone(),
            slot.abi_id().clone(),
        )
    }

    pub const fn spec_id(&self) -> &SpecId {
        &self.spec_id
    }

    pub const fn contract_id(&self) -> &ContractId {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &AbiId {
        &self.abi_id
    }

    /// Domain-separated BLAKE3 digest of the caller identity (what a caller's own hash
    /// depends on). Independent of which implementation currently fills the slot.
    pub fn caller_binding_digest(&self) -> Blake3Hex32 {
        let Self {
            spec_id,
            contract_id,
            abi_id,
        } = self;
        let mut hasher = blake3::Hasher::new();
        hasher.update(SPEC_CALLER_BINDING_DOMAIN);
        hasher.update(spec_id.as_digest().as_bytes());
        hasher.update(contract_id.as_digest().as_bytes());
        hasher.update(abi_id.as_digest().as_bytes());
        Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
    }
}

/// Fail-closed exact identity comparison (explicit destructuring, zero `..`).
fn check_identity(
    expected: &SpecIdentity,
    actual: &SpecIdentity,
) -> Result<(), SpecCandidateRejection> {
    let SpecIdentity {
        spec_id: expected_spec,
        contract_id: expected_contract,
        abi_id: expected_abi,
    } = expected;
    let SpecIdentity {
        spec_id: actual_spec,
        contract_id: actual_contract,
        abi_id: actual_abi,
    } = actual;
    if actual_spec != expected_spec {
        return Err(SpecCandidateRejection::SpecMismatch {
            expected: expected_spec.clone(),
            actual: actual_spec.clone(),
        });
    }
    if actual_contract != expected_contract {
        return Err(SpecCandidateRejection::ContractMismatch {
            expected: expected_contract.clone(),
            actual: actual_contract.clone(),
        });
    }
    if actual_abi != expected_abi {
        return Err(SpecCandidateRejection::AbiMismatch {
            expected: expected_abi.clone(),
            actual: actual_abi.clone(),
        });
    }
    Ok(())
}

/// Receipt-proven cost rank of an admitted slot (never sourced from unverified claims).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SpecRank {
    proven_step_bound_at_min: u64,
    proven_stack_bytes: u64,
}

impl SpecRank {
    pub const fn new(proven_step_bound_at_min: u64, proven_stack_bytes: u64) -> Self {
        Self {
            proven_step_bound_at_min,
            proven_stack_bytes,
        }
    }

    pub const fn of_slot(slot: &VerifiedImplSlot) -> Self {
        Self::new(slot.proven_step_bound_at_min(), slot.proven_stack_bytes())
    }

    pub const fn proven_step_bound_at_min(&self) -> u64 {
        self.proven_step_bound_at_min
    }

    pub const fn proven_stack_bytes(&self) -> u64 {
        self.proven_stack_bytes
    }

    /// Strict Pareto dominance: no worse on BOTH axes and strictly better on at least one.
    /// Equal, regressing, and incomparable (crossing) ranks never displace the incumbent.
    pub const fn strictly_dominates(&self, other: &Self) -> bool {
        let Self {
            proven_step_bound_at_min: step,
            proven_stack_bytes: stack,
        } = *self;
        let Self {
            proven_step_bound_at_min: other_step,
            proven_stack_bytes: other_stack,
        } = *other;
        step <= other_step && stack <= other_stack && (step < other_step || stack < other_stack)
    }
}

// ---------------------------------------------------------------------------
// Requests, sources, outcomes
// ---------------------------------------------------------------------------

/// Request to resolve one caller identity against one or more candidate sources.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecResolutionRequest {
    identity: SpecIdentity,
    max_candidates_per_source: usize,
}

impl SpecResolutionRequest {
    pub const fn new(identity: SpecIdentity) -> Self {
        Self {
            identity,
            max_candidates_per_source: MAX_SPEC_CANDIDATES_PER_SOURCE,
        }
    }

    /// Bound the per-source candidate budget to `[1, MAX_SPEC_CANDIDATES_PER_SOURCE]`.
    pub fn with_max_candidates_per_source(mut self, max: usize) -> Self {
        self.max_candidates_per_source = max.clamp(1, MAX_SPEC_CANDIDATES_PER_SOURCE);
        self
    }

    pub const fn identity(&self) -> &SpecIdentity {
        &self.identity
    }

    pub const fn max_candidates_per_source(&self) -> usize {
        self.max_candidates_per_source
    }
}

/// Closed enumeration of candidate provenance.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CandidateSource {
    /// Local persistent `DiskBlobStore` + `DiskDocIndex` (fed by verified gossip).
    LocalDiskStore,
    /// Live remote peer queried over Iroh QUIC (`noble-world-store/v1`).
    LiveIrohPeer,
    /// Raw wire bytes offered directly (e.g. out-of-band push).
    DirectWire,
}

impl CandidateSource {
    pub const fn label(self) -> &'static str {
        match self {
            Self::LocalDiskStore => "local_disk_store",
            Self::LiveIrohPeer => "live_iroh_peer",
            Self::DirectWire => "direct_wire",
        }
    }
}

/// One candidate source: an untrusted blob store + doc index pair.
#[derive(Clone, Copy)]
pub struct SpecCandidateSource<'a> {
    kind: CandidateSource,
    blobs: &'a dyn BlobStorePort,
    docs: &'a dyn DocIndexPort,
}

impl<'a> SpecCandidateSource<'a> {
    pub fn new(
        kind: CandidateSource,
        blobs: &'a dyn BlobStorePort,
        docs: &'a dyn DocIndexPort,
    ) -> Self {
        Self { kind, blobs, docs }
    }

    pub const fn kind(&self) -> CandidateSource {
        self.kind
    }
}

impl fmt::Debug for SpecCandidateSource<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SpecCandidateSource")
            .field("kind", &self.kind)
            .finish()
    }
}

/// Closed enumeration of fail-closed per-candidate rejection reasons.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecCandidateRejection {
    SourceListingFailed(String),
    KeyKindMismatch,
    KeyAbiMismatch,
    ClaimedSizeExceedsCap {
        claimed: u64,
        max: usize,
    },
    BlobFetchFailed(String),
    BlobIntegrityMismatch {
        expected: BundleHash,
        actual: BundleHash,
    },
    ArtifactTampered(String),
    BundleArtifactKeyMismatch,
    SpecMismatch {
        expected: SpecId,
        actual: SpecId,
    },
    ContractMismatch {
        expected: ContractId,
        actual: ContractId,
    },
    AbiMismatch {
        expected: AbiId,
        actual: AbiId,
    },
    Quarantined,
    VerifierRejected {
        code: String,
        reason: String,
    },
    ResearchEvidenceOnly {
        code: String,
        reason: String,
    },
    ReceiptIdentityMismatch {
        field: &'static str,
    },
    ForgedCostClaim {
        claimed_step_bound: u64,
        proven_step_bound_at_min: u64,
        claimed_stack_bytes: u64,
        proven_stack_bytes: u64,
    },
    AdmissionRejected(SyncRejectionReason),
    SlotInstallFailed(String),
}

impl SpecCandidateRejection {
    /// Whether the rejection is a deterministic property of the exact bundle bytes (and
    /// thus quarantines the bundle hash). Transport / index / slot-I/O failures never
    /// quarantine, so a withheld or corrupted transfer cannot censor an honest bundle.
    pub const fn quarantines(&self) -> bool {
        match self {
            Self::SourceListingFailed(_)
            | Self::KeyKindMismatch
            | Self::KeyAbiMismatch
            | Self::ClaimedSizeExceedsCap { claimed: _, max: _ }
            | Self::BlobFetchFailed(_)
            | Self::BlobIntegrityMismatch {
                expected: _,
                actual: _,
            }
            | Self::BundleArtifactKeyMismatch
            | Self::Quarantined
            | Self::SlotInstallFailed(_) => false,
            Self::ArtifactTampered(_)
            | Self::SpecMismatch {
                expected: _,
                actual: _,
            }
            | Self::ContractMismatch {
                expected: _,
                actual: _,
            }
            | Self::AbiMismatch {
                expected: _,
                actual: _,
            }
            | Self::VerifierRejected { code: _, reason: _ }
            | Self::ResearchEvidenceOnly { code: _, reason: _ }
            | Self::ReceiptIdentityMismatch { field: _ }
            | Self::ForgedCostClaim {
                claimed_step_bound: _,
                proven_step_bound_at_min: _,
                claimed_stack_bytes: _,
                proven_stack_bytes: _,
            }
            | Self::AdmissionRejected(_) => true,
        }
    }

    /// Stable machine-readable error code.
    pub const fn code(&self) -> &'static str {
        match self {
            Self::SourceListingFailed(_) => "E_SPEC_SOURCE_LISTING_FAILED",
            Self::KeyKindMismatch => "E_SPEC_KEY_KIND_MISMATCH",
            Self::KeyAbiMismatch => "E_SPEC_KEY_ABI_MISMATCH",
            Self::ClaimedSizeExceedsCap { claimed: _, max: _ } => "E_SPEC_CLAIMED_SIZE_EXCEEDS_CAP",
            Self::BlobFetchFailed(_) => "E_SPEC_BLOB_FETCH_FAILED",
            Self::BlobIntegrityMismatch {
                expected: _,
                actual: _,
            } => "E_SPEC_BLOB_INTEGRITY_MISMATCH",
            Self::ArtifactTampered(_) => "E_SPEC_ARTIFACT_TAMPERED",
            Self::BundleArtifactKeyMismatch => "E_SPEC_BUNDLE_ARTIFACT_KEY_MISMATCH",
            Self::SpecMismatch {
                expected: _,
                actual: _,
            } => "E_SPEC_MISMATCH",
            Self::ContractMismatch {
                expected: _,
                actual: _,
            } => "E_SPEC_CONTRACT_MISMATCH",
            Self::AbiMismatch {
                expected: _,
                actual: _,
            } => "E_SPEC_ABI_MISMATCH",
            Self::Quarantined => "E_SPEC_QUARANTINED",
            Self::VerifierRejected { code: _, reason: _ } => "E_SPEC_VERIFIER_REJECTED",
            Self::ResearchEvidenceOnly { code: _, reason: _ } => "E_SPEC_RESEARCH_EVIDENCE_ONLY",
            Self::ReceiptIdentityMismatch { field: _ } => "E_SPEC_RECEIPT_IDENTITY_MISMATCH",
            Self::ForgedCostClaim {
                claimed_step_bound: _,
                proven_step_bound_at_min: _,
                claimed_stack_bytes: _,
                proven_stack_bytes: _,
            } => "E_SPEC_FORGED_COST_CLAIM",
            Self::AdmissionRejected(_) => "E_SPEC_ADMISSION_REJECTED",
            Self::SlotInstallFailed(_) => "E_SPEC_SLOT_INSTALL_FAILED",
        }
    }
}

impl fmt::Display for SpecCandidateRejection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let code = self.code();
        match self {
            Self::SourceListingFailed(msg)
            | Self::BlobFetchFailed(msg)
            | Self::ArtifactTampered(msg)
            | Self::SlotInstallFailed(msg) => write!(f, "{code}: {msg}"),
            Self::KeyKindMismatch | Self::KeyAbiMismatch | Self::BundleArtifactKeyMismatch => {
                f.write_str(code)
            }
            Self::Quarantined => write!(f, "{code}: bundle hash previously quarantined"),
            Self::ClaimedSizeExceedsCap { claimed, max } => {
                write!(f, "{code}: claimed {claimed} bytes > cap {max}")
            }
            Self::BlobIntegrityMismatch { expected, actual } => write!(
                f,
                "{code}: expected {} got {}",
                expected.to_hex(),
                actual.to_hex()
            ),
            Self::SpecMismatch { expected, actual } => write!(
                f,
                "{code}: expected spec_id {} got {}",
                expected.to_hex(),
                actual.to_hex()
            ),
            Self::ContractMismatch { expected, actual } => write!(
                f,
                "{code}: expected contract_id {} got {}",
                expected.to_hex(),
                actual.to_hex()
            ),
            Self::AbiMismatch { expected, actual } => write!(
                f,
                "{code}: expected abi_id {} got {}",
                expected.to_hex(),
                actual.to_hex()
            ),
            Self::VerifierRejected {
                code: inner,
                reason,
            }
            | Self::ResearchEvidenceOnly {
                code: inner,
                reason,
            } => write!(f, "{code}: ({inner}) {reason}"),
            Self::ReceiptIdentityMismatch { field } => write!(f, "{code}: field `{field}`"),
            Self::ForgedCostClaim {
                claimed_step_bound,
                proven_step_bound_at_min,
                claimed_stack_bytes,
                proven_stack_bytes,
            } => write!(
                f,
                "{code}: claimed (step={claimed_step_bound}, stack={claimed_stack_bytes}) \
                 below proven (step={proven_step_bound_at_min}, stack={proven_stack_bytes})"
            ),
            Self::AdmissionRejected(reason) => write!(f, "{code}: {reason:?}"),
        }
    }
}

/// Per-candidate decision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecCandidateDecision {
    InstalledInitial {
        bundle_hash: BundleHash,
        artifact_blake3: Blake3Hex32,
        rank: SpecRank,
    },
    HotSwapped {
        bundle_hash: BundleHash,
        previous_artifact: Blake3Hex32,
        new_artifact: Blake3Hex32,
        previous_rank: SpecRank,
        new_rank: SpecRank,
    },
    RetainedCurrent {
        bundle_hash: BundleHash,
        current_artifact: Blake3Hex32,
        candidate_artifact: Blake3Hex32,
        current_rank: SpecRank,
        candidate_rank: SpecRank,
    },
    Rejected {
        bundle_hash: Option<BundleHash>,
        reason: SpecCandidateRejection,
        quarantined: bool,
    },
}

impl SpecCandidateDecision {
    pub const fn label(&self) -> &'static str {
        match self {
            Self::InstalledInitial {
                bundle_hash: _,
                artifact_blake3: _,
                rank: _,
            } => "installed_initial",
            Self::HotSwapped {
                bundle_hash: _,
                previous_artifact: _,
                new_artifact: _,
                previous_rank: _,
                new_rank: _,
            } => "hot_swapped",
            Self::RetainedCurrent {
                bundle_hash: _,
                current_artifact: _,
                candidate_artifact: _,
                current_rank: _,
                candidate_rank: _,
            } => "retained_current",
            Self::Rejected {
                bundle_hash: _,
                reason: _,
                quarantined: _,
            } => "rejected",
        }
    }

    /// Rejection reason, if any.
    pub const fn rejection(&self) -> Option<&SpecCandidateRejection> {
        match self {
            Self::Rejected {
                bundle_hash: _,
                reason,
                quarantined: _,
            } => Some(reason),
            Self::InstalledInitial {
                bundle_hash: _,
                artifact_blake3: _,
                rank: _,
            }
            | Self::HotSwapped {
                bundle_hash: _,
                previous_artifact: _,
                new_artifact: _,
                previous_rank: _,
                new_rank: _,
            }
            | Self::RetainedCurrent {
                bundle_hash: _,
                current_artifact: _,
                candidate_artifact: _,
                current_rank: _,
                candidate_rank: _,
            } => None,
        }
    }
}

/// Per-candidate report with provenance.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecCandidateReport {
    pub source: CandidateSource,
    pub doc_key: Option<String>,
    pub decision: SpecCandidateDecision,
}

/// Snapshot of the slot currently bound to a caller identity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedSpecSlot {
    pub identity: SpecIdentity,
    pub artifact_blake3: Blake3Hex32,
    pub bundle_blake3: BundleHash,
    pub rank: SpecRank,
    pub caller_binding_digest: Blake3Hex32,
}

impl ResolvedSpecSlot {
    fn from_slot(slot: &VerifiedImplSlot) -> Self {
        let identity = SpecIdentity::of_slot(slot);
        let caller_binding_digest = identity.caller_binding_digest();
        Self {
            identity,
            artifact_blake3: slot.artifact_blake3().clone(),
            bundle_blake3: slot.bundle_blake3().clone(),
            rank: SpecRank::of_slot(slot),
            caller_binding_digest,
        }
    }
}

/// Aggregate outcome of one resolution pass.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecResolutionOutcome {
    pub identity: SpecIdentity,
    pub candidates_seen: usize,
    pub installed_or_swapped: usize,
    pub retained_current: usize,
    pub rejected: usize,
    pub reports: Vec<SpecCandidateReport>,
    pub before: Option<ResolvedSpecSlot>,
    pub resolved: Option<ResolvedSpecSlot>,
    /// `true` iff a slot is resolved AND every slot observed before/after this pass binds
    /// exactly the requested caller identity (implementation churn never leaks to callers).
    pub zero_caller_hash_churn: bool,
}

/// Fatal (whole-resolution) errors.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecResolverError {
    AbiPinConflict {
        pinned: Box<SpecIdentity>,
        requested: Box<SpecIdentity>,
    },
    PinCapacityExceeded {
        max: usize,
    },
    TooManySources {
        actual: usize,
        max: usize,
    },
    SlotIdentityConflict {
        expected: Box<SpecIdentity>,
        actual: Box<SpecIdentity>,
    },
}

impl fmt::Display for SpecResolverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AbiPinConflict { pinned, requested } => write!(
                f,
                "E_SPEC_ABI_PIN_CONFLICT: abi_id {} pinned to spec_id {} / contract_id {}, \
                 request asked for spec_id {} / contract_id {}",
                pinned.abi_id().to_hex(),
                pinned.spec_id().to_hex(),
                pinned.contract_id().to_hex(),
                requested.spec_id().to_hex(),
                requested.contract_id().to_hex()
            ),
            Self::PinCapacityExceeded { max } => {
                write!(
                    f,
                    "E_SPEC_PIN_CAPACITY_EXCEEDED: max {max} pinned identities"
                )
            }
            Self::TooManySources { actual, max } => {
                write!(f, "E_SPEC_TOO_MANY_SOURCES: {actual} > {max}")
            }
            Self::SlotIdentityConflict { expected, actual } => write!(
                f,
                "E_SPEC_SLOT_IDENTITY_CONFLICT: slot for abi_id {} binds spec_id {} / \
                 contract_id {}, expected spec_id {} / contract_id {}",
                expected.abi_id().to_hex(),
                actual.spec_id().to_hex(),
                actual.contract_id().to_hex(),
                expected.spec_id().to_hex(),
                expected.contract_id().to_hex()
            ),
        }
    }
}

impl std::error::Error for SpecResolverError {}

// ---------------------------------------------------------------------------
// Bounded quarantine
// ---------------------------------------------------------------------------

/// Quarantine key scoped by `(SpecIdentity, BundleHash)` so cross-spec/contract/ABI
/// mismatches only quarantine the mismatched caller identity and can NEVER censor an
/// honest bundle under its real `SpecIdentity`.
type QuarantineKey = (SpecIdentity, BundleHash);

#[derive(Debug, Clone)]
struct BoundedQuarantine {
    capacity: usize,
    set: BTreeSet<QuarantineKey>,
    order: VecDeque<QuarantineKey>,
}

impl BoundedQuarantine {
    fn new(capacity: usize) -> Self {
        Self {
            capacity: capacity.max(1),
            set: BTreeSet::new(),
            order: VecDeque::new(),
        }
    }

    fn contains(&self, identity: &SpecIdentity, bundle_hash: &BundleHash) -> bool {
        self.set.contains(&(identity.clone(), bundle_hash.clone()))
    }

    fn insert(&mut self, identity: SpecIdentity, bundle_hash: BundleHash) {
        let key = (identity, bundle_hash);
        if self.set.contains(&key) {
            return;
        }
        while self.set.len() >= self.capacity {
            match self.order.pop_front() {
                Some(oldest) => {
                    self.set.remove(&oldest);
                }
                None => break,
            }
        }
        self.set.insert(key.clone());
        self.order.push_back(key);
    }

    fn len(&self) -> usize {
        self.set.len()
    }
}

// ---------------------------------------------------------------------------
// Resolver
// ---------------------------------------------------------------------------

/// Spec-pinned zero-trust resolver owning one `SlotTablePort` keyed by `abi_id`.
///
/// Each `abi_id` is pinned to exactly one caller identity for the resolver's lifetime,
/// so a slot can never alias two different `(spec_id, contract_id)` pairs.
pub struct SpecResolver<V, S> {
    verifier: V,
    slots: S,
    pinned: BTreeMap<AbiId, SpecIdentity>,
    quarantine: BoundedQuarantine,
}

impl<V, S> SpecResolver<V, S>
where
    V: AdmissionVerifierPort,
    S: SlotTablePort,
{
    pub fn new(verifier: V, slots: S) -> Self {
        Self {
            verifier,
            slots,
            pinned: BTreeMap::new(),
            quarantine: BoundedQuarantine::new(MAX_SPEC_QUARANTINE_ENTRIES),
        }
    }

    pub fn slots(&self) -> &S {
        &self.slots
    }

    pub fn verifier(&self) -> &V {
        &self.verifier
    }

    pub fn is_quarantined(&self, identity: &SpecIdentity, bundle_hash: &BundleHash) -> bool {
        self.quarantine.contains(identity, bundle_hash)
    }

    pub fn quarantined_count(&self) -> usize {
        self.quarantine.len()
    }

    /// Current slot bound to `identity` (fail-closed on any identity aliasing).
    pub fn current(
        &self,
        identity: &SpecIdentity,
    ) -> Result<Option<ResolvedSpecSlot>, SpecResolverError> {
        match self.slots.current_slot(identity.abi_id()) {
            None => Ok(None),
            Some(slot) => {
                let actual = SpecIdentity::of_slot(&slot);
                if actual != *identity {
                    return Err(SpecResolverError::SlotIdentityConflict {
                        expected: Box::new(identity.clone()),
                        actual: Box::new(actual),
                    });
                }
                Ok(Some(ResolvedSpecSlot::from_slot(&slot)))
            }
        }
    }

    fn pin(&mut self, identity: &SpecIdentity) -> Result<(), SpecResolverError> {
        match self.pinned.get(identity.abi_id()) {
            Some(existing) if existing == identity => Ok(()),
            Some(existing) => Err(SpecResolverError::AbiPinConflict {
                pinned: Box::new(existing.clone()),
                requested: Box::new(identity.clone()),
            }),
            None => {
                if self.pinned.len() >= MAX_PINNED_SPEC_IDENTITIES {
                    return Err(SpecResolverError::PinCapacityExceeded {
                        max: MAX_PINNED_SPEC_IDENTITIES,
                    });
                }
                self.pinned
                    .insert(identity.abi_id().clone(), identity.clone());
                Ok(())
            }
        }
    }

    /// Resolve `request` across `sources` (local disk first, then live peers), admitting
    /// and monotonically hot-swapping only strictly better verified implementations.
    pub fn resolve(
        &mut self,
        request: &SpecResolutionRequest,
        sources: &[SpecCandidateSource<'_>],
    ) -> Result<SpecResolutionOutcome, SpecResolverError> {
        if sources.len() > MAX_SPEC_SOURCES_PER_RESOLUTION {
            return Err(SpecResolverError::TooManySources {
                actual: sources.len(),
                max: MAX_SPEC_SOURCES_PER_RESOLUTION,
            });
        }
        let identity = request.identity().clone();
        self.pin(&identity)?;
        let before = self.current(&identity)?;
        let max_per_source = request.max_candidates_per_source();

        let mut reports = Vec::new();
        let mut candidates_seen = 0usize;
        for source in sources {
            let entries = match source
                .docs
                .list_impls_for_abi(identity.abi_id(), max_per_source)
            {
                Ok(entries) => entries,
                Err(err) => {
                    reports.push(SpecCandidateReport {
                        source: source.kind,
                        doc_key: None,
                        decision: SpecCandidateDecision::Rejected {
                            bundle_hash: None,
                            reason: SpecCandidateRejection::SourceListingFailed(err.to_string()),
                            quarantined: false,
                        },
                    });
                    continue;
                }
            };
            for entry in entries.into_iter().take(max_per_source) {
                candidates_seen = candidates_seen.saturating_add(1);
                let doc_key = Some(entry.key.to_key_string());
                let decision = self.process_indexed_entry(&identity, source, &entry);
                reports.push(SpecCandidateReport {
                    source: source.kind,
                    doc_key,
                    decision,
                });
            }
        }

        let resolved = self.current(&identity)?;
        Ok(Self::summarize(
            identity,
            candidates_seen,
            reports,
            before,
            resolved,
        ))
    }

    /// Offer raw untrusted wire bytes directly (same fail-closed pipeline, no index key).
    pub fn offer_wire_candidate(
        &mut self,
        request: &SpecResolutionRequest,
        raw_bytes: &[u8],
    ) -> Result<SpecResolutionOutcome, SpecResolverError> {
        let identity = request.identity().clone();
        self.pin(&identity)?;
        let before = self.current(&identity)?;
        let decision = if raw_bytes.len() > MAX_BUNDLE_BYTES {
            SpecCandidateDecision::Rejected {
                bundle_hash: None,
                reason: SpecCandidateRejection::ClaimedSizeExceedsCap {
                    claimed: raw_bytes.len() as u64,
                    max: MAX_BUNDLE_BYTES,
                },
                quarantined: false,
            }
        } else {
            self.process_raw(&identity, raw_bytes, None, None)
        };
        let reports = vec![SpecCandidateReport {
            source: CandidateSource::DirectWire,
            doc_key: None,
            decision,
        }];
        let resolved = self.current(&identity)?;
        Ok(Self::summarize(identity, 1, reports, before, resolved))
    }

    fn summarize(
        identity: SpecIdentity,
        candidates_seen: usize,
        reports: Vec<SpecCandidateReport>,
        before: Option<ResolvedSpecSlot>,
        resolved: Option<ResolvedSpecSlot>,
    ) -> SpecResolutionOutcome {
        let mut installed_or_swapped = 0usize;
        let mut retained_current = 0usize;
        let mut rejected = 0usize;
        for report in &reports {
            match &report.decision {
                SpecCandidateDecision::InstalledInitial {
                    bundle_hash: _,
                    artifact_blake3: _,
                    rank: _,
                }
                | SpecCandidateDecision::HotSwapped {
                    bundle_hash: _,
                    previous_artifact: _,
                    new_artifact: _,
                    previous_rank: _,
                    new_rank: _,
                } => installed_or_swapped = installed_or_swapped.saturating_add(1),
                SpecCandidateDecision::RetainedCurrent {
                    bundle_hash: _,
                    current_artifact: _,
                    candidate_artifact: _,
                    current_rank: _,
                    candidate_rank: _,
                } => retained_current = retained_current.saturating_add(1),
                SpecCandidateDecision::Rejected {
                    bundle_hash: _,
                    reason: _,
                    quarantined: _,
                } => rejected = rejected.saturating_add(1),
            }
        }
        let expected_digest = identity.caller_binding_digest();
        let before_ok = before
            .as_ref()
            .is_none_or(|b| b.identity == identity && b.caller_binding_digest == expected_digest);
        let zero_caller_hash_churn = before_ok
            && resolved.as_ref().is_some_and(|r| {
                r.identity == identity && r.caller_binding_digest == expected_digest
            });
        SpecResolutionOutcome {
            identity,
            candidates_seen,
            installed_or_swapped,
            retained_current,
            rejected,
            reports,
            before,
            resolved,
            zero_caller_hash_churn,
        }
    }

    fn reject(
        bundle_hash: Option<BundleHash>,
        reason: SpecCandidateRejection,
    ) -> SpecCandidateDecision {
        SpecCandidateDecision::Rejected {
            bundle_hash,
            reason,
            quarantined: false,
        }
    }

    fn process_indexed_entry(
        &mut self,
        identity: &SpecIdentity,
        source: &SpecCandidateSource<'_>,
        entry: &DocIndexEntry,
    ) -> SpecCandidateDecision {
        let DocIndexEntry {
            key,
            author: _,
            blob_hash,
            claimed_len,
        } = entry;
        let key_artifact = match key {
            DocKey::Impl {
                abi_id,
                artifact_blake3,
            } => {
                if abi_id != identity.abi_id() {
                    return Self::reject(
                        Some(blob_hash.clone()),
                        SpecCandidateRejection::KeyAbiMismatch,
                    );
                }
                artifact_blake3
            }
            DocKey::Spec { spec_id: _ }
            | DocKey::Contract {
                spec_id: _,
                contract_id: _,
            } => {
                return Self::reject(
                    Some(blob_hash.clone()),
                    SpecCandidateRejection::KeyKindMismatch,
                );
            }
        };
        if *claimed_len > MAX_BUNDLE_BYTES as u64 {
            return Self::reject(
                Some(blob_hash.clone()),
                SpecCandidateRejection::ClaimedSizeExceedsCap {
                    claimed: *claimed_len,
                    max: MAX_BUNDLE_BYTES,
                },
            );
        }
        // Skip known-bad bundles for this caller identity BEFORE spending bandwidth on them.
        if self.quarantine.contains(identity, blob_hash) {
            return Self::reject(Some(blob_hash.clone()), SpecCandidateRejection::Quarantined);
        }
        let raw = match source.blobs.get_blob(blob_hash, MAX_BUNDLE_BYTES) {
            Ok(raw) => raw,
            Err(err) => {
                return Self::reject(
                    Some(blob_hash.clone()),
                    SpecCandidateRejection::BlobFetchFailed(err.to_string()),
                );
            }
        };
        self.process_raw(identity, &raw, Some(blob_hash), Some(key_artifact))
    }

    fn process_raw(
        &mut self,
        identity: &SpecIdentity,
        raw: &[u8],
        expected_blob_hash: Option<&BundleHash>,
        key_artifact: Option<&Blake3Hex32>,
    ) -> SpecCandidateDecision {
        let blob_hash = BundleHash::of_bytes(raw);
        if let Some(expected) = expected_blob_hash {
            if *expected != blob_hash {
                // Corrupted / substituted transfer: NEVER quarantine the honest hash.
                return Self::reject(
                    Some(expected.clone()),
                    SpecCandidateRejection::BlobIntegrityMismatch {
                        expected: expected.clone(),
                        actual: blob_hash,
                    },
                );
            }
        }
        if self.quarantine.contains(identity, &blob_hash) {
            return Self::reject(Some(blob_hash), SpecCandidateRejection::Quarantined);
        }
        match self.evaluate(identity, raw, &blob_hash, key_artifact) {
            Ok(decision) => decision,
            Err(reason) => {
                let quarantined = reason.quarantines();
                if quarantined {
                    self.quarantine.insert(identity.clone(), blob_hash.clone());
                }
                SpecCandidateDecision::Rejected {
                    bundle_hash: Some(blob_hash),
                    reason,
                    quarantined,
                }
            }
        }
    }

    fn evaluate(
        &mut self,
        identity: &SpecIdentity,
        raw: &[u8],
        blob_hash: &BundleHash,
        key_artifact: Option<&Blake3Hex32>,
    ) -> Result<SpecCandidateDecision, SpecCandidateRejection> {
        // (1) Strict self-verifying parse (artifact + bundle BLAKE3 recomputed).
        let bundle = ImplBundle::from_wire_bytes(raw)
            .map_err(|e| SpecCandidateRejection::ArtifactTampered(e.to_string()))?;
        if let Some(expected_artifact) = key_artifact {
            if bundle.artifact_blake3() != expected_artifact {
                return Err(SpecCandidateRejection::BundleArtifactKeyMismatch);
            }
        }
        // (2) Exact caller identity BEFORE spending verifier work.
        check_identity(identity, &SpecIdentity::of_bundle(&bundle))?;

        // (3) Zero-trust verification.
        let receipt = match self.verifier.verify_bundle(&bundle) {
            AdmissionVerdict::Verified(receipt) => *receipt,
            AdmissionVerdict::ResearchOnly {
                code,
                reason,
                evidence: _,
            } => return Err(SpecCandidateRejection::ResearchEvidenceOnly { code, reason }),
            AdmissionVerdict::Rejected { code, reason } => {
                return Err(SpecCandidateRejection::VerifierRejected { code, reason });
            }
        };

        // (4) Receipt binding + forged cost-claim checks.
        check_receipt_binding(identity, &bundle, &receipt)?;
        check_cost_claim(&bundle, &receipt)?;

        // (5) Private-constructor slot admission.
        let slot = VerifiedImplSlot::admit(bundle, receipt, None)
            .map_err(SpecCandidateRejection::AdmissionRejected)?;
        check_identity(identity, &SpecIdentity::of_slot(&slot))?;

        // (6) Monotonic strict-dominance gate on receipt-proven rank.
        let candidate_rank = SpecRank::of_slot(&slot);
        let current = self.slots.current_slot(identity.abi_id());
        let current_rank = match &current {
            None => None,
            Some(cur) => {
                if SpecIdentity::of_slot(cur) != *identity {
                    return Err(SpecCandidateRejection::SlotInstallFailed(
                        "current slot binds a different caller identity".to_string(),
                    ));
                }
                let cur_rank = SpecRank::of_slot(cur);
                if cur.bundle_blake3() == slot.bundle_blake3()
                    || !candidate_rank.strictly_dominates(&cur_rank)
                {
                    return Ok(SpecCandidateDecision::RetainedCurrent {
                        bundle_hash: blob_hash.clone(),
                        current_artifact: cur.artifact_blake3().clone(),
                        candidate_artifact: slot.artifact_blake3().clone(),
                        current_rank: cur_rank,
                        candidate_rank,
                    });
                }
                Some(cur_rank)
            }
        };

        // (7) Atomic install / hot-swap through the slot table (3-step selection + binding).
        let outcome = self
            .slots
            .install_or_swap(slot)
            .map_err(|e| SpecCandidateRejection::SlotInstallFailed(e.to_string()))?;
        match outcome {
            SwapOutcome::InstalledInitial {
                abi_id: _,
                artifact_blake3,
                artifact_len: _,
                proven_step_bound_at_min: _,
                proven_stack_bytes: _,
                installed_receipt: _,
            } => Ok(SpecCandidateDecision::InstalledInitial {
                bundle_hash: blob_hash.clone(),
                artifact_blake3,
                rank: candidate_rank,
            }),
            SwapOutcome::HotSwapped {
                abi_id: _,
                previous_artifact,
                previous_artifact_len: _,
                new_artifact,
                new_artifact_len: _,
                basis: _,
                installed_receipt: _,
            } => match current_rank {
                Some(previous_rank) => Ok(SpecCandidateDecision::HotSwapped {
                    bundle_hash: blob_hash.clone(),
                    previous_artifact,
                    new_artifact,
                    previous_rank,
                    new_rank: candidate_rank,
                }),
                None => Err(SpecCandidateRejection::SlotInstallFailed(
                    "slot table reported hot-swap without an incumbent".to_string(),
                )),
            },
            SwapOutcome::RetainedCurrent {
                abi_id: _,
                current_artifact,
                candidate_artifact,
            } => match current_rank {
                Some(cur_rank) => Ok(SpecCandidateDecision::RetainedCurrent {
                    bundle_hash: blob_hash.clone(),
                    current_artifact,
                    candidate_artifact,
                    current_rank: cur_rank,
                    candidate_rank,
                }),
                None => Err(SpecCandidateRejection::SlotInstallFailed(
                    "slot table retained a non-existent incumbent".to_string(),
                )),
            },
        }
    }
}

fn check_receipt_binding(
    identity: &SpecIdentity,
    bundle: &ImplBundle,
    receipt: &AdmissionReceipt,
) -> Result<(), SpecCandidateRejection> {
    let SpecIdentity {
        spec_id,
        contract_id,
        abi_id,
    } = identity;
    if receipt.spec_id() != spec_id {
        return Err(SpecCandidateRejection::ReceiptIdentityMismatch { field: "spec_id" });
    }
    if receipt.contract_id() != contract_id {
        return Err(SpecCandidateRejection::ReceiptIdentityMismatch {
            field: "contract_id",
        });
    }
    if receipt.abi_id() != abi_id {
        return Err(SpecCandidateRejection::ReceiptIdentityMismatch { field: "abi_id" });
    }
    if receipt.artifact_blake3() != bundle.artifact_blake3() {
        return Err(SpecCandidateRejection::ReceiptIdentityMismatch {
            field: "artifact_blake3",
        });
    }
    if receipt.bundle_blake3() != bundle.bundle_blake3() {
        return Err(SpecCandidateRejection::ReceiptIdentityMismatch {
            field: "bundle_blake3",
        });
    }
    if receipt.required_isa() != bundle.isa_required() {
        return Err(SpecCandidateRejection::ReceiptIdentityMismatch {
            field: "isa_required",
        });
    }
    Ok(())
}

fn check_cost_claim(
    bundle: &ImplBundle,
    receipt: &AdmissionReceipt,
) -> Result<(), SpecCandidateRejection> {
    let claimed_step_bound = bundle.claimed_step_bound();
    let claimed_stack_bytes = bundle.claimed_stack_bytes();
    let proven_step_bound_at_min = receipt.proven_step_bound_at_min();
    let proven_stack_bytes = receipt.proven_stack_bytes();
    if claimed_step_bound < proven_step_bound_at_min || claimed_stack_bytes < proven_stack_bytes {
        return Err(SpecCandidateRejection::ForgedCostClaim {
            claimed_step_bound,
            proven_step_bound_at_min,
            claimed_stack_bytes,
            proven_stack_bytes,
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core::{
        CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ImplBundleParams,
        InMemorySlotTable, IsaTarget, PeakStackBinding,
    };
    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
        SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
    };
    use std::sync::Mutex;

    const PROOF_PREFIX: &str = "NOBLE-TEST-PROOF";

    fn mint_receipt(bundle: &ImplBundle, step: u64, stack: u64) -> AdmissionReceipt {
        let checker = *blake3::hash(b"spec-resolver-test-checker").as_bytes();
        let policy = ConsumerAdmissionPolicy::strict(checker).expect("policy");
        let dom = InputDomain::new("unit", BTreeMap::new()).expect("domain");
        let step_b = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            dom.clone(),
            BoundExpr::Const(step),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "SpecResolverTest.step",
        )
        .expect("step bound");
        let stack_b = ProvenBound::new(
            ResourceUnit::StackBytes,
            dom,
            BoundExpr::Const(stack),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            "SpecResolverTest.stack",
        )
        .expect("stack bound");
        let thm = |n: &str| {
            TheoremRef::new(
                "SpecResolverTest",
                n,
                *blake3::hash(n.as_bytes()).as_bytes(),
            )
            .expect("theorem ref")
        };
        let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
        let auth = policy
            .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
            .expect("authority");
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "spec_resolver_test".to_string(),
                artifact_blake3: *bundle.artifact_blake3().as_bytes(),
                source_ssa_blake3: *blake3::hash(b"spec_resolver_ssa").as_bytes(),
                spec_id: Some(spec_bytes),
                checker_digest: checker,
                statement_authority: auth,
            },
            ExecutionModel::X86_64StoreWorld,
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm("ret")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(thm("out")),
                    preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")),
                    private_frame_extent: PropertyStatus::Established(thm("frame")),
                    stack_safety: PropertyStatus::Established(thm("ss")),
                    return_slot_integrity: PropertyStatus::Established(thm("rs")),
                    region_frame_disjointness: PropertyStatus::Established(thm("rd")),
                    stack_bound: PropertyStatus::Established(stack_b.clone()),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: spec_bytes,
                    behavioral_spec_ref: thm("spec"),
                }),
                termination: PropertyStatus::Established(thm("term")),
                execution_bound: ResourceEvidence::proven(step_b),
                access_safety: PropertyStatus::Established(thm("acc")),
                abi_restoration: PropertyStatus::Established(thm("abi")),
                leakage: None,
            },
        )
        .expect("evidence");
        let cap = policy
            .authorize(&ev, ReleaseProfile::CallableCallee)
            .expect("capability");
        let binding = CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat".to_string(),
            target_offset: 0,
            callee_bytes_blake3: bundle.artifact_blake3().clone(),
            contract_id: bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new("peakStack", stack).expect("peak stack"),
            transitive_deps: Vec::new(),
        })
        .expect("binding");
        AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: stack_b,
                callee_binding: binding,
                checker_summary: "spec-resolver-test".to_string(),
            },
        )
        .expect("receipt")
    }

    /// Accepts only witnesses `NOBLE-TEST-PROOF step=<n> stack=<n>`; proven bounds come
    /// from the witness, NEVER from the bundle's own cost claim.
    struct ProofWitnessVerifier;

    impl AdmissionVerifierPort for ProofWitnessVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            match parse_proof_witness(bundle.witness_payload()) {
                Some((step, stack)) => {
                    AdmissionVerdict::Verified(Box::new(mint_receipt(bundle, step, stack)))
                }
                None => AdmissionVerdict::Rejected {
                    code: "E_TEST_BAD_WITNESS".to_string(),
                    reason: "unverifiable witness".to_string(),
                },
            }
        }
    }

    fn parse_proof_witness(witness: &str) -> Option<(u64, u64)> {
        let mut parts = witness.split_whitespace();
        if parts.next()? != PROOF_PREFIX {
            return None;
        }
        let step = parts.next()?.strip_prefix("step=")?.parse().ok()?;
        let stack = parts.next()?.strip_prefix("stack=")?.parse().ok()?;
        if parts.next().is_some() {
            return None;
        }
        Some((step, stack))
    }

    #[derive(Default)]
    struct MemStore {
        blobs: Mutex<BTreeMap<BundleHash, Vec<u8>>>,
        docs: Mutex<Vec<DocIndexEntry>>,
        corrupt_reads: bool,
    }

    impl MemStore {
        fn publish(&self, bundle: &ImplBundle) -> BundleHash {
            let wire = bundle.to_wire_bytes().expect("wire");
            let hash = self.put_blob(&wire).expect("put");
            self.publish_entry(DocIndexEntry {
                key: bundle.doc_key(),
                author: crate::core::AuthorId::parse("test-author").expect("author"),
                blob_hash: hash.clone(),
                claimed_len: wire.len() as u64,
            })
            .expect("publish");
            hash
        }
    }

    impl BlobStorePort for MemStore {
        fn put_blob(&self, bytes: &[u8]) -> Result<BundleHash, CoreError> {
            let hash = BundleHash::of_bytes(bytes);
            self.blobs
                .lock()
                .map_err(|_| CoreError::Transport("poisoned".to_string()))?
                .insert(hash.clone(), bytes.to_vec());
            Ok(hash)
        }

        fn get_blob(&self, hash: &BundleHash, _max_bytes: usize) -> Result<Vec<u8>, CoreError> {
            let guard = self
                .blobs
                .lock()
                .map_err(|_| CoreError::Transport("poisoned".to_string()))?;
            let mut bytes = guard
                .get(hash)
                .cloned()
                .ok_or_else(|| CoreError::Transport("missing".to_string()))?;
            if self.corrupt_reads {
                if let Some(last) = bytes.last_mut() {
                    *last ^= 0x01;
                }
            }
            Ok(bytes)
        }
    }

    impl DocIndexPort for MemStore {
        fn publish_entry(&self, entry: DocIndexEntry) -> Result<(), CoreError> {
            self.docs
                .lock()
                .map_err(|_| CoreError::Transport("poisoned".to_string()))?
                .push(entry);
            Ok(())
        }

        fn list_impls_for_abi(
            &self,
            abi_id: &AbiId,
            max_entries: usize,
        ) -> Result<Vec<DocIndexEntry>, CoreError> {
            let guard = self
                .docs
                .lock()
                .map_err(|_| CoreError::Transport("poisoned".to_string()))?;
            Ok(guard
                .iter()
                .filter(|e| match &e.key {
                    DocKey::Impl {
                        abi_id: a,
                        artifact_blake3: _,
                    } => a == abi_id,
                    DocKey::Spec { spec_id: _ }
                    | DocKey::Contract {
                        spec_id: _,
                        contract_id: _,
                    } => false,
                })
                .take(max_entries)
                .cloned()
                .collect())
        }
    }

    fn identity(tag: &str) -> SpecIdentity {
        SpecIdentity::new(
            SpecId::from_digest(Blake3Hex32::of_bytes(format!("{tag}-spec").as_bytes())),
            ContractId::from_digest(Blake3Hex32::of_bytes(format!("{tag}-contract").as_bytes())),
            AbiId::from_digest(Blake3Hex32::of_bytes(format!("{tag}-abi").as_bytes())),
        )
    }

    fn bundle_for(
        id: &SpecIdentity,
        claim: (u64, u64),
        proof: Option<(u64, u64)>,
        artifact: &[u8],
    ) -> ImplBundle {
        let witness = match proof {
            Some((step, stack)) => format!("{PROOF_PREFIX} step={step} stack={stack}"),
            None => "FORGED-UNVERIFIABLE".to_string(),
        };
        ImplBundle::build(ImplBundleParams {
            spec_id: id.spec_id().clone(),
            contract_id: id.contract_id().clone(),
            abi_id: id.abi_id().clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: claim.0,
            claimed_stack_bytes: claim.1,
            artifact_bytes: artifact.to_vec(),
            witness_payload: witness,
        })
        .expect("bundle")
    }

    fn honest(id: &SpecIdentity, step: u64, stack: u64, artifact: &[u8]) -> ImplBundle {
        bundle_for(id, (step, stack), Some((step, stack)), artifact)
    }

    fn new_resolver() -> SpecResolver<ProofWitnessVerifier, InMemorySlotTable> {
        SpecResolver::new(ProofWitnessVerifier, InMemorySlotTable::new())
    }

    fn only_decision(outcome: &SpecResolutionOutcome) -> &SpecCandidateDecision {
        assert_eq!(outcome.reports.len(), 1, "{outcome:?}");
        &outcome.reports[0].decision
    }

    #[test]
    fn rank_strict_dominance_is_pareto_and_irreflexive() {
        let base = SpecRank::new(200, 128);
        assert!(SpecRank::new(80, 64).strictly_dominates(&base));
        assert!(SpecRank::new(200, 64).strictly_dominates(&base));
        assert!(!base.strictly_dominates(&base));
        assert!(!SpecRank::new(150, 64).strictly_dominates(&SpecRank::new(80, 64)));
        assert!(!SpecRank::new(50, 256).strictly_dominates(&base));
    }

    #[test]
    fn caller_binding_digest_is_implementation_independent() {
        let id = identity("digest");
        let v1 = honest(&id, 200, 128, b"\x90\xc3");
        let v2 = honest(&id, 80, 64, b"\xc3");
        assert_ne!(v1.artifact_blake3(), v2.artifact_blake3());
        assert_eq!(
            SpecIdentity::of_bundle(&v1).caller_binding_digest(),
            SpecIdentity::of_bundle(&v2).caller_binding_digest()
        );
        assert_ne!(
            id.caller_binding_digest(),
            identity("other").caller_binding_digest()
        );
    }

    #[test]
    fn resolves_installs_then_hot_swaps_with_zero_caller_churn() {
        let id = identity("hotswap");
        let store = MemStore::default();
        let mut resolver = new_resolver();
        let req = SpecResolutionRequest::new(id.clone());

        let v1 = honest(&id, 200, 128, b"\x90\x90\xc3");
        store.publish(&v1);
        let src = [SpecCandidateSource::new(
            CandidateSource::LocalDiskStore,
            &store,
            &store,
        )];
        let out1 = resolver.resolve(&req, &src).expect("resolve v1");
        assert_eq!(out1.installed_or_swapped, 1);
        assert!(out1.zero_caller_hash_churn);
        let r1 = out1.resolved.clone().expect("resolved v1");
        assert_eq!(r1.artifact_blake3, *v1.artifact_blake3());

        let v2 = honest(&id, 80, 64, b"\xc3");
        store.publish(&v2);
        let out2 = resolver.resolve(&req, &src).expect("resolve v2");
        assert_eq!(out2.installed_or_swapped, 1, "{out2:?}");
        assert_eq!(out2.retained_current, 1, "v1 re-seen must be retained");
        assert!(out2.zero_caller_hash_churn);
        let r2 = out2.resolved.expect("resolved v2");
        assert_eq!(r2.artifact_blake3, *v2.artifact_blake3());
        assert_eq!(r2.rank, SpecRank::new(80, 64));
        assert_eq!(r1.caller_binding_digest, r2.caller_binding_digest);
        assert_eq!(r1.identity, r2.identity);
    }

    #[test]
    fn cross_identity_substitution_fails_closed_and_quarantines() {
        let id = identity("cross");
        let mut resolver = new_resolver();
        let req = SpecResolutionRequest::new(id.clone());
        let v2 = honest(&id, 80, 64, b"\xc3");
        resolver
            .offer_wire_candidate(&req, &v2.to_wire_bytes().expect("wire"))
            .expect("v2");

        let wrong_spec = SpecIdentity::new(
            identity("evil").spec_id().clone(),
            id.contract_id().clone(),
            id.abi_id().clone(),
        );
        let wrong_contract = SpecIdentity::new(
            id.spec_id().clone(),
            identity("evil").contract_id().clone(),
            id.abi_id().clone(),
        );
        let wrong_abi = SpecIdentity::new(
            id.spec_id().clone(),
            id.contract_id().clone(),
            identity("evil").abi_id().clone(),
        );
        let cases = [
            (wrong_spec, "E_SPEC_MISMATCH"),
            (wrong_contract, "E_SPEC_CONTRACT_MISMATCH"),
            (wrong_abi, "E_SPEC_ABI_MISMATCH"),
        ];
        for (bad_id, code) in cases {
            let evil = honest(&bad_id, 10, 16, b"\x0f\x0b");
            let wire = evil.to_wire_bytes().expect("wire");
            let out = resolver.offer_wire_candidate(&req, &wire).expect("offer");
            match only_decision(&out) {
                SpecCandidateDecision::Rejected {
                    bundle_hash: Some(h),
                    reason,
                    quarantined: true,
                } => {
                    assert_eq!(reason.code(), code);
                    assert!(resolver.is_quarantined(&id, h));
                }
                other => panic!("expected quarantined rejection, got {other:?}"),
            }
            let cur = out.resolved.expect("slot");
            assert_eq!(cur.artifact_blake3, *v2.artifact_blake3());
            assert!(out.zero_caller_hash_churn);
        }
    }

    #[test]
    fn one_bit_tamper_is_rejected_and_quarantined() {
        let id = identity("tamper");
        let mut resolver = new_resolver();
        let req = SpecResolutionRequest::new(id.clone());
        let v2 = honest(&id, 80, 64, b"\xc3\x90");
        let wire = v2.to_wire_bytes().expect("wire");
        let mut value: serde_json::Value = serde_json::from_slice(&wire).expect("json");
        let hex_art = value["artifact_bytes_hex"]
            .as_str()
            .expect("hex")
            .to_string();
        let mut art = hex::decode(&hex_art).expect("decode");
        art[0] ^= 0x01;
        value["artifact_bytes_hex"] = serde_json::Value::String(hex::encode(&art));
        let tampered = serde_json::to_vec(&value).expect("ser");

        let out = resolver
            .offer_wire_candidate(&req, &tampered)
            .expect("offer");
        assert!(matches!(
            only_decision(&out),
            SpecCandidateDecision::Rejected {
                bundle_hash: Some(_),
                reason: SpecCandidateRejection::ArtifactTampered(_),
                quarantined: true,
            }
        ));
        assert!(out.resolved.is_none());
        let again = resolver
            .offer_wire_candidate(&req, &tampered)
            .expect("offer");
        assert!(matches!(
            only_decision(&again),
            SpecCandidateDecision::Rejected {
                bundle_hash: Some(_),
                reason: SpecCandidateRejection::Quarantined,
                quarantined: false,
            }
        ));
    }

    #[test]
    fn regressing_equal_and_crossing_candidates_are_retained() {
        let id = identity("mono");
        let mut resolver = new_resolver();
        let req = SpecResolutionRequest::new(id.clone());
        let v2 = honest(&id, 80, 64, b"\xc3");
        resolver
            .offer_wire_candidate(&req, &v2.to_wire_bytes().expect("wire"))
            .expect("v2");
        for (step, stack, art) in [
            (150u64, 64u64, &b"\x90\xc3"[..]),
            (80, 64, &b"\x66\x90\xc3"[..]),
            (40, 256, &b"\x0f\x1f\x00\xc3"[..]),
        ] {
            let cand = honest(&id, step, stack, art);
            let out = resolver
                .offer_wire_candidate(&req, &cand.to_wire_bytes().expect("wire"))
                .expect("offer");
            assert!(
                matches!(
                    only_decision(&out),
                    SpecCandidateDecision::RetainedCurrent {
                        bundle_hash: _,
                        current_artifact: _,
                        candidate_artifact: _,
                        current_rank: _,
                        candidate_rank: _,
                    }
                ),
                "{out:?}"
            );
            assert_eq!(
                out.resolved.expect("slot").artifact_blake3,
                *v2.artifact_blake3()
            );
        }
    }

    #[test]
    fn forged_cost_claim_and_unverified_bundle_are_rejected() {
        let id = identity("forged");
        let mut resolver = new_resolver();
        let req = SpecResolutionRequest::new(id.clone());
        let forged = bundle_for(&id, (10, 32), Some((200, 128)), b"\xc3");
        let out = resolver
            .offer_wire_candidate(&req, &forged.to_wire_bytes().expect("wire"))
            .expect("offer");
        match only_decision(&out) {
            SpecCandidateDecision::Rejected {
                bundle_hash: Some(_),
                reason:
                    SpecCandidateRejection::ForgedCostClaim {
                        claimed_step_bound: 10,
                        proven_step_bound_at_min: 200,
                        claimed_stack_bytes: 32,
                        proven_stack_bytes: 128,
                    },
                quarantined: true,
            } => {}
            other => panic!("expected forged cost rejection, got {other:?}"),
        }
        let unverified = bundle_for(&id, (5, 8), None, b"\xcc");
        let out = resolver
            .offer_wire_candidate(&req, &unverified.to_wire_bytes().expect("wire"))
            .expect("offer");
        assert_eq!(
            only_decision(&out)
                .rejection()
                .map(SpecCandidateRejection::code),
            Some("E_SPEC_VERIFIER_REJECTED")
        );
        assert!(out.resolved.is_none());
        assert!(!out.zero_caller_hash_churn, "nothing resolved");
        assert_eq!(resolver.quarantined_count(), 2);
    }

    #[test]
    fn corrupted_transfer_never_quarantines_honest_hash() {
        let id = identity("corrupt");
        let store = MemStore {
            blobs: Mutex::default(),
            docs: Mutex::default(),
            corrupt_reads: true,
        };
        let v1 = honest(&id, 200, 128, b"\xc3");
        let hash = store.publish(&v1);
        let mut resolver = new_resolver();
        let req = SpecResolutionRequest::new(id.clone());
        let src = [SpecCandidateSource::new(
            CandidateSource::LiveIrohPeer,
            &store,
            &store,
        )];
        let out = resolver.resolve(&req, &src).expect("resolve");
        assert_eq!(
            only_decision(&out)
                .rejection()
                .map(SpecCandidateRejection::code),
            Some("E_SPEC_BLOB_INTEGRITY_MISMATCH")
        );
        assert!(!resolver.is_quarantined(&id, &hash));
    }

    #[test]
    fn cross_spec_quarantine_is_scoped_and_never_censors_honest_identity() {
        let id_a = identity("alpha");
        let id_b = identity("beta");
        let honest_b = honest(&id_b, 90, 64, b"\x31\xc0\xc3");
        let wire_b = honest_b.to_wire_bytes().expect("wire");
        let hash_b = BundleHash::of_bytes(&wire_b);

        // Adversarial peer serves honest `id_b` bundle under a spoofed index key for `id_a`.
        let hostile_store = MemStore::default();
        let stored_hash = hostile_store.put_blob(&wire_b).expect("put blob");
        assert_eq!(stored_hash, hash_b);
        hostile_store
            .publish_entry(DocIndexEntry {
                key: DocKey::Impl {
                    abi_id: id_a.abi_id().clone(),
                    artifact_blake3: honest_b.artifact_blake3().clone(),
                },
                author: crate::core::AuthorId::parse("spoof-peer").expect("author"),
                blob_hash: hash_b.clone(),
                claimed_len: wire_b.len() as u64,
            })
            .expect("publish spoofed entry");

        let honest_store = MemStore::default();
        honest_store.publish(&honest_b);

        let mut resolver = new_resolver();
        let req_a = SpecResolutionRequest::new(id_a.clone());
        let hostile_src = [SpecCandidateSource::new(
            CandidateSource::LiveIrohPeer,
            &hostile_store,
            &hostile_store,
        )];

        // Resolving `id_a` rejects + quarantines `(id_a, hash_b)` with E_SPEC_MISMATCH.
        let out_a = resolver.resolve(&req_a, &hostile_src).expect("resolve a");
        match only_decision(&out_a) {
            SpecCandidateDecision::Rejected {
                bundle_hash: Some(h),
                reason,
                quarantined: true,
            } => {
                assert_eq!(h, &hash_b);
                assert_eq!(reason.code(), "E_SPEC_MISMATCH");
            }
            other => panic!("expected quarantined E_SPEC_MISMATCH for id_a, got {other:?}"),
        }
        assert!(resolver.is_quarantined(&id_a, &hash_b));
        assert!(
            !resolver.is_quarantined(&id_b, &hash_b),
            "quarantine for id_a must never poison honest id_b"
        );

        // Re-resolving `id_a` short-circuits via the scoped quarantine.
        let out_a2 = resolver
            .resolve(&req_a, &hostile_src)
            .expect("re-resolve a");
        assert_eq!(
            only_decision(&out_a2)
                .rejection()
                .map(SpecCandidateRejection::code),
            Some("E_SPEC_QUARANTINED")
        );

        // Resolving `id_b` on the SAME SpecResolver MUST still admit `honest_b` cleanly!
        let req_b = SpecResolutionRequest::new(id_b.clone());
        let honest_src = [SpecCandidateSource::new(
            CandidateSource::LiveIrohPeer,
            &honest_store,
            &honest_store,
        )];
        let out_b = resolver.resolve(&req_b, &honest_src).expect("resolve b");
        match only_decision(&out_b) {
            SpecCandidateDecision::InstalledInitial {
                bundle_hash,
                artifact_blake3,
                rank,
            } => {
                assert_eq!(bundle_hash, &hash_b);
                assert_eq!(artifact_blake3, honest_b.artifact_blake3());
                assert_eq!(*rank, SpecRank::new(90, 64));
            }
            other => panic!("honest id_b bundle must not be censored, got {other:?}"),
        }
        assert!(out_b.zero_caller_hash_churn);
        assert_eq!(
            out_b.resolved.expect("resolved b").artifact_blake3,
            *honest_b.artifact_blake3()
        );
    }

    #[test]
    fn abi_pin_and_slot_identity_conflicts_fail_closed() {
        let id = identity("pin");
        let mut resolver = new_resolver();
        resolver
            .offer_wire_candidate(
                &SpecResolutionRequest::new(id.clone()),
                &honest(&id, 80, 64, b"\xc3").to_wire_bytes().expect("wire"),
            )
            .expect("install");
        let alias = SpecIdentity::new(
            identity("alias").spec_id().clone(),
            id.contract_id().clone(),
            id.abi_id().clone(),
        );
        let err = resolver
            .resolve(&SpecResolutionRequest::new(alias.clone()), &[])
            .expect_err("pin conflict");
        assert!(matches!(
            err,
            SpecResolverError::AbiPinConflict {
                pinned: _,
                requested: _
            }
        ));
        let fresh = new_resolver();
        assert!(fresh.current(&alias).expect("empty").is_none());
        assert!(matches!(
            resolver.current(&alias),
            Err(SpecResolverError::SlotIdentityConflict {
                expected: _,
                actual: _
            })
        ));
    }
}
