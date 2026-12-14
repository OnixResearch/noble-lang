#![forbid(unsafe_code)]
//! Zero-POSIX `#![no_std]` + `alloc` Hexagonal Slot Storage Port & Zero-Trust Slot Controller.
//!
//! Decouples Noble's zero-trust admission, contract freeze, content-addressed blob storage,
//! and 3-step auto-optimization hot-swap (`Eligibility -> Preference -> Binding`) from POSIX
//! filesystems so the exact same verified admission pipeline executes identically on:
//! - Bare-metal Ring-0 unikernels (`x86_64-unknown-none`, `aarch64-unknown-none`)
//! - UEFI / Wasm / in-memory sandboxes (`InMemorySlotStorage`)
//! - Crash-safe local disk stores (`LocalOfflineStore` when `feature = "std"` is enabled)
//!
//! Structural TCB invariants:
//! - Strict `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`.
//! - Typed cryptographic keys ONLY (`ContractId`, `AbiId`, `Blake3Hex32`) — ZERO filesystem paths.
//! - ZERO `Deserialize` on proof witnesses (`AdmissionReceipt`, `VerifiedImplSlot`,
//!   `InstalledSlotReceipt`) and ZERO `..` struct wildcards in digest/binding/admission.

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::core::{
    select_preferred_slot, validate_and_bind_linked_layout, AbiId, AdmissionReceipt,
    AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32, ContractEntry, ContractId, CoreError,
    EligibilityRejection, HeuristicBenchmark, ImplBundle, InstalledSlotReceipt, LinkedLayoutSpec,
    PreferenceDecision, SelectionBasis, SlotSelectionPolicy, SwapOutcome, SyncRejectionReason,
    VerifiedImplSlot, E_STORE_CONTRACT_OR_ABI_MISMATCH, E_STORE_LEAKAGE_POLICY_UNMET,
    E_STORE_STACK_CAPACITY_EXCEEDED, MAX_BUNDLE_BYTES,
};

/// Canonical contract record stored by [`SlotStoragePort`].
///
/// Alias to the private-field, BLAKE3-verified [`ContractEntry`] so zero-POSIX ports
/// and host-disk stores share one canonical semantic contract representation.
pub type ContractStoreEntry = ContractEntry;

/// Hard capacity cap on frozen contracts stored in [`InMemorySlotStorage`].
pub const MAX_IN_MEMORY_CONTRACTS: usize = 4096;
/// Hard capacity cap on content-addressed blobs stored in [`InMemorySlotStorage`].
pub const MAX_IN_MEMORY_BLOBS: usize = 4096;
/// Hard capacity cap on active ABI slots stored in [`InMemorySlotStorage`].
pub const MAX_IN_MEMORY_SLOTS: usize = 4096;

/// Closed error enum for zero-POSIX [`SlotStoragePort`] and [`ZeroTrustSlotController`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoreError {
    /// Content-addressed blob failed `BLAKE3(bytes) == expected_digest` verification (fail-closed).
    BlobDigestMismatch {
        expected: Blake3Hex32,
        actual: Blake3Hex32,
    },
    /// Blob size exceeded `MAX_BUNDLE_BYTES`.
    BlobTooLarge { actual: usize, max: usize },
    /// Bounded collection capacity exceeded.
    CapacityExceeded { kind: &'static str, max: usize },
    /// Attempted to overwrite an already-frozen `ContractId` with a conflicting entry.
    ContractAlreadyFrozenConflict {
        contract_id: ContractId,
        existing_blake3: Blake3Hex32,
        incoming_blake3: Blake3Hex32,
    },
    /// Required frozen `ContractId` was not found in the storage port.
    ContractNotFound(ContractId),
    /// Core validation, eligibility, layout binding, or wire error.
    Core(CoreError),
    /// Zero-trust verifier or admission witness rejection.
    AdmissionRejected(SyncRejectionReason),
    /// Backing storage implementation error.
    Storage(String),
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BlobDigestMismatch { expected, actual } => write!(
                f,
                "blob BLAKE3 digest mismatch: expected={}, actual={}",
                expected.to_hex(),
                actual.to_hex()
            ),
            Self::BlobTooLarge { actual, max } => {
                write!(f, "blob size {actual} exceeds maximum {max} bytes")
            }
            Self::CapacityExceeded { kind, max } => {
                write!(f, "storage capacity exceeded for `{kind}` (max {max})")
            }
            Self::ContractAlreadyFrozenConflict {
                contract_id,
                existing_blake3,
                incoming_blake3,
            } => write!(
                f,
                "contract `{}` is already frozen with entry_blake3={} (cannot overwrite with {})",
                contract_id.to_hex(),
                existing_blake3.to_hex(),
                incoming_blake3.to_hex()
            ),
            Self::ContractNotFound(contract_id) => {
                write!(f, "frozen contract `{}` not found", contract_id.to_hex())
            }
            Self::Core(err) => write!(f, "{err}"),
            Self::AdmissionRejected(reason) => write!(f, "admission rejected: {reason:?}"),
            Self::Storage(msg) => write!(f, "storage error: {msg}"),
        }
    }
}

impl core::error::Error for StoreError {}

impl From<CoreError> for StoreError {
    fn from(err: CoreError) -> Self {
        Self::Core(err)
    }
}

impl From<SyncRejectionReason> for StoreError {
    fn from(reason: SyncRejectionReason) -> Self {
        Self::AdmissionRejected(reason)
    }
}

/// Pure zero-POSIX hexagonal storage port strictly keyed by typed cryptographic identities
/// (`ContractId`, `AbiId`, `Blake3Hex32`).
///
/// Implementations MUST NEVER expose filesystem paths through this boundary and MUST
/// verify content integrity fail-closed before persisting blobs.
pub trait SlotStoragePort {
    /// Freeze/persist a validated contract entry keyed strictly by `entry.contract_id()`.
    ///
    /// Re-inserting an identical contract is idempotent; overwriting an already-frozen
    /// `ContractId` with a different entry MUST fail closed with
    /// [`StoreError::ContractAlreadyFrozenConflict`].
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError>;

    /// Look up a frozen contract entry strictly by `ContractId`.
    fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError>;

    /// Persist `bytes` under `expected_digest` ONLY AFTER verifying
    /// `Blake3Hex32::of_bytes(bytes) == *expected_digest`.
    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError>;

    /// Fetch raw bytes by typed `Blake3Hex32` digest, verifying content integrity on read.
    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError>;

    /// Read the currently active admitted [`VerifiedImplSlot`] for `abi_id`, if present.
    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError>;

    /// Atomically commit an admitted [`VerifiedImplSlot`] for `slot.abi_id()`.
    fn commit_slot_atomic(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError>;
}

/// Pure `#![no_std]` + `alloc` in-memory [`SlotStoragePort`] suitable for bare-metal RAM,
/// Ring-0 unikernels, UEFI, Wasm, and deterministic unit verification (zero OS syscalls).
#[derive(Debug, Clone, Default)]
pub struct InMemorySlotStorage {
    contracts: BTreeMap<ContractId, ContractStoreEntry>,
    blobs: BTreeMap<Blake3Hex32, Vec<u8>>,
    active_slots: BTreeMap<AbiId, VerifiedImplSlot>,
}

impl InMemorySlotStorage {
    /// Create an empty bounded in-memory slot storage.
    pub fn new() -> Self {
        Self {
            contracts: BTreeMap::new(),
            blobs: BTreeMap::new(),
            active_slots: BTreeMap::new(),
        }
    }

    pub fn contract_count(&self) -> usize {
        self.contracts.len()
    }

    pub fn blob_count(&self) -> usize {
        self.blobs.len()
    }

    pub fn slot_count(&self) -> usize {
        self.active_slots.len()
    }

    pub fn list_slots(&self) -> Vec<VerifiedImplSlot> {
        self.active_slots.values().cloned().collect()
    }
}

impl SlotStoragePort for InMemorySlotStorage {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        let cid = entry.contract_id();
        if let Some(existing) = self.contracts.get(cid) {
            if existing == entry {
                return Ok(());
            }
            return Err(StoreError::ContractAlreadyFrozenConflict {
                contract_id: cid.clone(),
                existing_blake3: existing.entry_blake3().clone(),
                incoming_blake3: entry.entry_blake3().clone(),
            });
        }
        if self.contracts.len() >= MAX_IN_MEMORY_CONTRACTS {
            return Err(StoreError::CapacityExceeded {
                kind: "contracts",
                max: MAX_IN_MEMORY_CONTRACTS,
            });
        }
        self.contracts.insert(cid.clone(), entry.clone());
        Ok(())
    }

    fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        Ok(self.contracts.get(contract_id).cloned())
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        if bytes.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        let actual = Blake3Hex32::of_bytes(bytes);
        if &actual != expected_digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_digest.clone(),
                actual,
            });
        }
        if self.blobs.contains_key(expected_digest) {
            return Ok(());
        }
        if self.blobs.len() >= MAX_IN_MEMORY_BLOBS {
            return Err(StoreError::CapacityExceeded {
                kind: "blobs",
                max: MAX_IN_MEMORY_BLOBS,
            });
        }
        self.blobs.insert(expected_digest.clone(), bytes.to_vec());
        Ok(())
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        match self.blobs.get(digest) {
            None => Ok(None),
            Some(bytes) => {
                let actual = Blake3Hex32::of_bytes(bytes);
                if &actual != digest {
                    return Err(StoreError::BlobDigestMismatch {
                        expected: digest.clone(),
                        actual,
                    });
                }
                Ok(Some(bytes.clone()))
            }
        }
    }

    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        Ok(self.active_slots.get(abi_id).cloned())
    }

    fn commit_slot_atomic(&mut self, slot: VerifiedImplSlot) -> Result<(), StoreError> {
        let actual = Blake3Hex32::of_bytes(slot.artifact_bytes());
        if &actual != slot.artifact_blake3() {
            return Err(StoreError::BlobDigestMismatch {
                expected: slot.artifact_blake3().clone(),
                actual,
            });
        }
        let abi_id = slot.abi_id().clone();
        if !self.active_slots.contains_key(&abi_id) && self.active_slots.len() >= MAX_IN_MEMORY_SLOTS
        {
            return Err(StoreError::CapacityExceeded {
                kind: "slots",
                max: MAX_IN_MEMORY_SLOTS,
            });
        }
        self.active_slots.insert(abi_id, slot);
        Ok(())
    }
}

/// Pure `#![no_std]` + `alloc` zero-trust slot admission & auto-optimization controller
/// backed by any [`SlotStoragePort`].
///
/// Enforces the exact 3-step zero-trust pipeline with ZERO OS syscalls:
/// 1. **Eligibility:** `SlotSelectionPolicy::check_eligible` + frozen contract consistency check.
/// 2. **Preference:** `select_preferred_slot` (`compare_bounds` over comparable `ProvenBound`s,
///    or explicit zero-proof `HeuristicBenchmark` tie-break only when allowed by policy).
/// 3. **Binding:** `validate_and_bind_linked_layout` issuing a fresh artifact-bound
///    [`InstalledSlotReceipt`], followed by verified artifact blob persistence and atomic slot commit.
#[derive(Debug, Clone)]
pub struct ZeroTrustSlotController<S: SlotStoragePort> {
    storage: S,
    policy: SlotSelectionPolicy,
    layout: LinkedLayoutSpec,
    receipts: BTreeMap<AbiId, InstalledSlotReceipt>,
}

impl<S: SlotStoragePort> ZeroTrustSlotController<S> {
    /// Construct a controller with explicit selection policy and linked layout constraints.
    pub fn new(storage: S, policy: SlotSelectionPolicy, layout: LinkedLayoutSpec) -> Self {
        Self {
            storage,
            policy,
            layout,
            receipts: BTreeMap::new(),
        }
    }

    /// Construct a controller with the default offline linked layout spec.
    pub fn with_default_layout(storage: S, policy: SlotSelectionPolicy) -> Self {
        Self::new(storage, policy, LinkedLayoutSpec::default_for_offline_slot())
    }

    pub fn storage(&self) -> &S {
        &self.storage
    }

    pub fn storage_mut(&mut self) -> &mut S {
        &mut self.storage
    }

    pub fn into_storage(self) -> S {
        self.storage
    }

    pub fn policy(&self) -> &SlotSelectionPolicy {
        &self.policy
    }

    pub fn set_policy(&mut self, policy: SlotSelectionPolicy) {
        self.policy = policy;
    }

    pub fn layout(&self) -> &LinkedLayoutSpec {
        &self.layout
    }

    pub fn set_layout(&mut self, layout: LinkedLayoutSpec) {
        self.layout = layout;
    }

    pub fn current_receipt(&self, abi_id: &AbiId) -> Option<&InstalledSlotReceipt> {
        self.receipts.get(abi_id)
    }

    /// Freeze a validated contract entry into the backing [`SlotStoragePort`].
    pub fn freeze_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        self.storage.put_contract(entry)
    }

    /// Look up a frozen contract entry strictly by typed `ContractId`.
    pub fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.storage.get_contract(contract_id)
    }

    /// Persist a content-addressed blob only after verifying `BLAKE3(bytes) == expected_digest`.
    pub fn store_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        self.storage.put_blob_verified(expected_digest, bytes)
    }

    /// Load a verified content-addressed blob by typed `Blake3Hex32`.
    pub fn load_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        self.storage.get_blob(digest)
    }

    /// Read the currently active admitted [`VerifiedImplSlot`] for `abi_id`.
    pub fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        self.storage.read_active_slot(abi_id)
    }

    /// Verify a candidate [`ImplBundle`] through `verifier`, construct a sealed
    /// [`VerifiedImplSlot`], and execute the 3-step `Eligibility -> Preference -> Binding`
    /// install/hot-swap pipeline atomically.
    pub fn verify_and_admit_bundle<V>(
        &mut self,
        bundle: ImplBundle,
        verifier: &V,
    ) -> Result<SwapOutcome, StoreError>
    where
        V: AdmissionVerifierPort + ?Sized,
    {
        let receipt = match verifier.verify_bundle(&bundle) {
            AdmissionVerdict::Verified(r) => *r,
            AdmissionVerdict::ResearchOnly {
                code,
                reason,
                evidence: _,
            } => {
                return Err(StoreError::AdmissionRejected(
                    SyncRejectionReason::ResearchEvidenceOnly { code, reason },
                ));
            }
            AdmissionVerdict::Rejected { code, reason } => {
                return Err(StoreError::AdmissionRejected(
                    SyncRejectionReason::VerifierRejected { code, reason },
                ));
            }
        };
        self.admit_verified_bundle(bundle, receipt, None)
    }

    /// Verify raw untrusted wire bytes against `expected_bundle_digest`, parse the
    /// self-consistent [`ImplBundle`], verify it through `verifier`, and run the full
    /// 3-step `Eligibility -> Preference -> Binding` hot-swap pipeline.
    pub fn verify_and_admit_wire_bundle<V>(
        &mut self,
        expected_bundle_digest: &Blake3Hex32,
        raw_wire_bytes: &[u8],
        verifier: &V,
    ) -> Result<SwapOutcome, StoreError>
    where
        V: AdmissionVerifierPort + ?Sized,
    {
        if raw_wire_bytes.len() > MAX_BUNDLE_BYTES {
            return Err(StoreError::BlobTooLarge {
                actual: raw_wire_bytes.len(),
                max: MAX_BUNDLE_BYTES,
            });
        }
        let actual_digest = Blake3Hex32::of_bytes(raw_wire_bytes);
        if &actual_digest != expected_bundle_digest {
            return Err(StoreError::BlobDigestMismatch {
                expected: expected_bundle_digest.clone(),
                actual: actual_digest,
            });
        }
        let bundle = ImplBundle::from_wire_bytes(raw_wire_bytes)?;
        self.verify_and_admit_bundle(bundle, verifier)
    }

    /// Admit a bundle paired with an already-minted [`AdmissionReceipt`] (constructed solely
    /// from a Step 3 `AdmissionCapability`) and run 3-step `Eligibility -> Preference -> Binding`.
    pub fn admit_verified_bundle(
        &mut self,
        bundle: ImplBundle,
        receipt: AdmissionReceipt,
        heuristic: Option<HeuristicBenchmark>,
    ) -> Result<SwapOutcome, StoreError> {
        let verified_slot = VerifiedImplSlot::admit(bundle, receipt, heuristic)?;
        self.admit_and_swap_slot(verified_slot)
    }

    /// Execute the full 3-step `Eligibility -> Preference -> Binding` hot-swap pipeline
    /// against an admitted [`VerifiedImplSlot`] and commit atomically via [`SlotStoragePort`].
    pub fn admit_and_swap_slot(
        &mut self,
        slot: VerifiedImplSlot,
    ) -> Result<SwapOutcome, StoreError> {
        // Step 1a: Caller policy eligibility (contract, ABI, stack, ISA, budget, domain, leakage).
        self.policy
            .check_eligible(&slot)
            .map_err(CoreError::EligibilityRejected)?;

        // Step 1b: If the candidate's ContractId is frozen in storage, enforce frozen-contract
        // invariants fail-closed (spec_id, abi_id, max_stack_bytes, required_leakage_policy).
        if let Some(frozen) = self.storage.get_contract(slot.contract_id())? {
            check_slot_against_frozen_contract(&slot, &frozen)
                .map_err(CoreError::EligibilityRejected)?;
        }

        // Step 2: Preference comparison against the currently active slot (if any).
        let abi_id = slot.abi_id().clone();
        let current = self.storage.read_active_slot(&abi_id)?;
        let basis = match &current {
            None => SelectionBasis::InitialInstall,
            Some(incumbent) => match select_preferred_slot(&self.policy, incumbent, &slot)
                .map_err(CoreError::EligibilityRejected)?
            {
                PreferenceDecision::PreferCandidate(b) => b,
                PreferenceDecision::RetainCurrent => {
                    return Ok(SwapOutcome::RetainedCurrent {
                        abi_id,
                        current_artifact: incumbent.artifact_blake3().clone(),
                        candidate_artifact: slot.artifact_blake3().clone(),
                    });
                }
            },
        };

        // Step 3: Binding (validate final linked layout & mint fresh artifact-bound receipt).
        let installed_receipt = validate_and_bind_linked_layout(&slot, &self.layout)?;

        // Step 4: Verify & store artifact bytes, then commit the active slot atomically.
        self.storage
            .put_blob_verified(slot.artifact_blake3(), slot.artifact_bytes())?;

        let new_artifact = slot.artifact_blake3().clone();
        let new_artifact_len = slot.artifact_bytes().len();
        let step_min = slot.proven_step_bound_at_min();
        let stack = slot.proven_stack_bytes();

        self.storage.commit_slot_atomic(slot)?;
        self.receipts
            .insert(abi_id.clone(), installed_receipt.clone());

        match current {
            None => Ok(SwapOutcome::InstalledInitial {
                abi_id,
                artifact_blake3: new_artifact,
                artifact_len: new_artifact_len,
                proven_step_bound_at_min: step_min,
                proven_stack_bytes: stack,
                installed_receipt: Box::new(installed_receipt),
            }),
            Some(previous) => Ok(SwapOutcome::HotSwapped {
                abi_id,
                previous_artifact: previous.artifact_blake3().clone(),
                previous_artifact_len: previous.artifact_bytes().len(),
                new_artifact,
                new_artifact_len,
                basis,
                installed_receipt: Box::new(installed_receipt),
            }),
        }
    }
}

fn check_slot_against_frozen_contract(
    slot: &VerifiedImplSlot,
    frozen: &ContractStoreEntry,
) -> Result<(), EligibilityRejection> {
    if slot.spec_id() != frozen.spec_id() {
        return Err(EligibilityRejection::new(
            E_STORE_CONTRACT_OR_ABI_MISMATCH,
            format!(
                "slot spec_id `{}` != frozen contract spec_id `{}`",
                slot.spec_id().to_hex(),
                frozen.spec_id().to_hex()
            ),
        ));
    }
    if slot.abi_id() != frozen.abi_id() {
        return Err(EligibilityRejection::new(
            E_STORE_CONTRACT_OR_ABI_MISMATCH,
            format!(
                "slot abi_id `{}` != frozen contract abi_id `{}`",
                slot.abi_id().to_hex(),
                frozen.abi_id().to_hex()
            ),
        ));
    }
    if slot.proven_stack_bytes() > frozen.max_stack_bytes() {
        return Err(EligibilityRejection::new(
            E_STORE_STACK_CAPACITY_EXCEEDED,
            format!(
                "slot proven_stack_bytes ({}) exceeds frozen contract max_stack_bytes ({})",
                slot.proven_stack_bytes(),
                frozen.max_stack_bytes()
            ),
        ));
    }
    if let Some(req_leak) = frozen.required_leakage_policy() {
        match &slot.established_properties().leakage {
            Some(ev) if ev.policy == req_leak => {}
            Some(ev) => {
                return Err(EligibilityRejection::new(
                    E_STORE_LEAKAGE_POLICY_UNMET,
                    format!(
                        "slot leakage policy `{}` != frozen contract policy `{}`",
                        ev.policy.as_str(),
                        req_leak.as_str()
                    ),
                ));
            }
            None => {
                return Err(EligibilityRejection::new(
                    E_STORE_LEAKAGE_POLICY_UNMET,
                    format!(
                        "slot lacks frozen contract required leakage policy `{}`",
                        req_leak.as_str()
                    ),
                ));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeSet;
    use alloc::string::ToString;
    use alloc::vec;
    use noble_verify_core::evidence::{
        AdapterSoundnessMeta, AdmissionCapability, CallerVisibleMemoryObligations,
        ConsumerAdmissionPolicy, EntryPreconditionWitness, EstablishedProperties,
        EvidenceIdentities, ExecutionModel, LeakagePolicyEvidence, LeakagePolicyKind, ProofScope,
        PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
        SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    };
    use noble_verify_core::resource_bound::{
        AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
        ResourceUnit,
    };
    use serde::{Deserialize, Serialize};

    use crate::core::{
        CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ContractEntryParams,
        ImplBundleParams, IsaTarget, PeakStackBinding, ProofContextId, SpecId, SwImportIdHex,
        E_STORE_ISA_UNSUPPORTED,
    };

    const WITNESS_DOMAIN: &[u8] = b"noble-zposix-storage-port-test-witness/v1\0";

    fn checker_digest() -> [u8; 32] {
        *blake3::hash(b"noble-zposix-pinned-checker/v1").as_bytes()
    }

    fn strict_policy() -> ConsumerAdmissionPolicy {
        ConsumerAdmissionPolicy::strict(checker_digest()).expect("strict policy")
    }

    fn packet_len_domain() -> InputDomain {
        let mut params = BTreeMap::new();
        params.insert(
            "n".to_string(),
            InputParamRange {
                min: 0,
                max: Some(1024),
            },
        );
        InputDomain::new("packet_len_u64_le_1024", params).expect("valid domain")
    }

    fn comparison_points() -> Vec<BTreeMap<String, u64>> {
        [0u64, 64, 1024]
            .into_iter()
            .map(|n| {
                let mut m = BTreeMap::new();
                m.insert("n".to_string(), n);
                m
            })
            .collect()
    }

    fn linear_step_bound(coeff: u64, offset: u64, thm_name: &str) -> ProvenBound {
        ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            packet_len_domain(),
            BoundExpr::Linear {
                coeff,
                var: "n".to_string(),
                offset,
            },
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            thm_name,
        )
        .expect("linear step bound")
    }

    fn const_stack_bound(stack_bytes: u64, thm_name: &str) -> ProvenBound {
        ProvenBound::new(
            ResourceUnit::StackBytes,
            InputDomain::new("unit_const", BTreeMap::new()).expect("const domain"),
            BoundExpr::Const(stack_bytes),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::StaticPeakStackBytes,
            thm_name,
        )
        .expect("const stack bound")
    }

    fn thm(name: &str) -> TheoremRef {
        TheoremRef::new(
            "ZeroPosixStoreProof",
            name,
            *blake3::hash(name.as_bytes()).as_bytes(),
        )
        .expect("theorem ref")
    }

    fn ids() -> (SpecId, ContractId, AbiId, SwImportIdHex, ProofContextId) {
        (
            SpecId::from_digest(Blake3Hex32::of_bytes(b"zposix-spec-1")),
            ContractId::from_digest(Blake3Hex32::of_bytes(b"zposix-contract-1")),
            AbiId::from_digest(Blake3Hex32::of_bytes(b"zposix-abi-1")),
            SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"zposix-sw-import-1")),
            ProofContextId::from_digest(Blake3Hex32::of_bytes(b"zposix-proof-ctx-1")),
        )
    }

    fn sample_contract(
        spec_id: SpecId,
        contract_id: ContractId,
        abi_id: AbiId,
        sw_import_id: SwImportIdHex,
        proof_context_id: ProofContextId,
        max_stack_bytes: u64,
        leakage: Option<LeakagePolicyKind>,
    ) -> ContractStoreEntry {
        ContractEntry::build(ContractEntryParams {
            spec_id,
            contract_id,
            abi_id,
            sw_import_id,
            proof_context_id,
            isa_required: IsaTarget::X86_64Baseline,
            max_stack_bytes,
            required_leakage_policy: leakage,
        })
        .expect("valid contract entry")
    }

    #[derive(Debug, Clone, Serialize, Deserialize)]
    struct TestWitnessPayload {
        claimed_artifact_blake3: String,
        step_coeff: u64,
        step_offset: u64,
        proven_stack_bytes: u64,
        leakage_policy: Option<String>,
        theorem_name: String,
        theorem_digest_hex: String,
        research_only: bool,
    }

    struct WitnessDigestArgs<'a> {
        spec_id: &'a SpecId,
        contract_id: &'a ContractId,
        abi_id: &'a AbiId,
        artifact_blake3: &'a Blake3Hex32,
        coeff: u64,
        offset: u64,
        stack_bytes: u64,
        leakage: Option<LeakagePolicyKind>,
    }

    fn derive_witness_digest(args: &WitnessDigestArgs<'_>) -> Blake3Hex32 {
        let WitnessDigestArgs {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            coeff,
            offset,
            stack_bytes,
            leakage,
        } = *args;
        let mut h = blake3::Hasher::new();
        h.update(WITNESS_DOMAIN);
        h.update(spec_id.as_digest().as_bytes());
        h.update(contract_id.as_digest().as_bytes());
        h.update(abi_id.as_digest().as_bytes());
        h.update(artifact_blake3.as_bytes());
        h.update(&coeff.to_le_bytes());
        h.update(&offset.to_le_bytes());
        h.update(&stack_bytes.to_le_bytes());
        let leak = leakage.map_or("none", LeakagePolicyKind::as_str);
        h.update(&(leak.len() as u64).to_le_bytes());
        h.update(leak.as_bytes());
        Blake3Hex32::from_bytes(*h.finalize().as_bytes())
    }

    struct CandidateBundleSpec<'a> {
        spec_id: &'a SpecId,
        contract_id: &'a ContractId,
        abi_id: &'a AbiId,
        isa_required: IsaTarget,
        artifact_bytes: Vec<u8>,
        claimed_step_bound: u64,
        claimed_stack_bytes: u64,
        proven_coeff: u64,
        proven_offset: u64,
        proven_stack_bytes: u64,
        leakage: Option<LeakagePolicyKind>,
        theorem_name: &'a str,
        research_only: bool,
    }

    fn build_candidate_bundle(spec: CandidateBundleSpec<'_>) -> ImplBundle {
        let CandidateBundleSpec {
            spec_id,
            contract_id,
            abi_id,
            isa_required,
            artifact_bytes,
            claimed_step_bound,
            claimed_stack_bytes,
            proven_coeff,
            proven_offset,
            proven_stack_bytes,
            leakage,
            theorem_name,
            research_only,
        } = spec;
        let art_b3 = Blake3Hex32::of_bytes(&artifact_bytes);
        let thm_digest = derive_witness_digest(&WitnessDigestArgs {
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3: &art_b3,
            coeff: proven_coeff,
            offset: proven_offset,
            stack_bytes: proven_stack_bytes,
            leakage,
        });
        let witness = TestWitnessPayload {
            claimed_artifact_blake3: art_b3.to_hex(),
            step_coeff: proven_coeff,
            step_offset: proven_offset,
            proven_stack_bytes,
            leakage_policy: leakage.map(|l| l.as_str().to_string()),
            theorem_name: theorem_name.to_string(),
            theorem_digest_hex: thm_digest.to_hex(),
            research_only,
        };
        let witness_payload = serde_json::to_string(&witness).expect("serialize test witness");
        ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required,
            claimed_step_bound,
            claimed_stack_bytes,
            artifact_bytes,
            witness_payload,
        })
        .expect("build candidate ImplBundle")
    }

    struct ZeroPosixTestVerifier {
        policy: ConsumerAdmissionPolicy,
    }

    impl AdmissionVerifierPort for ZeroPosixTestVerifier {
        fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
            let actual_art = Blake3Hex32::of_bytes(bundle.artifact_bytes());
            if &actual_art != bundle.artifact_blake3() {
                return AdmissionVerdict::Rejected {
                    code: "E_ADV_ARTIFACT_BYTES_TAMPERED".to_string(),
                    reason: "artifact bytes hash mismatch".to_string(),
                };
            }
            let witness: TestWitnessPayload = match serde_json::from_str(bundle.witness_payload()) {
                Ok(w) => w,
                Err(e) => {
                    return AdmissionVerdict::Rejected {
                        code: "E_ADV_MALFORMED_WITNESS".to_string(),
                        reason: format!("witness JSON parse failed: {e}"),
                    };
                }
            };
            let claimed_art = match Blake3Hex32::parse_hex(&witness.claimed_artifact_blake3) {
                Ok(h) => h,
                Err(e) => {
                    return AdmissionVerdict::Rejected {
                        code: "E_ADV_ARTIFACT_BYTES_TAMPERED".to_string(),
                        reason: e.to_string(),
                    };
                }
            };
            if claimed_art != actual_art {
                return AdmissionVerdict::Rejected {
                    code: "E_ADV_ARTIFACT_BYTES_TAMPERED".to_string(),
                    reason: "witness artifact_blake3 disagrees with code bytes".to_string(),
                };
            }
            let leakage = match witness.leakage_policy.as_deref() {
                None => None,
                Some("ct_control_and_address") => {
                    Some(LeakagePolicyKind::ConstantTimeControlAndAddress)
                }
                Some("ct_full_microarch_fence") => {
                    Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence)
                }
                Some(other) => {
                    return AdmissionVerdict::Rejected {
                        code: "E_ADV_UNKNOWN_LEAKAGE".to_string(),
                        reason: format!("unknown leakage policy `{other}`"),
                    };
                }
            };
            let expected_digest = derive_witness_digest(&WitnessDigestArgs {
                spec_id: bundle.spec_id(),
                contract_id: bundle.contract_id(),
                abi_id: bundle.abi_id(),
                artifact_blake3: &actual_art,
                coeff: witness.step_coeff,
                offset: witness.step_offset,
                stack_bytes: witness.proven_stack_bytes,
                leakage,
            });
            let declared_digest = match Blake3Hex32::parse_hex(&witness.theorem_digest_hex) {
                Ok(d) => d,
                Err(e) => {
                    return AdmissionVerdict::Rejected {
                        code: "E_ADV_THEOREM_DIGEST_INVALID".to_string(),
                        reason: e.to_string(),
                    };
                }
            };
            if declared_digest != expected_digest {
                return AdmissionVerdict::Rejected {
                    code: "E_ADV_THEOREM_DIGEST_FORGED".to_string(),
                    reason: "forged theorem digest".to_string(),
                };
            }

            let step_bound =
                linear_step_bound(witness.step_coeff, witness.step_offset, &witness.theorem_name);
            let stack_bound = const_stack_bound(witness.proven_stack_bytes, "stack_bound_thm");

            let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
            let art_bytes = *actual_art.as_bytes();
            let mut stmt_in = Vec::with_capacity(64);
            stmt_in.extend_from_slice(&spec_bytes);
            stmt_in.extend_from_slice(&art_bytes);
            let stmt_b3 = *blake3::hash(&stmt_in).as_bytes();
            let authority = self
                .policy
                .mint_verified_authority(stmt_b3)
                .expect("mint consumer authority");

            let exec_bound = if witness.research_only {
                ResourceEvidence::NotEstablished
            } else {
                ResourceEvidence::proven(step_bound)
            };

            let ev = ResearchEvidence::new(
                EvidenceIdentities {
                    kernel_name: "zposix_kernel".to_string(),
                    artifact_blake3: art_bytes,
                    source_ssa_blake3: *blake3::hash(b"zposix_ssa").as_bytes(),
                    spec_id: Some(spec_bytes),
                    checker_digest: checker_digest(),
                    statement_authority: authority,
                },
                ExecutionModel::X86_64StoreWorld,
                ProofScope::UnboundedSymbolic,
                AdapterSoundnessMeta {
                    stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                    entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry_inhabited")),
                    resource_observer: ResourceObserverKind::ConcreteComputable,
                },
                EstablishedProperties {
                    return_value: PropertyStatus::Established(thm("ret_val")),
                    final_memory: CallerVisibleMemoryObligations {
                        output_bytes_match_source: PropertyStatus::Established(thm("out_bytes")),
                        preservation_outside_write_footprint: PropertyStatus::Established(thm(
                            "frame_pres",
                        )),
                        private_frame_extent: PropertyStatus::Established(thm("priv_frame")),
                        stack_safety: PropertyStatus::Established(thm("stack_safe")),
                        return_slot_integrity: PropertyStatus::Established(thm("ret_slot")),
                        region_frame_disjointness: PropertyStatus::Established(thm("reg_disj")),
                        stack_bound: PropertyStatus::Established(stack_bound.clone()),
                    },
                    spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                        spec_id: spec_bytes,
                        behavioral_spec_ref: thm("spec_agree"),
                    }),
                    termination: PropertyStatus::Established(thm("terminates")),
                    execution_bound: exec_bound,
                    access_safety: PropertyStatus::Established(thm("access_safe")),
                    abi_restoration: PropertyStatus::Established(thm("abi_restore")),
                    leakage: leakage.map(|kind| LeakagePolicyEvidence {
                        policy: kind,
                        theorem_ref: thm("ct_leakage"),
                    }),
                },
            )
            .expect("construct research evidence");

            let profile = if leakage.is_some() {
                ReleaseProfile::SecretHandlingExecution
            } else {
                ReleaseProfile::CallableCallee
            };

            let cap: AdmissionCapability = match self.policy.authorize(&ev, profile) {
                Ok(c) => c,
                Err(err) => {
                    return AdmissionVerdict::ResearchOnly {
                        code: err.code.to_string(),
                        reason: err.message,
                        evidence: Box::new(ev),
                    };
                }
            };

            let callee_binding = match PeakStackBinding::new(
                "peakStackSWLinkedCalleeInclusiveFn",
                witness.proven_stack_bytes,
            )
            .and_then(|peak_stack_fn| {
                CalleeBindingRecord::new(CalleeBindingParams {
                    entry_precondition: "SWEntryPreSat zposixEntry".to_string(),
                    target_offset: 0,
                    callee_bytes_blake3: actual_art.clone(),
                    contract_id: bundle.contract_id().clone(),
                    exec_fn: "ExecStoreWorldLinked".to_string(),
                    peak_stack_fn,
                    transitive_deps: Vec::new(),
                })
            }) {
                Ok(cb) => cb,
                Err(e) => {
                    return AdmissionVerdict::Rejected {
                        code: "E_ADV_CALLEE_BINDING".to_string(),
                        reason: e.to_string(),
                    };
                }
            };

            match AdmissionReceipt::from_capability(
                &cap,
                CertifiedCheckerMetadata {
                    spec_id: bundle.spec_id().clone(),
                    contract_id: bundle.contract_id().clone(),
                    abi_id: bundle.abi_id().clone(),
                    bundle_blake3: bundle.bundle_blake3().clone(),
                    required_isa: bundle.isa_required(),
                    proven_stack_bound: stack_bound,
                    callee_binding,
                    checker_summary: "zposix-capability-certified".to_string(),
                },
            ) {
                Ok(rcpt) => AdmissionVerdict::Verified(Box::new(rcpt)),
                Err(e) => AdmissionVerdict::Rejected {
                    code: "E_ADV_RECEIPT_FAILED".to_string(),
                    reason: e.to_string(),
                },
            }
        }
    }

    #[test]
    fn zero_posix_contract_freeze_and_conflict_rejection() {
        let (spec_id, contract_id, abi_id, sw_import_id, proof_context_id) = ids();
        let contract = sample_contract(
            spec_id.clone(),
            contract_id.clone(),
            abi_id.clone(),
            sw_import_id.clone(),
            proof_context_id.clone(),
            512,
            Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
        );

        let mut storage = InMemorySlotStorage::new();
        assert_eq!(storage.get_contract(&contract_id).expect("query"), None);

        // Freeze contract cleanly.
        storage.put_contract(&contract).expect("freeze contract");
        assert_eq!(storage.contract_count(), 1);
        assert_eq!(
            storage.get_contract(&contract_id).expect("read frozen"),
            Some(contract.clone())
        );

        // Idempotent re-put of the exact same frozen contract succeeds.
        storage
            .put_contract(&contract)
            .expect("idempotent re-freeze succeeds");
        assert_eq!(storage.contract_count(), 1);

        // Attempt to overwrite frozen contract_id with different max_stack_bytes MUST fail closed!
        let conflicting = sample_contract(
            spec_id,
            contract_id.clone(),
            abi_id,
            sw_import_id,
            proof_context_id,
            1024,
            Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
        );
        let err = storage
            .put_contract(&conflicting)
            .expect_err("overwriting frozen contract must fail closed");
        match err {
            StoreError::ContractAlreadyFrozenConflict {
                contract_id: cid,
                existing_blake3,
                incoming_blake3,
            } => {
                assert_eq!(cid, contract_id);
                assert_eq!(&existing_blake3, contract.entry_blake3());
                assert_eq!(&incoming_blake3, conflicting.entry_blake3());
                assert_ne!(existing_blake3, incoming_blake3);
            }
            other => panic!("expected ContractAlreadyFrozenConflict, got {other:?}"),
        }
        // Original frozen contract remains intact.
        assert_eq!(
            storage.get_contract(&contract_id).expect("still intact"),
            Some(contract)
        );
    }

    #[test]
    fn zero_posix_blob_tamper_and_oversize_rejection() {
        let mut storage = InMemorySlotStorage::new();
        let payload = b"noble-zero-posix-verified-machine-code-bytes".to_vec();
        let digest = Blake3Hex32::of_bytes(&payload);

        // 1-bit tampered payload MUST be rejected BEFORE storing.
        let mut tampered = payload.clone();
        tampered[0] ^= 0x01;
        let actual_tampered = Blake3Hex32::of_bytes(&tampered);
        let err = storage
            .put_blob_verified(&digest, &tampered)
            .expect_err("1-bit tampered blob must fail closed");
        assert_eq!(
            err,
            StoreError::BlobDigestMismatch {
                expected: digest.clone(),
                actual: actual_tampered,
            }
        );
        assert_eq!(storage.blob_count(), 0);
        assert_eq!(storage.get_blob(&digest).expect("query missing"), None);

        // Valid payload stores and round-trips cleanly.
        storage
            .put_blob_verified(&digest, &payload)
            .expect("verified blob store succeeds");
        assert_eq!(storage.blob_count(), 1);
        assert_eq!(
            storage.get_blob(&digest).expect("read verified blob"),
            Some(payload)
        );

        // Oversized payload fails closed before storing.
        let oversized = vec![0x90u8; MAX_BUNDLE_BYTES + 1];
        let oversized_digest = Blake3Hex32::of_bytes(&oversized);
        let err = storage
            .put_blob_verified(&oversized_digest, &oversized)
            .expect_err("oversized blob must fail closed");
        assert_eq!(
            err,
            StoreError::BlobTooLarge {
                actual: MAX_BUNDLE_BYTES + 1,
                max: MAX_BUNDLE_BYTES,
            }
        );
    }

    #[test]
    fn zero_posix_auto_opt_hot_swap_v1_to_v2_and_adversarial_rejections() {
        let (spec_id, contract_id, abi_id, sw_import_id, proof_context_id) = ids();
        let frozen_contract = sample_contract(
            spec_id.clone(),
            contract_id.clone(),
            abi_id.clone(),
            sw_import_id,
            proof_context_id,
            256,
            Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
        );

        let mut supported_isas = BTreeSet::new();
        supported_isas.insert(IsaTarget::X86_64Baseline);
        supported_isas.insert(IsaTarget::X86_64Avx2);

        let policy = SlotSelectionPolicy {
            required_contract_id: Some(contract_id.clone()),
            required_abi_id: Some(abi_id.clone()),
            required_domain: Some(packet_len_domain()),
            comparison_points: comparison_points(),
            max_stack_bytes: 256,
            max_step_budget: Some(10_000),
            supported_isas,
            required_leakage_policy: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            required_exec_fn: Some("ExecStoreWorldLinked".to_string()),
            allow_heuristic_tiebreak: false,
        };

        let verifier = ZeroPosixTestVerifier {
            policy: strict_policy(),
        };
        let mut controller =
            ZeroTrustSlotController::with_default_layout(InMemorySlotStorage::new(), policy);

        // Step 1: Freeze contract with zero POSIX syscalls.
        controller
            .freeze_contract(&frozen_contract)
            .expect("freeze contract");
        assert_eq!(
            controller.get_contract(&contract_id).expect("read contract"),
            Some(frozen_contract)
        );

        // Step 2: Admit baseline impl_v1 (24 B, bound 4*n + 96, stack 128 B).
        let v1_bytes = vec![0x48u8; 24];
        let v1_bundle = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            artifact_bytes: v1_bytes.clone(),
            claimed_step_bound: 96,
            claimed_stack_bytes: 128,
            proven_coeff: 4,
            proven_offset: 96,
            proven_stack_bytes: 128,
            leakage: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            theorem_name: "impl_v1_bound",
            research_only: false,
        });
        let v1_art = v1_bundle.artifact_blake3().clone();
        let outcome_v1 = controller
            .verify_and_admit_bundle(v1_bundle, &verifier)
            .expect("impl_v1 initial install");
        match outcome_v1 {
            SwapOutcome::InstalledInitial {
                abi_id: installed_abi,
                artifact_blake3,
                artifact_len,
                proven_step_bound_at_min,
                proven_stack_bytes,
                installed_receipt,
            } => {
                assert_eq!(installed_abi, abi_id);
                assert_eq!(artifact_blake3, v1_art);
                assert_eq!(artifact_len, 24);
                assert_eq!(proven_step_bound_at_min, 96);
                assert_eq!(proven_stack_bytes, 128);
                assert_eq!(installed_receipt.artifact_blake3(), &v1_art);
            }
            other => panic!("expected InstalledInitial, got {other:?}"),
        }
        assert_eq!(
            controller.load_blob(&v1_art).expect("load v1 blob"),
            Some(v1_bytes)
        );

        // Step 3: Auto-opt hot-swap impl_v1 -> impl_v2 (different code size 10 B, strictly tighter 2*n + 32).
        let v2_bytes = vec![0xc3u8; 10];
        let v2_bundle = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Avx2,
            artifact_bytes: v2_bytes.clone(),
            claimed_step_bound: 32,
            claimed_stack_bytes: 96,
            proven_coeff: 2,
            proven_offset: 32,
            proven_stack_bytes: 96,
            leakage: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            theorem_name: "impl_v2_bound",
            research_only: false,
        });
        let v2_art = v2_bundle.artifact_blake3().clone();
        let v2_wire = v2_bundle.to_wire_bytes().expect("v2 wire");
        let v2_wire_digest = Blake3Hex32::of_bytes(&v2_wire);
        let outcome_v2 = controller
            .verify_and_admit_wire_bundle(&v2_wire_digest, &v2_wire, &verifier)
            .expect("impl_v2 hot-swap");
        let v2_receipt = match outcome_v2 {
            SwapOutcome::HotSwapped {
                abi_id: swapped_abi,
                previous_artifact,
                previous_artifact_len,
                new_artifact,
                new_artifact_len,
                basis,
                installed_receipt,
            } => {
                assert_eq!(swapped_abi, abi_id);
                assert_eq!(previous_artifact, v1_art);
                assert_eq!(previous_artifact_len, 24);
                assert_eq!(new_artifact, v2_art);
                assert_eq!(new_artifact_len, 10);
                assert_eq!(basis, SelectionBasis::ProvenStepBoundStrictlyTighter);
                assert_eq!(installed_receipt.artifact_blake3(), &v2_art);
                *installed_receipt
            }
            other => panic!("expected HotSwapped, got {other:?}"),
        };
        assert_eq!(
            controller.load_blob(&v2_art).expect("load v2 blob"),
            Some(v2_bytes.clone())
        );

        // Step 4: Non-improving slower impl_v3 (8*n + 128) retains impl_v2 cleanly.
        let v3_bundle = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            artifact_bytes: vec![0x90u8; 16],
            claimed_step_bound: 128,
            claimed_stack_bytes: 96,
            proven_coeff: 8,
            proven_offset: 128,
            proven_stack_bytes: 96,
            leakage: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            theorem_name: "impl_v3_slower",
            research_only: false,
        });
        let v3_art = v3_bundle.artifact_blake3().clone();
        let outcome_v3 = controller
            .verify_and_admit_bundle(v3_bundle, &verifier)
            .expect("slower candidate retains incumbent");
        assert_eq!(
            outcome_v3,
            SwapOutcome::RetainedCurrent {
                abi_id: abi_id.clone(),
                current_artifact: v2_art.clone(),
                candidate_artifact: v3_art,
            }
        );

        // Step 5: Fail-closed adversarial rejections (ALL must reject without disturbing impl_v2!):

        // (a) Faster candidate weakening leakage policy (ConstantTimeControlAndAddress < FullMicroarchFence).
        let adv_weak_leak = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            artifact_bytes: vec![0x01u8; 8],
            claimed_step_bound: 8,
            claimed_stack_bytes: 64,
            proven_coeff: 1,
            proven_offset: 8,
            proven_stack_bytes: 64,
            leakage: Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
            theorem_name: "adv_weak_leak",
            research_only: false,
        });
        let err = controller
            .verify_and_admit_bundle(adv_weak_leak, &verifier)
            .expect_err("weaker leakage policy must fail closed");
        match err {
            StoreError::Core(CoreError::EligibilityRejected(rej)) => {
                assert_eq!(rej.code, E_STORE_LEAKAGE_POLICY_UNMET);
            }
            other => panic!("expected E_STORE_LEAKAGE_POLICY_UNMET, got {other:?}"),
        }

        // (b) Faster step bound exceeding stack capacity (Eligibility strictly precedes Preference!).
        let adv_stack = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            artifact_bytes: vec![0x02u8; 8],
            claimed_step_bound: 4,
            claimed_stack_bytes: 512,
            proven_coeff: 1,
            proven_offset: 4,
            proven_stack_bytes: 512,
            leakage: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            theorem_name: "adv_stack_exceeded",
            research_only: false,
        });
        let err = controller
            .verify_and_admit_bundle(adv_stack, &verifier)
            .expect_err("stack-exceeding candidate must fail closed");
        match err {
            StoreError::Core(CoreError::EligibilityRejected(rej)) => {
                assert_eq!(rej.code, E_STORE_STACK_CAPACITY_EXCEEDED);
            }
            other => panic!("expected E_STORE_STACK_CAPACITY_EXCEEDED, got {other:?}"),
        }

        // (c) Claimed step bound strictly below proven bound (ClaimBelowProven).
        let adv_claim_below = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            artifact_bytes: vec![0x03u8; 8],
            claimed_step_bound: 1,
            claimed_stack_bytes: 64,
            proven_coeff: 1,
            proven_offset: 16,
            proven_stack_bytes: 64,
            leakage: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            theorem_name: "adv_claim_below",
            research_only: false,
        });
        let err = controller
            .verify_and_admit_bundle(adv_claim_below, &verifier)
            .expect_err("claimed step bound below proven must fail closed");
        assert!(matches!(
            err,
            StoreError::AdmissionRejected(SyncRejectionReason::ClaimBelowProven {
                field: "step_bound",
                claimed: 1,
                proven: 16,
            })
        ));

        // (d) 1-bit tampered wire bundle bytes rejected fail-closed by digest verification.
        let mut tampered_wire = v2_wire.clone();
        tampered_wire[0] ^= 0x01;
        let err = controller
            .verify_and_admit_wire_bundle(&v2_wire_digest, &tampered_wire, &verifier)
            .expect_err("1-bit tampered wire bundle must fail closed");
        assert!(matches!(
            err,
            StoreError::BlobDigestMismatch {
                expected: _,
                actual: _,
            }
        ));

        // (e) Bound-free ResearchOnly evidence rejected fail-closed.
        let adv_research = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Baseline,
            artifact_bytes: vec![0x04u8; 8],
            claimed_step_bound: 4,
            claimed_stack_bytes: 64,
            proven_coeff: 1,
            proven_offset: 4,
            proven_stack_bytes: 64,
            leakage: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            theorem_name: "adv_research_only",
            research_only: true,
        });
        let err = controller
            .verify_and_admit_bundle(adv_research, &verifier)
            .expect_err("ResearchOnly evidence must fail closed");
        assert!(matches!(
            err,
            StoreError::AdmissionRejected(SyncRejectionReason::ResearchEvidenceOnly {
                code: _,
                reason: _,
            })
        ));

        // (f) Unsupported ISA target rejected fail-closed.
        let adv_isa = build_candidate_bundle(CandidateBundleSpec {
            spec_id: &spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            isa_required: IsaTarget::X86_64Avx512,
            artifact_bytes: vec![0x05u8; 8],
            claimed_step_bound: 4,
            claimed_stack_bytes: 64,
            proven_coeff: 1,
            proven_offset: 4,
            proven_stack_bytes: 64,
            leakage: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
            theorem_name: "adv_avx512",
            research_only: false,
        });
        let err = controller
            .verify_and_admit_bundle(adv_isa, &verifier)
            .expect_err("unsupported ISA must fail closed");
        match err {
            StoreError::Core(CoreError::EligibilityRejected(rej)) => {
                assert_eq!(rej.code, E_STORE_ISA_UNSUPPORTED);
            }
            other => panic!("expected E_STORE_ISA_UNSUPPORTED, got {other:?}"),
        }

        // Verify impl_v2 and its installed receipt remain bit-for-bit untouched!
        let active = controller
            .read_active_slot(&abi_id)
            .expect("read active")
            .expect("impl_v2 must remain active");
        assert_eq!(active.artifact_blake3(), &v2_art);
        assert_eq!(active.artifact_bytes(), v2_bytes.as_slice());
        assert_eq!(controller.current_receipt(&abi_id), Some(&v2_receipt));
    }
}
