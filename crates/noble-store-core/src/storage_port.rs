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
        let actual = Blake3Hex32::of_bytes(bytes);
        if noble_verified_cores::store_core::check_blob_size_and_freeze(
            bytes.len() as u64,
            MAX_BUNDLE_BYTES as u64,
            &actual == expected_digest,
            false,
        )
        .is_err()
        {
            if bytes.len() > MAX_BUNDLE_BYTES {
                return Err(StoreError::BlobTooLarge {
                    actual: bytes.len(),
                    max: MAX_BUNDLE_BYTES,
                });
            }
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
        if noble_verified_cores::store_core::check_slot_hotswap_generation(
            0,
            1,
            &actual == slot.artifact_blake3(),
        )
        .is_err()
        {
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

