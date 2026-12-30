#![forbid(unsafe_code)]
//! Kernel-verified zero-reproof refinement cutoff (`ucm_verified_cutoff`).
//!
//! Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards, ZERO ambient I/O.
//!
//! Soundness & trust boundary:
//! - [`VerifiedRefinementCutoff`] has strictly private fields (`ZERO` `Deserialize`, `ZERO`
//!   `Default`) and is constructible ONLY from an already-minted [`NpkgV3Admitted`] or
//!   [`NpkgV3CodeBound`] witness plus matching raw `.npkg` v3 bytes whose header AND per-symbol
//!   proof entries match the exact `(spec_id, contract_id, abi_id, isa_profile)` with
//!   container-proven `proven_peak_stack_bytes <= baseline.peak_stack_bytes`.
//! - [`apply_verified_spec_cutoff`] grants true zero-reproof cutoff ONLY when
//!   `cutoff.witness_tier() == CutoffWitnessTier::Admitted` AND the caller carries an explicit
//!   [`AbstractSpecCallEdge`] matching `(spec_id, contract_id, abi_id, isa_profile)` whose
//!   `max_callee_stack_bytes >= cutoff.proven_peak_stack_bytes()` AND the caller is not
//!   transitively invalidated by another reproof-required callee.
//! - [`CutoffWitnessTier::CodeBound`] ALWAYS fails closed in [`apply_verified_spec_cutoff`]:
//!   it NEVER preserves `.npkg` v3 blobs and NEVER sets `zero_reproof_cutoff_achieved = true`.
//! - [`VerifiedCutoffOutcome::execution_admitted`] and [`CutoffEligibilityPlan::execution_admitted`]
//!   are structurally pinned to `false`: executable RX sealing remains strictly gated by typed
//!   Gate 17 `.npkg` v3 admission.

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3Admitted, NpkgV3CodeBound, NpkgV3SpecVerifiedView,
    NpkgV3StructuralView,
};

use crate::core::Blake3Hex32;
use crate::storage_port::StoreError;
use crate::ucm_namespace::{
    NamespaceSnapshot, TermBinding, UcmPath, E_UCM_TERM_NOT_FOUND, MAX_UCM_TERMS,
};

/// Canonical domain separator for [`VerifiedRefinementCutoff::cutoff_witness_digest`].
pub const VERIFIED_CUTOFF_DOMAIN: &[u8] = b"noble-ucm-verified-cutoff/v1\0";

/// Hard bound on abstract spec call edges processed in a single cutoff pass.
pub const MAX_ABSTRACT_CALL_EDGES: usize = 4_096;

/// Hard bound on BFS worklist visits during transitive descendant / reverse-dep traversal.
pub const MAX_CUTOFF_TRAVERSAL_STEPS: usize = 16_384;

/// Fail-closed error code: new witness or snapshot term `spec_id` disagrees with baseline.
pub const E_UCM_CUTOFF_SPEC_MISMATCH: &str = "E_UCM_CUTOFF_SPEC_MISMATCH";

/// Fail-closed error code: new witness `contract_id` disagrees with baseline.
pub const E_UCM_CUTOFF_CONTRACT_MISMATCH: &str = "E_UCM_CUTOFF_CONTRACT_MISMATCH";

/// Fail-closed error code: new witness `abi_id` disagrees with baseline.
pub const E_UCM_CUTOFF_ABI_MISMATCH: &str = "E_UCM_CUTOFF_ABI_MISMATCH";

/// Fail-closed error code: new witness proof-entry `isa_profile` disagrees with baseline.
pub const E_UCM_CUTOFF_ISA_MISMATCH: &str = "E_UCM_CUTOFF_ISA_MISMATCH";

/// Fail-closed error code: proven peak stack widened beyond consumer policy ceiling.
pub const E_UCM_CUTOFF_STACK_REGRESSION: &str = "E_UCM_CUTOFF_STACK_REGRESSION";

/// Fail-closed error code: supplied `.npkg` v3 witness or bytes failed verification checks.
pub const E_UCM_CUTOFF_INVALID_WITNESS: &str = "E_UCM_CUTOFF_INVALID_WITNESS";

/// Fail-closed error code: cutoff edge list or graph traversal exceeded hard capacity.
pub const E_UCM_CUTOFF_CAPACITY_EXCEEDED: &str = "E_UCM_CUTOFF_CAPACITY_EXCEEDED";

/// Fail-closed error code: abstract spec call edge is missing, self-referential, or non-caller.
pub const E_UCM_CUTOFF_INVALID_EDGE: &str = "E_UCM_CUTOFF_INVALID_EDGE";

/// Reason tag recorded when an abstract caller's stack budget is exceeded by the new callee.
pub const REASON_STACK_BUDGET_EXCEEDED: &str = "stack_budget_exceeded";

/// Reason tag recorded when a caller binds concrete callee bytes without an abstract spec edge.
pub const REASON_CONCRETE_BYTE_BOUND_CALLEE: &str = "concrete_byte_bound_callee";

/// Reason tag recorded when cutoff witness is `CodeBound` rather than fully authenticated `Admitted`.
pub const REASON_UNAUTHENTICATED_OR_CODE_BOUND_ONLY: &str = "unauthenticated_or_code_bound_only";

/// Reason tag recorded when an abstract direct caller is transitively invalidated via another callee.
pub const REASON_TRANSITIVE_INVALIDATED_CALLEE: &str = "transitive_invalidated_callee";

fn cutoff_err(code: &'static str, detail: impl fmt::Display) -> StoreError {
    StoreError::Storage(format!("{code}: {detail}"))
}

/// Closed provenance tier recording which sealed `.npkg` v3 witness minted a cutoff.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CutoffWitnessTier {
    Admitted,
    CodeBound,
}

impl CutoffWitnessTier {
    /// Canonical single-byte domain tag hashed into `cutoff_witness_digest`.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Admitted => 1,
            Self::CodeBound => 2,
        }
    }

    /// Stable diagnostic string label for reports and JSON output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Admitted => "admitted",
            Self::CodeBound => "code_bound",
        }
    }
}

/// Consumer policy baseline for a verified refinement cutoff: exact contract/ABI/ISA identity
/// plus consumer peak-stack ceiling in bytes.
///
/// `peak_stack_bytes` is a consumer policy ceiling: the new implementation's proven peak stack
/// is derived strictly from the `.npkg` v3 container's verified proof entries (`max_entry_stack`)
/// and MUST satisfy `proven_peak_stack_bytes <= baseline.peak_stack_bytes`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefinementBaseline {
    pub spec_id: Blake3Hex32,
    pub contract_id: Blake3Hex32,
    pub abi_id: Blake3Hex32,
    pub isa_profile: NpkgCoreIsaProfile,
    pub peak_stack_bytes: u64,
}

/// Sealed, non-forgeable refinement cutoff witness minted exclusively from a live
/// [`NpkgV3Admitted`] or [`NpkgV3CodeBound`] kernel witness and matching `.npkg` v3 container bytes.
///
/// Private fields prevent external forgery (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_verified_cutoff::{CutoffWitnessTier, VerifiedRefinementCutoff};
/// use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
///
/// fn forge(h: Blake3Hex32) -> VerifiedRefinementCutoff {
///     VerifiedRefinementCutoff {
///         spec_id: h.clone(),
///         contract_id: h.clone(),
///         abi_id: h.clone(),
///         isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
///         policy_peak_stack_ceiling_bytes: 128,
///         proven_peak_stack_bytes: 96,
///         npkg_blake3: h.clone(),
///         artifact_blake3: h.clone(),
///         cutoff_witness_digest: h,
///         witness_tier: CutoffWitnessTier::Admitted,
///     }
/// }
/// ```
///
/// Rejects `&NpkgV3CodeBound` where `&NpkgV3Admitted` is required (`E0308`):
/// ```compile_fail,E0308
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_verified_cutoff::{RefinementBaseline, VerifiedRefinementCutoff};
/// use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
/// use noble_verify_core::npkg_v3_core::NpkgV3CodeBound;
///
/// fn reject_code_bound(h: &Blake3Hex32, cb: &NpkgV3CodeBound<'_>) {
///     let baseline = RefinementBaseline {
///         spec_id: h.clone(),
///         contract_id: h.clone(),
///         abi_id: h.clone(),
///         isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
///         peak_stack_bytes: 128,
///     };
///     let _ = VerifiedRefinementCutoff::mint_from_admitted(&baseline, cb, &[]);
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedRefinementCutoff {
    spec_id: Blake3Hex32,
    contract_id: Blake3Hex32,
    abi_id: Blake3Hex32,
    isa_profile: NpkgCoreIsaProfile,
    policy_peak_stack_ceiling_bytes: u64,
    proven_peak_stack_bytes: u64,
    npkg_blake3: Blake3Hex32,
    artifact_blake3: Blake3Hex32,
    cutoff_witness_digest: Blake3Hex32,
    witness_tier: CutoffWitnessTier,
}

fn validate_view_flags(
    view: &NpkgV3SpecVerifiedView<'_>,
    tier: CutoffWitnessTier,
) -> Result<(), StoreError> {
    let flags_ok = match tier {
        CutoffWitnessTier::Admitted => {
            view.admitted()
                && view.spec_verified()
                && view.code_bound()
                && view.authenticated()
                && view.live_replayed()
        }
        CutoffWitnessTier::CodeBound => {
            view.spec_verified() && view.code_bound() && view.live_replayed()
        }
    };
    if !flags_ok {
        return Err(cutoff_err(
            E_UCM_CUTOFF_INVALID_WITNESS,
            format!(
                "supplied {} witness failed required kernel verification flags",
                tier.as_str()
            ),
        ));
    }
    let structure = view.structure();
    if structure.proof_entries().is_empty() || structure.proof_table_slice().is_empty() {
        return Err(cutoff_err(
            E_UCM_CUTOFF_INVALID_WITNESS,
            "supplied .npkg v3 witness carries zero proof entries or empty proof table",
        ));
    }
    Ok(())
}

fn verify_npkg_bytes_match_view(
    npkg_bytes: &[u8],
    expected: &NpkgV3StructuralView<'_>,
) -> Result<Blake3Hex32, StoreError> {
    let parsed = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
        cutoff_err(
            E_UCM_CUTOFF_INVALID_WITNESS,
            format!("supplied .npkg v3 bytes failed structural check: {e}"),
        )
    })?;
    let matches = (npkg_bytes.len() as u64) == expected.total_file_len()
        && parsed.total_file_len() == expected.total_file_len()
        && parsed.header_blake3() == expected.header_blake3()
        && parsed.spec_id() == expected.spec_id()
        && parsed.contract_id() == expected.contract_id()
        && parsed.abi_id() == expected.abi_id()
        && parsed.artifact_blake3() == expected.artifact_blake3()
        && parsed.exec_text_blake3() == expected.exec_text_blake3()
        && parsed.proof_table_blake3() == expected.proof_table_blake3()
        && parsed.symtab_slice() == expected.symtab_slice()
        && parsed.metadata_slice() == expected.metadata_slice()
        && parsed.exec_text_slice() == expected.exec_text_slice()
        && parsed.payload_slice() == expected.payload_slice()
        && parsed.witness_slice() == expected.witness_slice()
        && parsed.approval_slice() == expected.approval_slice()
        && parsed.proof_table_slice() == expected.proof_table_slice();
    if !matches {
        return Err(cutoff_err(
            E_UCM_CUTOFF_INVALID_WITNESS,
            "supplied .npkg v3 bytes do not match verified structural witness view",
        ));
    }
    Ok(Blake3Hex32::of_bytes(npkg_bytes))
}

fn validate_view_identities(
    structure: &NpkgV3StructuralView<'_>,
    baseline: &RefinementBaseline,
) -> Result<u64, StoreError> {
    if structure.spec_id() != baseline.spec_id.as_bytes() {
        return Err(cutoff_err(
            E_UCM_CUTOFF_SPEC_MISMATCH,
            format!(
                "new witness header spec_id `{}` disagrees with baseline `{}`",
                Blake3Hex32::from_bytes(*structure.spec_id()).to_hex(),
                baseline.spec_id.to_hex()
            ),
        ));
    }
    if structure.contract_id() != baseline.contract_id.as_bytes() {
        return Err(cutoff_err(
            E_UCM_CUTOFF_CONTRACT_MISMATCH,
            format!(
                "new witness header contract_id `{}` disagrees with baseline `{}`",
                Blake3Hex32::from_bytes(*structure.contract_id()).to_hex(),
                baseline.contract_id.to_hex()
            ),
        ));
    }
    if structure.abi_id() != baseline.abi_id.as_bytes() {
        return Err(cutoff_err(
            E_UCM_CUTOFF_ABI_MISMATCH,
            format!(
                "new witness header abi_id `{}` disagrees with baseline `{}`",
                Blake3Hex32::from_bytes(*structure.abi_id()).to_hex(),
                baseline.abi_id.to_hex()
            ),
        ));
    }
    validate_proof_entries(structure, baseline)
}

fn validate_proof_entries(
    structure: &NpkgV3StructuralView<'_>,
    baseline: &RefinementBaseline,
) -> Result<u64, StoreError> {
    let mut max_entry_stack = 0u64;
    for entry in structure.proof_entries() {
        if entry.spec_id() != baseline.spec_id.as_bytes() {
            return Err(cutoff_err(
                E_UCM_CUTOFF_SPEC_MISMATCH,
                format!(
                    "proof entry `{}` spec_id disagrees with baseline `{}`",
                    entry.symbol_name(),
                    baseline.spec_id.to_hex()
                ),
            ));
        }
        if entry.contract_id() != baseline.contract_id.as_bytes() {
            return Err(cutoff_err(
                E_UCM_CUTOFF_CONTRACT_MISMATCH,
                format!(
                    "proof entry `{}` contract_id disagrees with baseline `{}`",
                    entry.symbol_name(),
                    baseline.contract_id.to_hex()
                ),
            ));
        }
        if entry.abi_id() != baseline.abi_id.as_bytes() {
            return Err(cutoff_err(
                E_UCM_CUTOFF_ABI_MISMATCH,
                format!(
                    "proof entry `{}` abi_id disagrees with baseline `{}`",
                    entry.symbol_name(),
                    baseline.abi_id.to_hex()
                ),
            ));
        }
        if entry.isa_profile() != baseline.isa_profile {
            return Err(cutoff_err(
                E_UCM_CUTOFF_ISA_MISMATCH,
                format!(
                    "proof entry `{}` isa_profile `{}` disagrees with baseline `{}`",
                    entry.symbol_name(),
                    entry.isa_profile().as_str(),
                    baseline.isa_profile.as_str()
                ),
            ));
        }
        max_entry_stack = max_entry_stack.max(u64::from(entry.stack_bound_bytes()));
    }
    Ok(max_entry_stack)
}

fn compute_cutoff_witness_digest(
    structure: &NpkgV3StructuralView<'_>,
    baseline: &RefinementBaseline,
    tier: CutoffWitnessTier,
    proven_peak_stack_bytes: u64,
    npkg_blake3: &Blake3Hex32,
) -> Blake3Hex32 {
    let mut hasher = blake3::Hasher::new();
    hasher.update(VERIFIED_CUTOFF_DOMAIN);
    hasher.update(&[tier.tag()]);
    hasher.update(baseline.spec_id.as_bytes());
    hasher.update(baseline.contract_id.as_bytes());
    hasher.update(baseline.abi_id.as_bytes());
    hasher.update(&baseline.isa_profile.wire_id().to_le_bytes());
    hasher.update(&baseline.peak_stack_bytes.to_le_bytes());
    hasher.update(&proven_peak_stack_bytes.to_le_bytes());
    hasher.update(npkg_blake3.as_bytes());
    hasher.update(structure.artifact_blake3());
    hasher.update(structure.abi_id());
    hasher.update(structure.header_blake3());
    hasher.update(structure.exec_text_blake3());
    hasher.update(structure.proof_table_blake3());
    Blake3Hex32::from_bytes(*hasher.finalize().as_bytes())
}

fn mint_from_verified_view(
    view: &NpkgV3SpecVerifiedView<'_>,
    baseline: &RefinementBaseline,
    npkg_bytes: &[u8],
    tier: CutoffWitnessTier,
) -> Result<VerifiedRefinementCutoff, StoreError> {
    validate_view_flags(view, tier)?;
    let structure = view.structure();
    let npkg_blake3 = verify_npkg_bytes_match_view(npkg_bytes, structure)?;
    let proven_peak_stack_bytes = validate_view_identities(structure, baseline)?;
    if proven_peak_stack_bytes > baseline.peak_stack_bytes {
        return Err(cutoff_err(
            E_UCM_CUTOFF_STACK_REGRESSION,
            format!(
                "proven_peak_stack_bytes ({proven_peak_stack_bytes}) exceeds consumer policy \
                 peak_stack_bytes ({})",
                baseline.peak_stack_bytes
            ),
        ));
    }
    let cutoff_witness_digest = compute_cutoff_witness_digest(
        structure,
        baseline,
        tier,
        proven_peak_stack_bytes,
        &npkg_blake3,
    );
    let artifact_blake3 = Blake3Hex32::from_bytes(*structure.artifact_blake3());
    Ok(VerifiedRefinementCutoff {
        spec_id: baseline.spec_id.clone(),
        contract_id: baseline.contract_id.clone(),
        abi_id: baseline.abi_id.clone(),
        isa_profile: baseline.isa_profile,
        policy_peak_stack_ceiling_bytes: baseline.peak_stack_bytes,
        proven_peak_stack_bytes,
        npkg_blake3,
        artifact_blake3,
        cutoff_witness_digest,
        witness_tier: tier,
    })
}

impl VerifiedRefinementCutoff {
    /// Mint a sealed [`VerifiedRefinementCutoff`] from a live [`NpkgV3Admitted`] witness and its
    /// exact `.npkg` v3 container bytes.
    pub fn mint_from_admitted(
        baseline: &RefinementBaseline,
        new_admitted: &NpkgV3Admitted<'_>,
        npkg_bytes: &[u8],
    ) -> Result<Self, StoreError> {
        mint_from_verified_view(
            new_admitted.view(),
            baseline,
            npkg_bytes,
            CutoffWitnessTier::Admitted,
        )
    }

    /// Mint a sealed [`VerifiedRefinementCutoff`] from a live [`NpkgV3CodeBound`] witness and its
    /// exact `.npkg` v3 container bytes.
    ///
    /// Note: [`CutoffWitnessTier::CodeBound`] cutoffs fail closed in [`apply_verified_spec_cutoff`]
    /// and NEVER preserve `.npkg` v3 blobs or claim `zero_reproof_cutoff_achieved = true`.
    pub fn mint_from_code_bound(
        baseline: &RefinementBaseline,
        new_code_bound: &NpkgV3CodeBound<'_>,
        npkg_bytes: &[u8],
    ) -> Result<Self, StoreError> {
        mint_from_verified_view(
            new_code_bound.view(),
            baseline,
            npkg_bytes,
            CutoffWitnessTier::CodeBound,
        )
    }

    #[must_use]
    pub const fn spec_id(&self) -> &Blake3Hex32 {
        &self.spec_id
    }

    #[must_use]
    pub const fn contract_id(&self) -> &Blake3Hex32 {
        &self.contract_id
    }

    #[must_use]
    pub const fn abi_id(&self) -> &Blake3Hex32 {
        &self.abi_id
    }

    #[must_use]
    pub const fn isa_profile(&self) -> NpkgCoreIsaProfile {
        self.isa_profile
    }

    #[must_use]
    pub const fn policy_peak_stack_ceiling_bytes(&self) -> u64 {
        self.policy_peak_stack_ceiling_bytes
    }

    #[must_use]
    pub const fn proven_peak_stack_bytes(&self) -> u64 {
        self.proven_peak_stack_bytes
    }

    #[must_use]
    pub const fn npkg_blake3(&self) -> &Blake3Hex32 {
        &self.npkg_blake3
    }

    #[must_use]
    pub const fn artifact_blake3(&self) -> &Blake3Hex32 {
        &self.artifact_blake3
    }

    #[must_use]
    pub const fn cutoff_witness_digest(&self) -> &Blake3Hex32 {
        &self.cutoff_witness_digest
    }

    #[must_use]
    pub const fn witness_tier(&self) -> CutoffWitnessTier {
        self.witness_tier
    }
}

/// Declares that `caller_path` calls its dependency strictly through an abstract
/// `(callee_spec_id, callee_contract_id, callee_abi_id, callee_isa_profile,
/// max_callee_stack_bytes)` contract rather than concrete machine bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AbstractSpecCallEdge {
    pub caller_path: UcmPath,
    pub callee_spec_id: Blake3Hex32,
    pub callee_contract_id: Blake3Hex32,
    pub callee_abi_id: Blake3Hex32,
    pub callee_isa_profile: NpkgCoreIsaProfile,
    pub max_callee_stack_bytes: u64,
}

/// Record for a caller that achieved kernel-verified zero-reproof cutoff.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroReproofCallerRecord {
    pub caller_path: String,
    pub preserved_dag_root: Blake3Hex32,
    pub preserved_dag_blob: Blake3Hex32,
    pub preserved_npkg_v3_blob: Option<Blake3Hex32>,
    pub caller_hash_unchanged: bool,
    pub npkg_v3_preserved: bool,
    pub max_callee_stack_bytes: u64,
    pub new_callee_peak_stack_bytes: u64,
    pub transitive_descendants_shielded: usize,
}

/// Record for a caller that failed closed and requires downstream reproof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReproofRequiredCallerRecord {
    pub caller_path: String,
    pub dag_root: Blake3Hex32,
    pub cleared_stale_npkg: bool,
    pub max_callee_stack_bytes: Option<u64>,
    pub observed_callee_peak_stack_bytes: u64,
    pub reason: String,
}

/// Sealed outcome of [`apply_verified_spec_cutoff`].
///
/// Private fields prevent external forgery of `zero_reproof_cutoff_achieved`, `witness_tier`, or
/// `execution_admitted` (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_namespace::NamespaceSnapshot;
/// use noble_store_core::ucm_verified_cutoff::{CutoffWitnessTier, VerifiedCutoffOutcome};
///
/// fn forge(h: Blake3Hex32) -> VerifiedCutoffOutcome {
///     VerifiedCutoffOutcome {
///         witness_tier: CutoffWitnessTier::Admitted,
///         zero_reproof_cutoff_achieved: true,
///         zero_reproof_callers: Vec::new(),
///         reproof_required_callers: Vec::new(),
///         concrete_reproof_required_callers: Vec::new(),
///         downstream_reproofs_avoided: 99,
///         downstream_reproofs_avoided_paths: Vec::new(),
///         cutoff_witness_digest: h,
///         projected_snapshot: NamespaceSnapshot::empty(),
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCutoffOutcome {
    witness_tier: CutoffWitnessTier,
    zero_reproof_cutoff_achieved: bool,
    zero_reproof_callers: Vec<ZeroReproofCallerRecord>,
    reproof_required_callers: Vec<ReproofRequiredCallerRecord>,
    concrete_reproof_required_callers: Vec<ReproofRequiredCallerRecord>,
    downstream_reproofs_avoided: usize,
    downstream_reproofs_avoided_paths: Vec<String>,
    cutoff_witness_digest: Blake3Hex32,
    projected_snapshot: NamespaceSnapshot,
    execution_admitted: bool,
}

impl VerifiedCutoffOutcome {
    #[must_use]
    pub const fn witness_tier(&self) -> CutoffWitnessTier {
        self.witness_tier
    }

    #[must_use]
    pub const fn zero_reproof_cutoff_achieved(&self) -> bool {
        self.zero_reproof_cutoff_achieved
    }

    #[must_use]
    pub fn zero_reproof_callers(&self) -> &[ZeroReproofCallerRecord] {
        self.zero_reproof_callers.as_slice()
    }

    #[must_use]
    pub fn reproof_required_callers(&self) -> &[ReproofRequiredCallerRecord] {
        self.reproof_required_callers.as_slice()
    }

    #[must_use]
    pub fn concrete_reproof_required_callers(&self) -> &[ReproofRequiredCallerRecord] {
        self.concrete_reproof_required_callers.as_slice()
    }

    #[must_use]
    pub const fn downstream_reproofs_avoided(&self) -> usize {
        self.downstream_reproofs_avoided
    }

    #[must_use]
    pub fn downstream_reproofs_avoided_paths(&self) -> &[String] {
        self.downstream_reproofs_avoided_paths.as_slice()
    }

    #[must_use]
    pub const fn cutoff_witness_digest(&self) -> &Blake3Hex32 {
        &self.cutoff_witness_digest
    }

    #[must_use]
    pub const fn projected_snapshot(&self) -> &NamespaceSnapshot {
        &self.projected_snapshot
    }

    /// Always returns `false`: cutoff analysis preserves or invalidates namespace bindings only;
    /// executable RX sealing remains strictly gated by typed Gate 17 `.npkg` v3 admission.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

fn validate_old_callee_bindings(
    snap: &NamespaceSnapshot,
    cutoff: &VerifiedRefinementCutoff,
    old_dag_root: &Blake3Hex32,
) -> Result<(), StoreError> {
    let mut found = false;
    for (path, binding) in &snap.terms {
        if binding.dag_root != *old_dag_root {
            continue;
        }
        found = true;
        if binding.spec_id.as_ref() != Some(cutoff.spec_id()) {
            return Err(cutoff_err(
                E_UCM_CUTOFF_SPEC_MISMATCH,
                format!(
                    "snapshot term `{path}` bound to old_dag_root `{}` has spec_id mismatch with \
                     cutoff `{}`",
                    old_dag_root.to_hex(),
                    cutoff.spec_id().to_hex()
                ),
            ));
        }
    }
    if !found {
        return Err(cutoff_err(
            E_UCM_TERM_NOT_FOUND,
            format!(
                "no term in namespace snapshot is bound to old_dag_root `{}`",
                old_dag_root.to_hex()
            ),
        ));
    }
    Ok(())
}

fn build_reverse_callee_map(
    terms: &BTreeMap<String, TermBinding>,
) -> BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>> {
    let mut rev: BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>> = BTreeMap::new();
    for (path, binding) in terms {
        for callee in &binding.callee_roots {
            rev.entry(callee)
                .or_default()
                .push((path.as_str(), &binding.dag_root));
        }
    }
    rev
}

fn collect_transitive_descendants(
    rev_map: &BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>>,
    seed_root: &Blake3Hex32,
    exclude_path: &str,
    excluded_target_root: Option<&Blake3Hex32>,
) -> Result<BTreeSet<String>, StoreError> {
    let mut descendants: BTreeSet<String> = BTreeSet::new();
    let mut visited_roots: BTreeSet<&Blake3Hex32> = BTreeSet::new();
    let mut queue: VecDeque<&Blake3Hex32> = VecDeque::new();
    visited_roots.insert(seed_root);
    queue.push_back(seed_root);

    let mut steps = 0usize;
    while let Some(curr_root) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps > MAX_CUTOFF_TRAVERSAL_STEPS {
            return Err(cutoff_err(
                E_UCM_CUTOFF_CAPACITY_EXCEEDED,
                format!("cutoff descendant traversal exceeded {MAX_CUTOFF_TRAVERSAL_STEPS} steps"),
            ));
        }
        let Some(callers) = rev_map.get(curr_root) else {
            continue;
        };
        for &(dep_path, dep_root) in callers {
            if dep_path == exclude_path || dep_root == seed_root {
                continue;
            }
            if excluded_target_root == Some(dep_root) {
                continue;
            }
            if descendants.insert(dep_path.to_string()) {
                if descendants.len() > MAX_UCM_TERMS {
                    return Err(cutoff_err(
                        E_UCM_CUTOFF_CAPACITY_EXCEEDED,
                        format!("descendant set exceeded {MAX_UCM_TERMS} terms"),
                    ));
                }
                if visited_roots.insert(dep_root) {
                    queue.push_back(dep_root);
                }
            }
        }
    }
    Ok(descendants)
}

fn collect_matching_abstract_budgets(
    snap: &NamespaceSnapshot,
    cutoff: &VerifiedRefinementCutoff,
    old_dag_root: &Blake3Hex32,
    abstract_edges: &[AbstractSpecCallEdge],
) -> Result<BTreeMap<String, u64>, StoreError> {
    if abstract_edges.len() > MAX_ABSTRACT_CALL_EDGES {
        return Err(cutoff_err(
            E_UCM_CUTOFF_CAPACITY_EXCEEDED,
            format!(
                "abstract_edges count {} exceeds {MAX_ABSTRACT_CALL_EDGES}",
                abstract_edges.len()
            ),
        ));
    }
    let mut budgets: BTreeMap<String, u64> = BTreeMap::new();
    for edge in abstract_edges {
        let AbstractSpecCallEdge {
            caller_path,
            callee_spec_id,
            callee_contract_id,
            callee_abi_id,
            callee_isa_profile,
            max_callee_stack_bytes,
        } = edge;
        if callee_spec_id != cutoff.spec_id()
            || callee_contract_id != cutoff.contract_id()
            || callee_abi_id != cutoff.abi_id()
            || *callee_isa_profile != cutoff.isa_profile()
        {
            continue;
        }
        let Some(binding) = snap.terms.get(caller_path.as_str()) else {
            return Err(cutoff_err(
                E_UCM_CUTOFF_INVALID_EDGE,
                format!(
                    "abstract call edge references unknown caller `{}`",
                    caller_path.as_str()
                ),
            ));
        };
        if binding.dag_root == *old_dag_root || !binding.callee_roots.contains(old_dag_root) {
            return Err(cutoff_err(
                E_UCM_CUTOFF_INVALID_EDGE,
                format!(
                    "abstract call edge for `{}` is self-referential or does not call old_dag_root",
                    caller_path.as_str()
                ),
            ));
        }
        let key = caller_path.as_str().to_string();
        match budgets.get_mut(&key) {
            Some(existing) => {
                *existing = (*existing).min(*max_callee_stack_bytes);
            }
            None => {
                budgets.insert(key, *max_callee_stack_bytes);
            }
        }
    }
    Ok(budgets)
}

fn collect_candidate_direct_callers(
    snap: &NamespaceSnapshot,
    old_dag_root: &Blake3Hex32,
) -> BTreeSet<String> {
    let mut candidates: BTreeSet<String> = BTreeSet::new();
    for (path, binding) in &snap.terms {
        if binding.dag_root == *old_dag_root {
            continue;
        }
        if binding.callee_roots.contains(old_dag_root) {
            candidates.insert(path.clone());
        }
    }
    candidates
}

fn clear_invalidated_npkgs(
    snap: &NamespaceSnapshot,
    old_dag_root: &Blake3Hex32,
    rev_map: &BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>>,
    reproof_required: &[ReproofRequiredCallerRecord],
    concrete_reproof_required: &[ReproofRequiredCallerRecord],
) -> Result<(NamespaceSnapshot, BTreeSet<String>), StoreError> {
    let mut invalidated: BTreeSet<String> = BTreeSet::new();
    let mut invalidated_roots: BTreeSet<&Blake3Hex32> = BTreeSet::new();
    for rec in reproof_required.iter().chain(concrete_reproof_required.iter()) {
        invalidated.insert(rec.caller_path.clone());
        invalidated_roots.insert(&rec.dag_root);
        let desc = collect_transitive_descendants(
            rev_map,
            &rec.dag_root,
            &rec.caller_path,
            Some(old_dag_root),
        )?;
        for dep_path in &desc {
            if let Some(binding) = snap.terms.get(dep_path) {
                invalidated_roots.insert(&binding.dag_root);
            }
        }
        invalidated.extend(desc);
    }
    for (path, binding) in &snap.terms {
        if invalidated_roots.contains(&binding.dag_root) {
            invalidated.insert(path.clone());
        }
    }
    let mut projected = snap.clone();
    let mut mutated = false;
    for path in &invalidated {
        if let Some(binding) = projected.terms.get_mut(path) {
            if binding.npkg_v3_blob.take().is_some() {
                mutated = true;
            }
        }
    }
    if mutated {
        projected.parent_snapshot = Some(snap.snapshot_digest()?);
        projected.generation = snap.generation.checked_add(1).ok_or_else(|| {
            cutoff_err(
                E_UCM_CUTOFF_CAPACITY_EXCEEDED,
                "projected snapshot generation overflowed u64::MAX",
            )
        })?;
        projected.validate()?;
    }
    Ok((projected, invalidated))
}

struct ClassifiedCallers {
    zero_reproof_callers: Vec<ZeroReproofCallerRecord>,
    reproof_required_callers: Vec<ReproofRequiredCallerRecord>,
    concrete_reproof_required_callers: Vec<ReproofRequiredCallerRecord>,
    per_caller_descendants: Vec<BTreeSet<String>>,
    zero_reproof_paths: BTreeSet<String>,
}

fn classify_direct_callers(
    snap: &NamespaceSnapshot,
    cutoff: &VerifiedRefinementCutoff,
    old_dag_root: &Blake3Hex32,
    candidates: BTreeSet<String>,
    abstract_budgets: &BTreeMap<String, u64>,
    rev_map: &BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>>,
) -> Result<ClassifiedCallers, StoreError> {
    let mut out = ClassifiedCallers {
        zero_reproof_callers: Vec::new(),
        reproof_required_callers: Vec::new(),
        concrete_reproof_required_callers: Vec::new(),
        per_caller_descendants: Vec::new(),
        zero_reproof_paths: BTreeSet::new(),
    };
    for caller_path in candidates {
        let Some(binding) = snap.terms.get(&caller_path) else {
            continue;
        };
        if let Some(&max_stack) = abstract_budgets.get(&caller_path) {
            classify_abstract_caller(
                caller_path,
                binding,
                max_stack,
                cutoff,
                old_dag_root,
                rev_map,
                &mut out,
            )?;
        } else {
            out.concrete_reproof_required_callers
                .push(ReproofRequiredCallerRecord {
                    caller_path,
                    dag_root: binding.dag_root.clone(),
                    cleared_stale_npkg: binding.npkg_v3_blob.is_some(),
                    max_callee_stack_bytes: None,
                    observed_callee_peak_stack_bytes: cutoff.proven_peak_stack_bytes(),
                    reason: REASON_CONCRETE_BYTE_BOUND_CALLEE.to_string(),
                });
        }
    }
    Ok(out)
}

fn classify_abstract_caller(
    caller_path: String,
    binding: &TermBinding,
    max_stack: u64,
    cutoff: &VerifiedRefinementCutoff,
    old_dag_root: &Blake3Hex32,
    rev_map: &BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>>,
    out: &mut ClassifiedCallers,
) -> Result<(), StoreError> {
    let proven_stack = cutoff.proven_peak_stack_bytes();
    match cutoff.witness_tier() {
        CutoffWitnessTier::CodeBound => {
            out.reproof_required_callers.push(ReproofRequiredCallerRecord {
                caller_path,
                dag_root: binding.dag_root.clone(),
                cleared_stale_npkg: binding.npkg_v3_blob.is_some(),
                max_callee_stack_bytes: Some(max_stack),
                observed_callee_peak_stack_bytes: proven_stack,
                reason: REASON_UNAUTHENTICATED_OR_CODE_BOUND_ONLY.to_string(),
            });
        }
        CutoffWitnessTier::Admitted => {
            if proven_stack <= max_stack {
                let desc = collect_transitive_descendants(
                    rev_map,
                    &binding.dag_root,
                    &caller_path,
                    Some(old_dag_root),
                )?;
                out.zero_reproof_paths.insert(caller_path.clone());
                out.per_caller_descendants.push(desc);
                out.zero_reproof_callers.push(ZeroReproofCallerRecord {
                    caller_path,
                    preserved_dag_root: binding.dag_root.clone(),
                    preserved_dag_blob: binding.dag_blob.clone(),
                    preserved_npkg_v3_blob: binding.npkg_v3_blob.clone(),
                    caller_hash_unchanged: true,
                    npkg_v3_preserved: binding.npkg_v3_blob.is_some(),
                    max_callee_stack_bytes: max_stack,
                    new_callee_peak_stack_bytes: proven_stack,
                    transitive_descendants_shielded: 0,
                });
            } else {
                out.reproof_required_callers.push(ReproofRequiredCallerRecord {
                    caller_path,
                    dag_root: binding.dag_root.clone(),
                    cleared_stale_npkg: binding.npkg_v3_blob.is_some(),
                    max_callee_stack_bytes: Some(max_stack),
                    observed_callee_peak_stack_bytes: proven_stack,
                    reason: REASON_STACK_BUDGET_EXCEEDED.to_string(),
                });
            }
        }
    }
    Ok(())
}

fn demote_invalidated_zero_reproof_callers(
    snap: &NamespaceSnapshot,
    cutoff: &VerifiedRefinementCutoff,
    classified: &mut ClassifiedCallers,
    invalidated: &BTreeSet<String>,
) {
    let mut kept_callers: Vec<ZeroReproofCallerRecord> = Vec::new();
    let mut kept_descendants: Vec<BTreeSet<String>> = Vec::new();
    let mut kept_paths: BTreeSet<String> = BTreeSet::new();

    for (rec, desc) in classified
        .zero_reproof_callers
        .drain(..)
        .zip(classified.per_caller_descendants.drain(..))
    {
        if invalidated.contains(&rec.caller_path) {
            let cleared_stale_npkg = snap
                .terms
                .get(&rec.caller_path)
                .is_some_and(|b| b.npkg_v3_blob.is_some());
            classified
                .reproof_required_callers
                .push(ReproofRequiredCallerRecord {
                    caller_path: rec.caller_path,
                    dag_root: rec.preserved_dag_root,
                    cleared_stale_npkg,
                    max_callee_stack_bytes: Some(rec.max_callee_stack_bytes),
                    observed_callee_peak_stack_bytes: cutoff.proven_peak_stack_bytes(),
                    reason: REASON_TRANSITIVE_INVALIDATED_CALLEE.to_string(),
                });
        } else {
            kept_paths.insert(rec.caller_path.clone());
            kept_callers.push(rec);
            kept_descendants.push(desc);
        }
    }

    classified.zero_reproof_callers = kept_callers;
    classified.per_caller_descendants = kept_descendants;
    classified.zero_reproof_paths = kept_paths;
    classified
        .reproof_required_callers
        .sort_by(|a, b| a.caller_path.cmp(&b.caller_path));
}

fn tally_shielded_descendants(
    zero_reproof_callers: &mut [ZeroReproofCallerRecord],
    per_caller_descendants: &[BTreeSet<String>],
    zero_reproof_paths: &BTreeSet<String>,
    invalidated: &BTreeSet<String>,
) -> Vec<String> {
    let mut shielded_downstream: BTreeSet<String> = BTreeSet::new();
    for (rec, desc) in zero_reproof_callers
        .iter_mut()
        .zip(per_caller_descendants.iter())
    {
        let mut count_for_caller = 0usize;
        for dep in desc {
            if !invalidated.contains(dep) && !zero_reproof_paths.contains(dep) {
                count_for_caller = count_for_caller.saturating_add(1);
                shielded_downstream.insert(dep.clone());
            }
        }
        rec.transitive_descendants_shielded = count_for_caller;
    }
    shielded_downstream.into_iter().collect()
}

/// Apply a kernel-verified [`VerifiedRefinementCutoff`] against `snap`, preserving abstract-spec
/// callers within stack budget with zero hash churn and zero downstream reproofs (strictly for
/// [`CutoffWitnessTier::Admitted`]), while failing closed on `CodeBound` witnesses, stack-budget
/// regressions, concrete byte-bound callers, and transitively invalidated diamond callers.
pub fn apply_verified_spec_cutoff(
    snap: &NamespaceSnapshot,
    cutoff: &VerifiedRefinementCutoff,
    old_dag_root: &Blake3Hex32,
    abstract_edges: &[AbstractSpecCallEdge],
) -> Result<VerifiedCutoffOutcome, StoreError> {
    snap.validate()?;
    validate_old_callee_bindings(snap, cutoff, old_dag_root)?;
    let abstract_budgets =
        collect_matching_abstract_budgets(snap, cutoff, old_dag_root, abstract_edges)?;
    let candidates = collect_candidate_direct_callers(snap, old_dag_root);
    let rev_map = build_reverse_callee_map(&snap.terms);
    let mut classified = classify_direct_callers(
        snap,
        cutoff,
        old_dag_root,
        candidates,
        &abstract_budgets,
        &rev_map,
    )?;
    let (projected_snapshot, invalidated) = clear_invalidated_npkgs(
        snap,
        old_dag_root,
        &rev_map,
        &classified.reproof_required_callers,
        &classified.concrete_reproof_required_callers,
    )?;
    demote_invalidated_zero_reproof_callers(snap, cutoff, &mut classified, &invalidated);
    let downstream_reproofs_avoided_paths = tally_shielded_descendants(
        &mut classified.zero_reproof_callers,
        &classified.per_caller_descendants,
        &classified.zero_reproof_paths,
        &invalidated,
    );
    let downstream_reproofs_avoided = downstream_reproofs_avoided_paths.len();
    let zero_reproof_cutoff_achieved = cutoff.witness_tier() == CutoffWitnessTier::Admitted
        && !classified.zero_reproof_callers.is_empty()
        && classified.reproof_required_callers.is_empty()
        && classified.concrete_reproof_required_callers.is_empty();

    Ok(VerifiedCutoffOutcome {
        witness_tier: cutoff.witness_tier(),
        zero_reproof_cutoff_achieved,
        zero_reproof_callers: classified.zero_reproof_callers,
        reproof_required_callers: classified.reproof_required_callers,
        concrete_reproof_required_callers: classified.concrete_reproof_required_callers,
        downstream_reproofs_avoided,
        downstream_reproofs_avoided_paths,
        cutoff_witness_digest: cutoff.cutoff_witness_digest().clone(),
        projected_snapshot,
        execution_admitted: false,
    })
}

// ---------------------------------------------------------------------------
// Read-Only Eligibility Planner (`plan_abstract_cutoff_eligibility`)
// ---------------------------------------------------------------------------

/// Classification of a direct caller's readiness for abstract-spec zero-reproof cutoff.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallerCutoffEligibility {
    AbstractSpecEligible,
    MissingCallerSpecId,
    MissingTargetSpecId,
    TransitivelyInvalidated,
}

impl CallerCutoffEligibility {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AbstractSpecEligible => "abstract_spec_eligible",
            Self::MissingCallerSpecId => "missing_caller_spec_id",
            Self::MissingTargetSpecId => "missing_target_spec_id",
            Self::TransitivelyInvalidated => "transitively_invalidated",
        }
    }

    #[must_use]
    pub const fn is_abstract_eligible(self) -> bool {
        matches!(self, Self::AbstractSpecEligible)
    }
}

/// Per-direct-caller analysis entry inside [`CutoffEligibilityPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectCallerEligibility {
    pub caller_path: String,
    pub dag_root: Blake3Hex32,
    pub spec_id: Option<Blake3Hex32>,
    pub has_npkg_v3_blob: bool,
    pub eligibility: CallerCutoffEligibility,
    pub transitive_descendants_count: usize,
}

/// Read-only cutoff eligibility analysis returned by [`plan_abstract_cutoff_eligibility`].
///
/// Private fields prevent external forgery of `execution_admitted` (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_verified_cutoff::CutoffEligibilityPlan;
///
/// fn forge(h: Blake3Hex32) -> CutoffEligibilityPlan {
///     CutoffEligibilityPlan {
///         target_path: String::from("math.leaf"),
///         target_dag_root: h.clone(),
///         target_dag_blob: h,
///         target_spec_id: None,
///         max_callee_stack_budget: None,
///         direct_callers: Vec::new(),
///         transitive_downstream_callers: Vec::new(),
///         abstract_eligible_direct_callers: 0,
///         concrete_reproof_direct_callers: 0,
///         downstream_reproofs_saveable: 0,
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CutoffEligibilityPlan {
    target_path: String,
    target_dag_root: Blake3Hex32,
    target_dag_blob: Blake3Hex32,
    target_spec_id: Option<Blake3Hex32>,
    max_callee_stack_budget: Option<u64>,
    direct_callers: Vec<DirectCallerEligibility>,
    transitive_downstream_callers: Vec<String>,
    abstract_eligible_direct_callers: usize,
    concrete_reproof_direct_callers: usize,
    downstream_reproofs_saveable: usize,
    execution_admitted: bool,
}

impl CutoffEligibilityPlan {
    #[must_use]
    pub fn target_path(&self) -> &str {
        self.target_path.as_str()
    }

    #[must_use]
    pub const fn target_dag_root(&self) -> &Blake3Hex32 {
        &self.target_dag_root
    }

    #[must_use]
    pub const fn target_dag_blob(&self) -> &Blake3Hex32 {
        &self.target_dag_blob
    }

    #[must_use]
    pub const fn target_spec_id(&self) -> Option<&Blake3Hex32> {
        self.target_spec_id.as_ref()
    }

    #[must_use]
    pub const fn max_callee_stack_budget(&self) -> Option<u64> {
        self.max_callee_stack_budget
    }

    #[must_use]
    pub fn direct_callers(&self) -> &[DirectCallerEligibility] {
        self.direct_callers.as_slice()
    }

    #[must_use]
    pub fn transitive_downstream_callers(&self) -> &[String] {
        self.transitive_downstream_callers.as_slice()
    }

    #[must_use]
    pub const fn abstract_eligible_direct_callers(&self) -> usize {
        self.abstract_eligible_direct_callers
    }

    #[must_use]
    pub const fn concrete_reproof_direct_callers(&self) -> usize {
        self.concrete_reproof_direct_callers
    }

    #[must_use]
    pub const fn downstream_reproofs_saveable(&self) -> usize {
        self.downstream_reproofs_saveable
    }

    /// Always returns `false`: eligibility planning is strictly read-only.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

struct PlannedDirectCallers {
    direct_callers: Vec<DirectCallerEligibility>,
    abstract_eligible_direct_callers: usize,
    concrete_reproof_direct_callers: usize,
    downstream_reproofs_saveable: usize,
}

fn finalize_planned_direct_callers(
    mut direct_callers: Vec<DirectCallerEligibility>,
    forced_reproof_downstream: &BTreeSet<String>,
    mut saveable_downstream: BTreeSet<String>,
) -> PlannedDirectCallers {
    for forced in forced_reproof_downstream {
        saveable_downstream.remove(forced);
    }
    let mut abstract_eligible_direct_callers = 0usize;
    let mut concrete_reproof_direct_callers = 0usize;
    for dc in &mut direct_callers {
        if dc.eligibility.is_abstract_eligible()
            && forced_reproof_downstream.contains(&dc.caller_path)
        {
            dc.eligibility = CallerCutoffEligibility::TransitivelyInvalidated;
        }
        if dc.eligibility.is_abstract_eligible() {
            abstract_eligible_direct_callers = abstract_eligible_direct_callers.saturating_add(1);
        } else {
            concrete_reproof_direct_callers = concrete_reproof_direct_callers.saturating_add(1);
        }
    }
    PlannedDirectCallers {
        direct_callers,
        abstract_eligible_direct_callers,
        concrete_reproof_direct_callers,
        downstream_reproofs_saveable: saveable_downstream.len(),
    }
}

fn collect_planned_direct_callers(
    snap: &NamespaceSnapshot,
    target_path: &UcmPath,
    target_binding: &TermBinding,
    rev_map: &BTreeMap<&Blake3Hex32, Vec<(&str, &Blake3Hex32)>>,
) -> Result<PlannedDirectCallers, StoreError> {
    let mut direct_callers: Vec<DirectCallerEligibility> = Vec::new();
    let mut saveable_downstream: BTreeSet<String> = BTreeSet::new();
    let mut forced_reproof_downstream: BTreeSet<String> = BTreeSet::new();
    let mut forced_reproof_roots: BTreeSet<&Blake3Hex32> = BTreeSet::new();

    for (caller_path, binding) in &snap.terms {
        if caller_path.as_str() == target_path.as_str()
            || binding.dag_root == target_binding.dag_root
            || !binding.callee_roots.contains(&target_binding.dag_root)
        {
            continue;
        }
        let desc = collect_transitive_descendants(
            rev_map,
            &binding.dag_root,
            caller_path,
            Some(&target_binding.dag_root),
        )?;
        let eligibility = match (&target_binding.spec_id, &binding.spec_id) {
            (None, _) => CallerCutoffEligibility::MissingTargetSpecId,
            (Some(_), Some(_)) => CallerCutoffEligibility::AbstractSpecEligible,
            (Some(_), None) => CallerCutoffEligibility::MissingCallerSpecId,
        };
        if eligibility.is_abstract_eligible() {
            saveable_downstream.insert(caller_path.clone());
            saveable_downstream.extend(desc.iter().cloned());
        } else {
            forced_reproof_roots.insert(&binding.dag_root);
            forced_reproof_downstream.insert(caller_path.clone());
            for dep_path in &desc {
                if let Some(dep_b) = snap.terms.get(dep_path) {
                    forced_reproof_roots.insert(&dep_b.dag_root);
                }
            }
            forced_reproof_downstream.extend(desc.iter().cloned());
        }
        direct_callers.push(DirectCallerEligibility {
            caller_path: caller_path.clone(),
            dag_root: binding.dag_root.clone(),
            spec_id: binding.spec_id.clone(),
            has_npkg_v3_blob: binding.npkg_v3_blob.is_some(),
            eligibility,
            transitive_descendants_count: desc.len(),
        });
    }
    for (path, binding) in &snap.terms {
        if forced_reproof_roots.contains(&binding.dag_root) {
            forced_reproof_downstream.insert(path.clone());
        }
    }
    Ok(finalize_planned_direct_callers(
        direct_callers,
        &forced_reproof_downstream,
        saveable_downstream,
    ))
}

/// Inspect a term's `spec_id`, direct callers, and transitive downstream callers to determine
/// abstract-spec zero-reproof cutoff eligibility vs concrete reproof requirements.
pub fn plan_abstract_cutoff_eligibility(
    snap: &NamespaceSnapshot,
    target_path: &UcmPath,
    max_callee_stack: Option<u64>,
) -> Result<CutoffEligibilityPlan, StoreError> {
    snap.validate()?;
    let target_binding = snap.terms.get(target_path.as_str()).ok_or_else(|| {
        cutoff_err(
            E_UCM_TERM_NOT_FOUND,
            format!("term `{}` not found in namespace snapshot", target_path.as_str()),
        )
    })?;
    for (path, binding) in &snap.terms {
        if binding.dag_root == target_binding.dag_root && binding.spec_id != target_binding.spec_id
        {
            return Err(cutoff_err(
                E_UCM_CUTOFF_SPEC_MISMATCH,
                format!(
                    "sibling alias `{path}` sharing target dag_root `{}` has inconsistent spec_id \
                     with `{}`",
                    target_binding.dag_root.to_hex(),
                    target_path.as_str()
                ),
            ));
        }
    }
    let rev_map = build_reverse_callee_map(&snap.terms);
    let all_downstream = collect_transitive_descendants(
        &rev_map,
        &target_binding.dag_root,
        target_path.as_str(),
        Some(&target_binding.dag_root),
    )?;
    let planned = collect_planned_direct_callers(snap, target_path, target_binding, &rev_map)?;

    Ok(CutoffEligibilityPlan {
        target_path: target_path.as_str().to_string(),
        target_dag_root: target_binding.dag_root.clone(),
        target_dag_blob: target_binding.dag_blob.clone(),
        target_spec_id: target_binding.spec_id.clone(),
        max_callee_stack_budget: max_callee_stack,
        direct_callers: planned.direct_callers,
        transitive_downstream_callers: all_downstream.into_iter().collect(),
        abstract_eligible_direct_callers: planned.abstract_eligible_direct_callers,
        concrete_reproof_direct_callers: planned.concrete_reproof_direct_callers,
        downstream_reproofs_saveable: planned.downstream_reproofs_saveable,
        execution_admitted: false,
    })
}
