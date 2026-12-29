#![forbid(unsafe_code)]
//! Direct `NFD1` DAG patch propagation, honest equivalence-edge advisory tracking,
//! and Pareto-optimal multi-ISA term resolution over `ucm_namespace` + `merkle_world`.
//!
//! Strictly `#![no_std]` + `alloc` (`#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards).
//!
//! Honest trust boundary:
//! - Propagation and Pareto resolution NEVER seal executable memory or mint execution
//!   admission (`execution_admitted()` is structurally pinned to `false`).
//! - Unverified `TermBinding.spec_id` metadata and CAS-existence-only `EquivEdgeRecord`s
//!   NEVER suppress downstream invalidation, NEVER preserve stale concrete `.npkg` v3 blobs,
//!   and NEVER claim `zero_reproof_cutoff == true`.
//! - Executable RX sealing remains strictly gated by typed Gate 17 `.npkg` v3 admission.

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::cmp::Reverse;
use core::fmt;

use crate::core::{AbiId, Blake3Hex32, ContractId, VerifiedImplSlot};
use crate::merkle_world::{
    check_dep_cut_unaffected, load_pareto_frontier, lookup_equiv_edge, record_equiv_edge,
    EquivEdgeReceipt, ParetoAdmissionTier, ParetoCandidate, MAX_PARETO_CT_LEVEL,
};
use crate::storage_port::{verify_blob_digest, ContractStoreEntry, SlotStoragePort, StoreError};
use crate::ucm_namespace::{
    get_snapshot, NamespaceSnapshot, PatchEntry, TermBinding, E_UCM_CAPACITY_EXCEEDED,
    E_UCM_CLOSURE_BLOB_MISSING, MAX_UCM_CALLEE_ROOTS, MAX_UCM_TERMS,
};

/// Hard cap on transitive propagation depth across caller chains.
pub const MAX_PROPAGATE_DEPTH: usize = 64;

/// Hard cap on BFS/topological traversal steps during propagation.
pub const MAX_PROPAGATE_STEPS: usize = 16_384;

/// Fail-closed error code: dependency cycle encountered in affected or post-rewrite graph.
pub const E_UCM_PROPAGATE_CYCLE: &str = "E_UCM_PROPAGATE_CYCLE";

/// Fail-closed error code: invalid, empty, or no-op propagation request.
pub const E_UCM_PROPAGATE_INVALID: &str = "E_UCM_PROPAGATE_INVALID";

/// Fail-closed error code: transitive caller depth exceeded [`MAX_PROPAGATE_DEPTH`].
pub const E_UCM_PROPAGATE_DEPTH_EXCEEDED: &str = "E_UCM_PROPAGATE_DEPTH_EXCEEDED";

/// Fail-closed error code: term binding has `spec_id == None` when Pareto resolution requires one.
pub const E_UCM_NO_SPEC_ID: &str = "E_UCM_NO_SPEC_ID";

/// Fail-closed error code: unrecognized or non-canonical target ISA tag.
pub const E_UCM_INVALID_ISA: &str = "E_UCM_INVALID_ISA";

/// Fail-closed error code: no Pareto candidate matches the requested `(spec_id, isa)` and budgets.
pub const E_UCM_PARETO_NO_CANDIDATE: &str = "E_UCM_PARETO_NO_CANDIDATE";

/// Fail-closed error code: only `StructuralUnadmitted` candidates matched while proof admission
/// was required.
pub const E_UCM_PARETO_UNADMITTED: &str = "E_UCM_PARETO_UNADMITTED";

/// Fail-closed error code: invalid semantic equivalence edge registration request.
pub const E_UCM_EQUIV_INVALID: &str = "E_UCM_EQUIV_INVALID";

fn prop_err(code: &'static str, detail: impl fmt::Display) -> StoreError {
    StoreError::Storage(format!("{code}: {detail}"))
}

/// Normalize a user-supplied target ISA tag to the canonical `NpkgCoreIsaProfile::as_str()` tag
/// used by `merkle_world` Pareto frontiers.
///
/// Accepts both hyphenated canonical tags (`x86_64-baseline`, `x86_64-avx2`, `x86_64-avx512vl`,
/// `aarch64-neon`, `wasm32`, `riscv64`) and ergonomic underscore/short aliases
/// (`x86_64_baseline`, `x86_64_avx2`, `x86_64_avx512`, `x86_64-avx512`, `x86_64_avx512vl`,
/// `aarch64`, `aarch64_neon`). Fails closed with [`E_UCM_INVALID_ISA`] on any other value.
pub fn normalize_pareto_isa_tag(raw: &str) -> Result<&'static str, StoreError> {
    match raw {
        "x86_64-baseline" | "x86_64_baseline" => Ok("x86_64-baseline"),
        "x86_64-avx2" | "x86_64_avx2" => Ok("x86_64-avx2"),
        "x86_64-avx512vl" | "x86_64_avx512vl" | "x86_64-avx512" | "x86_64_avx512" => {
            Ok("x86_64-avx512vl")
        }
        "aarch64-neon" | "aarch64_neon" | "aarch64" => Ok("aarch64-neon"),
        "wasm32" => Ok("wasm32"),
        "riscv64" => Ok("riscv64"),
        other => Err(prop_err(
            E_UCM_INVALID_ISA,
            format!(
                "unsupported ISA tag `{other}`; expected one of x86_64-baseline, x86_64-avx2, \
                 x86_64-avx512vl, aarch64-neon, wasm32, riscv64"
            ),
        )),
    }
}

/// Honest, closed provenance classification for a propagated callee rewrite.
///
/// - [`Self::AlphaIdentical`]: `old_root == new_root` (identical alpha-normalized `NFD1` DAG) —
///   the ONLY variant where [`Self::is_zero_reproof`] is `true`.
/// - [`Self::EquivEdgeAdvisoryUnverified`]: an `EquivEdgeRecord` exists in `merkle_world` with
///   matching `signature_digest`, unaffected `dep_cut_mask == 0`, and a CAS-stored `proof_blob`.
///   Because `equiv-register` checks CAS blob existence only (NOT Lean kernel proof replay) and
///   concrete `call_sw` `.npkg` v3 artifacts bind exact callee bytes + `peakStackFn`, this variant
///   ALWAYS reports `is_zero_reproof() == false`, clears stale concrete `.npkg` v3 blobs, rewrites
///   `NFD1` consistently, and requires downstream re-verification.
/// - [`Self::NoneReproofRequired`]: no equivalence edge advisory applies; full re-verification
///   is required.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CutoffReason {
    AlphaIdentical,
    EquivEdgeAdvisoryUnverified {
        proof_blob: Blake3Hex32,
        dep_cut_mask: u64,
    },
    NoneReproofRequired,
}

impl CutoffReason {
    /// Returns `true` strictly iff the rewrite is alpha-identical (`old_root == new_root`) and
    /// requires zero downstream re-verification.
    #[must_use]
    pub const fn is_zero_reproof(&self) -> bool {
        match self {
            Self::AlphaIdentical => true,
            Self::EquivEdgeAdvisoryUnverified {
                proof_blob: _,
                dep_cut_mask: _,
            }
            | Self::NoneReproofRequired => false,
        }
    }

    /// Stable diagnostic string tag for CLI and JSON output.
    #[must_use]
    pub const fn kind_str(&self) -> &'static str {
        match self {
            Self::AlphaIdentical => "alpha_identical",
            Self::EquivEdgeAdvisoryUnverified {
                proof_blob: _,
                dep_cut_mask: _,
            } => "equiv_edge_advisory_unverified",
            Self::NoneReproofRequired => "none_reproof_required",
        }
    }

    /// Returns the referenced CAS `proof_blob` digest if an advisory `EquivEdgeRecord` matched.
    #[must_use]
    pub const fn equiv_edge_proof_blob(&self) -> Option<&Blake3Hex32> {
        match self {
            Self::EquivEdgeAdvisoryUnverified {
                proof_blob,
                dep_cut_mask: _,
            } => Some(proof_blob),
            Self::AlphaIdentical | Self::NoneReproofRequired => None,
        }
    }
}

/// Output of an optional `NFD1` DAG rewrite hook supplied by the caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagRewriteResult {
    pub new_dag_blob: Blake3Hex32,
    pub new_dag_root: Blake3Hex32,
}

/// Per-caller rewrite record emitted inside [`PropagationOutcome`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PropagatedTermRecord {
    pub path: String,
    pub old_callee_root: Blake3Hex32,
    pub new_callee_root: Blake3Hex32,
    pub rewritten_callees: Vec<(Blake3Hex32, Blake3Hex32)>,
    pub old_dag_root: Blake3Hex32,
    pub new_dag_root: Blake3Hex32,
    pub old_dag_blob: Blake3Hex32,
    pub new_dag_blob: Blake3Hex32,
    pub nfd1_rewritten: bool,
    pub cutoff_reason: CutoffReason,
    pub reproof_required: bool,
    pub cleared_stale_npkg: bool,
    pub depth: usize,
}

/// Deterministic, fail-closed result of propagating a callee rewrite across a
/// [`NamespaceSnapshot`].
///
/// Private fields prevent external forgery of `execution_admitted` or `zero_reproof_cutoff`
/// (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_namespace::NamespaceSnapshot;
/// use noble_store_core::ucm_propagate::PropagationOutcome;
///
/// fn forge(h: Blake3Hex32) -> PropagationOutcome {
///     PropagationOutcome {
///         old_root: h.clone(),
///         new_root: h,
///         new_snapshot: NamespaceSnapshot::empty(),
///         rewritten_terms: Vec::new(),
///         cutoff_terms: Vec::new(),
///         reproof_required_terms: Vec::new(),
///         unaffected_terms: 0,
///         zero_reproof_cutoff: true,
///         no_op: false,
///         equiv_edge_matched: None,
///         patches_consumed: 0,
///         alpha_patches_pruned: 0,
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PropagationOutcome {
    old_root: Blake3Hex32,
    new_root: Blake3Hex32,
    new_snapshot: NamespaceSnapshot,
    rewritten_terms: Vec<PropagatedTermRecord>,
    cutoff_terms: Vec<String>,
    reproof_required_terms: Vec<String>,
    unaffected_terms: usize,
    zero_reproof_cutoff: bool,
    no_op: bool,
    equiv_edge_matched: Option<Blake3Hex32>,
    patches_consumed: usize,
    alpha_patches_pruned: usize,
    execution_admitted: bool,
}

impl PropagationOutcome {
    #[must_use]
    pub const fn old_root(&self) -> &Blake3Hex32 {
        &self.old_root
    }

    #[must_use]
    pub const fn new_root(&self) -> &Blake3Hex32 {
        &self.new_root
    }

    #[must_use]
    pub const fn new_snapshot(&self) -> &NamespaceSnapshot {
        &self.new_snapshot
    }

    #[must_use]
    pub fn into_new_snapshot(self) -> NamespaceSnapshot {
        self.new_snapshot
    }

    #[must_use]
    pub fn rewritten_terms(&self) -> &[PropagatedTermRecord] {
        self.rewritten_terms.as_slice()
    }

    #[must_use]
    pub fn cutoff_terms(&self) -> &[String] {
        self.cutoff_terms.as_slice()
    }

    #[must_use]
    pub fn reproof_required_terms(&self) -> &[String] {
        self.reproof_required_terms.as_slice()
    }

    #[must_use]
    pub const fn unaffected_terms(&self) -> usize {
        self.unaffected_terms
    }

    #[must_use]
    pub const fn zero_reproof_cutoff(&self) -> bool {
        self.zero_reproof_cutoff
    }

    /// Returns `true` iff 0 callers were rewritten and 0 patches were consumed, so `new_snapshot`
    /// retains the input snapshot's exact generation without advancing the branch head.
    #[must_use]
    pub const fn no_op(&self) -> bool {
        self.no_op
    }

    /// Returns the CAS `proof_blob` digest of a matched advisory `EquivEdgeRecord`, if any.
    #[must_use]
    pub const fn equiv_edge_matched(&self) -> Option<&Blake3Hex32> {
        self.equiv_edge_matched.as_ref()
    }

    /// Honest provenance label for [`Self::equiv_edge_matched`].
    #[must_use]
    pub const fn equiv_edge_status(&self) -> &'static str {
        match self.equiv_edge_matched {
            Some(_) => "unverified_cas_blob_ref",
            None => "none",
        }
    }

    #[must_use]
    pub const fn patches_consumed(&self) -> usize {
        self.patches_consumed
    }

    /// Number of redundant `alpha_equivalent` patches pruned from `snap.patches` during this pass.
    #[must_use]
    pub const fn alpha_patches_pruned(&self) -> usize {
        self.alpha_patches_pruned
    }

    /// Always returns `false`: propagation updates namespace metadata and `NFD1` DAGs only;
    /// executable RX sealing remains strictly gated by typed Gate 17 `.npkg` v3 admission.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

struct ReadOnlyStorageAdapter<'a, S: SlotStoragePort> {
    inner: &'a S,
}

impl<S: SlotStoragePort> SlotStoragePort for ReadOnlyStorageAdapter<'_, S> {
    fn put_contract(&mut self, _entry: &ContractStoreEntry) -> Result<(), StoreError> {
        Err(prop_err(
            E_UCM_PROPAGATE_INVALID,
            "read-only propagation storage cannot write contracts",
        ))
    }

    fn get_contract(
        &self,
        contract_id: &ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.inner.get_contract(contract_id)
    }

    fn put_blob_verified(
        &mut self,
        _expected_digest: &Blake3Hex32,
        _bytes: &[u8],
    ) -> Result<(), StoreError> {
        Err(prop_err(
            E_UCM_PROPAGATE_INVALID,
            "read-only propagation storage cannot write blobs",
        ))
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        self.inner.get_blob(digest)
    }

    fn read_active_slot(&self, abi_id: &AbiId) -> Result<Option<VerifiedImplSlot>, StoreError> {
        self.inner.read_active_slot(abi_id)
    }

    fn commit_slot_atomic(&mut self, _slot: VerifiedImplSlot) -> Result<(), StoreError> {
        Err(prop_err(
            E_UCM_PROPAGATE_INVALID,
            "read-only propagation storage cannot commit slots",
        ))
    }
}

/// Propagate the earliest pending non-alpha-equivalent [`PatchEntry`] recorded in `snap.patches`
/// using read-only storage (no `NFD1` blob rewriting).
pub fn propagate_patch_in_snapshot<S: SlotStoragePort>(
    storage: &S,
    snap: &NamespaceSnapshot,
    equiv_edges_root: Option<&Blake3Hex32>,
) -> Result<PropagationOutcome, StoreError> {
    let mut ro = ReadOnlyStorageAdapter { inner: storage };
    propagate_patch_in_snapshot_with_hook(&mut ro, snap, equiv_edges_root, |_, _, _, _, _| {
        Ok(None)
    })
}

/// Propagate the earliest pending non-alpha-equivalent [`PatchEntry`] recorded in `snap.patches`,
/// invoking `rewrite_dag` on rewritten callers when an `NFD1` blob update is desired.
pub fn propagate_patch_in_snapshot_with_hook<S, F>(
    storage: &mut S,
    snap: &NamespaceSnapshot,
    equiv_edges_root: Option<&Blake3Hex32>,
    rewrite_dag: F,
) -> Result<PropagationOutcome, StoreError>
where
    S: SlotStoragePort,
    F: FnMut(
        &mut S,
        &str,
        &TermBinding,
        &[(Blake3Hex32, Blake3Hex32)],
        &BTreeMap<Blake3Hex32, Blake3Hex32>,
    ) -> Result<Option<DagRewriteResult>, StoreError>,
{
    snap.validate()?;
    let pending = select_pending_patch(&snap.patches)?;
    let old_root = pending.old_root.clone();
    let new_root = pending.new_root.clone();
    propagate_explicit_rewrite_with_hook(
        storage,
        snap,
        equiv_edges_root,
        &old_root,
        &new_root,
        rewrite_dag,
    )
}

/// Propagate an explicit `(old_root -> new_root)` rewrite across `snap.terms` using read-only
/// storage (no `NFD1` blob rewriting).
pub fn propagate_explicit_rewrite<S: SlotStoragePort>(
    storage: &S,
    snap: &NamespaceSnapshot,
    equiv_edges_root: Option<&Blake3Hex32>,
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
) -> Result<PropagationOutcome, StoreError> {
    let mut ro = ReadOnlyStorageAdapter { inner: storage };
    propagate_explicit_rewrite_with_hook(
        &mut ro,
        snap,
        equiv_edges_root,
        old_root,
        new_root,
        |_, _, _, _, _| Ok(None),
    )
}

struct WaveState<'a> {
    root_old: &'a Blake3Hex32,
    root_cutoff: &'a CutoffReason,
    next_terms: BTreeMap<String, TermBinding>,
    root_rewrites: BTreeMap<Blake3Hex32, Blake3Hex32>,
    invalidated_roots: BTreeSet<Blake3Hex32>,
    rewritten_terms: Vec<PropagatedTermRecord>,
    cutoff_terms: Vec<String>,
    reproof_required_terms: Vec<String>,
}

/// Propagate an explicit `(old_root -> new_root)` rewrite across `snap.terms` in deterministic,
/// cycle-safe topological order with honest provenance tracking and optional `NFD1` rewriting.
///
/// The `rewrite_dag` hook receives BOTH the ordered list of `(old_callee_root, new_callee_root)`
/// pairs matched by this caller AND the full `&BTreeMap<Blake3Hex32, Blake3Hex32>` of active
/// rewrites so diamond callers rewrite all changed callees in a single pass.
pub fn propagate_explicit_rewrite_with_hook<S, F>(
    storage: &mut S,
    snap: &NamespaceSnapshot,
    equiv_edges_root: Option<&Blake3Hex32>,
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
    mut rewrite_dag: F,
) -> Result<PropagationOutcome, StoreError>
where
    S: SlotStoragePort,
    F: FnMut(
        &mut S,
        &str,
        &TermBinding,
        &[(Blake3Hex32, Blake3Hex32)],
        &BTreeMap<Blake3Hex32, Blake3Hex32>,
    ) -> Result<Option<DagRewriteResult>, StoreError>,
{
    snap.validate()?;
    if old_root == new_root {
        return Err(prop_err(
            E_UCM_PROPAGATE_INVALID,
            "cannot propagate no-op rewrite where old_root == new_root",
        ));
    }
    if snap.terms.len() > MAX_UCM_TERMS {
        return Err(prop_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!("snapshot terms count {} exceeds {MAX_UCM_TERMS}", snap.terms.len()),
        ));
    }

    let topo_plan = build_affected_topological_order(snap, old_root, new_root)?;
    let root_cutoff = determine_cutoff_reason(storage, snap, equiv_edges_root, old_root, new_root)?;

    let mut state = WaveState {
        root_old: old_root,
        root_cutoff: &root_cutoff,
        next_terms: snap.terms.clone(),
        root_rewrites: BTreeMap::new(),
        invalidated_roots: BTreeSet::new(),
        rewritten_terms: Vec::new(),
        cutoff_terms: Vec::new(),
        reproof_required_terms: Vec::new(),
    };
    state.root_rewrites.insert(old_root.clone(), new_root.clone());
    if !root_cutoff.is_zero_reproof() {
        state.invalidated_roots.insert(old_root.clone());
    }

    for (caller_path, depth) in &topo_plan {
        let Some(existing) = state.next_terms.get(caller_path).cloned() else {
            continue;
        };
        apply_invalidated_caller(
            storage,
            &mut state,
            caller_path,
            existing,
            *depth,
            &mut rewrite_dag,
        )?;
    }

    verify_post_rewrite_acyclic(&state.next_terms, &state.rewritten_terms)?;
    finalize_propagation_outcome(snap, old_root, new_root, &root_cutoff, state)
}

fn maybe_apply_dag_hook<S, F>(
    storage: &mut S,
    state: &mut WaveState<'_>,
    caller_path: &str,
    existing_dag_root: &Blake3Hex32,
    updated_binding: &mut TermBinding,
    matched_rewrites: &[(Blake3Hex32, Blake3Hex32)],
    rewrite_dag: &mut F,
) -> Result<bool, StoreError>
where
    S: SlotStoragePort,
    F: FnMut(
        &mut S,
        &str,
        &TermBinding,
        &[(Blake3Hex32, Blake3Hex32)],
        &BTreeMap<Blake3Hex32, Blake3Hex32>,
    ) -> Result<Option<DagRewriteResult>, StoreError>,
{
    if matched_rewrites.is_empty() {
        return Ok(false);
    }
    let Some(DagRewriteResult {
        new_dag_blob,
        new_dag_root,
    }) = rewrite_dag(
        storage,
        caller_path,
        updated_binding,
        matched_rewrites,
        &state.root_rewrites,
    )?
    else {
        return Ok(false);
    };
    let changed = new_dag_root != updated_binding.dag_root || new_dag_blob != updated_binding.dag_blob;
    if &new_dag_root != existing_dag_root {
        state
            .root_rewrites
            .insert(existing_dag_root.clone(), new_dag_root.clone());
    }
    updated_binding.dag_blob = new_dag_blob;
    updated_binding.dag_root = new_dag_root;
    Ok(changed)
}

fn collect_matching_rewrites(
    callees: &[Blake3Hex32],
    rewrites: &BTreeMap<Blake3Hex32, Blake3Hex32>,
) -> Vec<(Blake3Hex32, Blake3Hex32)> {
    let mut pairs = Vec::new();
    for c in callees {
        if let Some(new_c) = rewrites.get(c) {
            if c != new_c {
                pairs.push((c.clone(), new_c.clone()));
            }
        }
    }
    pairs
}

fn resolve_caller_trigger(
    existing: &TermBinding,
    state: &WaveState<'_>,
) -> Option<(Vec<(Blake3Hex32, Blake3Hex32)>, Blake3Hex32, Blake3Hex32)> {
    let matched_rewrites = collect_matching_rewrites(&existing.callee_roots, &state.root_rewrites);
    let invalidated_trigger = existing
        .callee_roots
        .iter()
        .find(|r| state.invalidated_roots.contains(*r))
        .cloned();
    let (trig_old, trig_new) = matched_rewrites
        .first()
        .cloned()
        .or_else(|| invalidated_trigger.map(|inv| (inv.clone(), inv)))?;
    Some((matched_rewrites, trig_old, trig_new))
}

struct InvalidatedRecordInputs {
    caller_path: String,
    existing: TermBinding,
    updated_binding: TermBinding,
    trig_old: Blake3Hex32,
    trig_new: Blake3Hex32,
    matched_rewrites: Vec<(Blake3Hex32, Blake3Hex32)>,
    direct_root_caller: bool,
    nfd1_rewritten: bool,
    cleared_stale_npkg: bool,
    depth: usize,
}

fn record_invalidated_caller(state: &mut WaveState<'_>, inp: InvalidatedRecordInputs) {
    let InvalidatedRecordInputs {
        caller_path,
        existing,
        updated_binding,
        trig_old,
        trig_new,
        matched_rewrites,
        direct_root_caller,
        nfd1_rewritten,
        cleared_stale_npkg,
        depth,
    } = inp;
    state.invalidated_roots.insert(existing.dag_root.clone());
    if updated_binding.dag_root != existing.dag_root {
        state.invalidated_roots.insert(updated_binding.dag_root.clone());
    }
    state
        .next_terms
        .insert(caller_path.clone(), updated_binding.clone());
    state.reproof_required_terms.push(caller_path.clone());
    let cutoff_reason = if direct_root_caller {
        state.root_cutoff.clone()
    } else {
        CutoffReason::NoneReproofRequired
    };
    state.rewritten_terms.push(PropagatedTermRecord {
        path: caller_path,
        old_callee_root: trig_old,
        new_callee_root: trig_new,
        rewritten_callees: matched_rewrites,
        old_dag_root: existing.dag_root,
        new_dag_root: updated_binding.dag_root,
        old_dag_blob: existing.dag_blob,
        new_dag_blob: updated_binding.dag_blob,
        nfd1_rewritten,
        cutoff_reason,
        reproof_required: true,
        cleared_stale_npkg,
        depth,
    });
}

fn apply_invalidated_caller<S, F>(
    storage: &mut S,
    state: &mut WaveState<'_>,
    caller_path: &str,
    existing: TermBinding,
    depth: usize,
    rewrite_dag: &mut F,
) -> Result<(), StoreError>
where
    S: SlotStoragePort,
    F: FnMut(
        &mut S,
        &str,
        &TermBinding,
        &[(Blake3Hex32, Blake3Hex32)],
        &BTreeMap<Blake3Hex32, Blake3Hex32>,
    ) -> Result<Option<DagRewriteResult>, StoreError>,
{
    let Some((matched_rewrites, trig_old, trig_new)) = resolve_caller_trigger(&existing, state)
    else {
        return Ok(());
    };

    let direct_root_caller = existing.callee_roots.contains(state.root_old);
    let mut updated_binding = existing.clone();
    updated_binding.callee_roots =
        rewrite_callee_roots_map(&existing.callee_roots, &state.root_rewrites)?;
    let nfd1_rewritten = maybe_apply_dag_hook(
        storage,
        state,
        caller_path,
        &existing.dag_root,
        &mut updated_binding,
        &matched_rewrites,
        rewrite_dag,
    )?;

    if updated_binding.callee_roots.contains(&updated_binding.dag_root) {
        return Err(prop_err(
            E_UCM_PROPAGATE_CYCLE,
            format!(
                "post-rewrite self-referential cycle on `{caller_path}` (dag_root `{}` in callee_roots)",
                updated_binding.dag_root.to_hex()
            ),
        ));
    }

    let cleared_stale_npkg = updated_binding.npkg_v3_blob.take().is_some();
    updated_binding.validate()?;
    record_invalidated_caller(
        state,
        InvalidatedRecordInputs {
            caller_path: caller_path.to_string(),
            existing,
            updated_binding,
            trig_old,
            trig_new,
            matched_rewrites,
            direct_root_caller,
            nfd1_rewritten,
            cleared_stale_npkg,
            depth,
        },
    );
    Ok(())
}

fn finalize_propagation_outcome(
    snap: &NamespaceSnapshot,
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
    root_cutoff: &CutoffReason,
    state: WaveState<'_>,
) -> Result<PropagationOutcome, StoreError> {
    let matching_patches = count_matching_patches(&snap.patches, old_root, new_root);
    let equiv_edge_matched = root_cutoff.equiv_edge_proof_blob().cloned();

    if state.rewritten_terms.is_empty() && matching_patches == 0 {
        return Ok(PropagationOutcome {
            old_root: old_root.clone(),
            new_root: new_root.clone(),
            new_snapshot: snap.clone(),
            rewritten_terms: Vec::new(),
            cutoff_terms: Vec::new(),
            reproof_required_terms: Vec::new(),
            unaffected_terms: snap.terms.len(),
            zero_reproof_cutoff: false,
            no_op: true,
            equiv_edge_matched,
            patches_consumed: 0,
            alpha_patches_pruned: 0,
            execution_admitted: false,
        });
    }

    let (remaining_patches, patches_consumed, alpha_patches_pruned) =
        consume_matching_and_prune_alpha_patches(&snap.patches, old_root, new_root);
    let parent_digest = snap.snapshot_digest()?;
    let next_gen = snap.generation.checked_add(1).ok_or_else(|| {
        prop_err(
            E_UCM_CAPACITY_EXCEEDED,
            "namespace generation counter overflowed u64::MAX",
        )
    })?;
    let new_snapshot = NamespaceSnapshot {
        generation: next_gen,
        parent_snapshot: Some(parent_digest),
        terms: state.next_terms,
        patches: remaining_patches,
    };
    new_snapshot.validate()?;

    let unaffected_terms = snap.terms.len().saturating_sub(state.rewritten_terms.len());
    let zero_reproof_cutoff =
        !state.cutoff_terms.is_empty() && state.reproof_required_terms.is_empty();
    Ok(PropagationOutcome {
        old_root: old_root.clone(),
        new_root: new_root.clone(),
        new_snapshot,
        rewritten_terms: state.rewritten_terms,
        cutoff_terms: state.cutoff_terms,
        reproof_required_terms: state.reproof_required_terms,
        unaffected_terms,
        zero_reproof_cutoff,
        no_op: false,
        equiv_edge_matched,
        patches_consumed,
        alpha_patches_pruned,
        execution_admitted: false,
    })
}

fn select_pending_patch(patches: &[PatchEntry]) -> Result<&PatchEntry, StoreError> {
    patches
        .iter()
        .find(|p| !p.alpha_equivalent && p.old_root != p.new_root)
        .ok_or_else(|| {
            prop_err(
                E_UCM_PROPAGATE_INVALID,
                "snapshot contains no pending non-alpha-equivalent patch to propagate",
            )
        })
}

fn count_matching_patches(
    patches: &[PatchEntry],
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
) -> usize {
    patches
        .iter()
        .filter(|p| &p.old_root == old_root && &p.new_root == new_root)
        .count()
}

fn consume_matching_and_prune_alpha_patches(
    patches: &[PatchEntry],
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
) -> (Vec<PatchEntry>, usize, usize) {
    let mut remaining = Vec::with_capacity(patches.len());
    let mut consumed = 0usize;
    let mut alpha_pruned = 0usize;
    for patch in patches {
        if &patch.old_root == old_root && &patch.new_root == new_root {
            consumed = consumed.saturating_add(1);
        } else if patch.alpha_equivalent || patch.old_root == patch.new_root {
            alpha_pruned = alpha_pruned.saturating_add(1);
        } else {
            remaining.push(patch.clone());
        }
    }
    (remaining, consumed, alpha_pruned)
}

fn rewrite_callee_roots_map(
    callees: &[Blake3Hex32],
    rewrites: &BTreeMap<Blake3Hex32, Blake3Hex32>,
) -> Result<Vec<Blake3Hex32>, StoreError> {
    let mut next_set: BTreeSet<Blake3Hex32> = BTreeSet::new();
    for c in callees {
        let mapped = match rewrites.get(c) {
            Some(replacement) => replacement.clone(),
            None => c.clone(),
        };
        next_set.insert(mapped);
    }
    if next_set.len() > MAX_UCM_CALLEE_ROOTS {
        return Err(prop_err(
            E_UCM_CAPACITY_EXCEEDED,
            format!(
                "rewritten callee_roots count {} exceeds {MAX_UCM_CALLEE_ROOTS}",
                next_set.len()
            ),
        ));
    }
    Ok(next_set.into_iter().collect())
}

fn build_reverse_callee_index(
    terms: &BTreeMap<String, TermBinding>,
) -> BTreeMap<&Blake3Hex32, Vec<&str>> {
    let mut rev_edges: BTreeMap<&Blake3Hex32, Vec<&str>> = BTreeMap::new();
    for (path, binding) in terms {
        for callee in &binding.callee_roots {
            rev_edges.entry(callee).or_default().push(path.as_str());
        }
    }
    rev_edges
}

fn validate_affected_caller_acyclic(
    caller_path: &str,
    caller_binding: &TermBinding,
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
) -> Result<(), StoreError> {
    if &caller_binding.dag_root == old_root {
        return Err(prop_err(
            E_UCM_PROPAGATE_CYCLE,
            format!(
                "dependency cycle detected reaching back to old_root `{}` via `{caller_path}`",
                old_root.to_hex()
            ),
        ));
    }
    if &caller_binding.dag_root == new_root {
        return Err(prop_err(
            E_UCM_PROPAGATE_CYCLE,
            format!(
                "post-rewrite dependency cycle: affected term `{caller_path}` has dag_root == new_root `{}`",
                new_root.to_hex()
            ),
        ));
    }
    if caller_binding.callee_roots.contains(&caller_binding.dag_root) {
        return Err(prop_err(
            E_UCM_PROPAGATE_CYCLE,
            format!("self-referential dependency cycle on `{caller_path}`"),
        ));
    }
    Ok(())
}

fn build_affected_topological_order(
    snap: &NamespaceSnapshot,
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
) -> Result<Vec<(String, usize)>, StoreError> {
    let rev_edges = build_reverse_callee_index(&snap.terms);
    let mut affected: BTreeSet<String> = BTreeSet::new();
    let mut visited_roots: BTreeSet<&Blake3Hex32> = BTreeSet::new();
    let mut queue: VecDeque<(&Blake3Hex32, usize)> = VecDeque::new();
    visited_roots.insert(old_root);
    queue.push_back((old_root, 0));

    let mut steps = 0usize;
    while let Some((curr_root, curr_depth)) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps > MAX_PROPAGATE_STEPS {
            return Err(prop_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("propagation discovery exceeded {MAX_PROPAGATE_STEPS} steps"),
            ));
        }
        let Some(callers) = rev_edges.get(curr_root) else {
            continue;
        };
        for &caller_path in callers {
            let next_depth = curr_depth.saturating_add(1);
            if next_depth > MAX_PROPAGATE_DEPTH {
                return Err(prop_err(
                    E_UCM_PROPAGATE_DEPTH_EXCEEDED,
                    format!(
                        "caller `{caller_path}` exceeds MAX_PROPAGATE_DEPTH ({MAX_PROPAGATE_DEPTH})"
                    ),
                ));
            }
            let Some(caller_binding) = snap.terms.get(caller_path) else {
                continue;
            };
            validate_affected_caller_acyclic(caller_path, caller_binding, old_root, new_root)?;
            if affected.insert(caller_path.to_string()) && visited_roots.insert(&caller_binding.dag_root) {
                queue.push_back((&caller_binding.dag_root, next_depth));
            }
        }
    }

    kahn_topological_sort(&snap.terms, &affected, Some(MAX_PROPAGATE_DEPTH))
}

fn verify_post_rewrite_acyclic(
    next_terms: &BTreeMap<String, TermBinding>,
    rewritten_terms: &[PropagatedTermRecord],
) -> Result<(), StoreError> {
    if rewritten_terms.is_empty() {
        return Ok(());
    }
    let mut root_to_paths: BTreeMap<&Blake3Hex32, Vec<&str>> = BTreeMap::new();
    for (path, binding) in next_terms {
        root_to_paths
            .entry(&binding.dag_root)
            .or_default()
            .push(path.as_str());
    }

    let mut closure: BTreeSet<String> = BTreeSet::new();
    let mut queue: VecDeque<String> = VecDeque::new();
    for rec in rewritten_terms {
        if closure.insert(rec.path.clone()) {
            queue.push_back(rec.path.clone());
        }
    }

    let mut steps = 0usize;
    while let Some(curr_path) = queue.pop_front() {
        steps = steps.saturating_add(1);
        if steps > MAX_PROPAGATE_STEPS {
            return Err(prop_err(
                E_UCM_CAPACITY_EXCEEDED,
                format!("post-rewrite acyclicity audit exceeded {MAX_PROPAGATE_STEPS} steps"),
            ));
        }
        let Some(binding) = next_terms.get(&curr_path) else {
            continue;
        };
        if binding.callee_roots.contains(&binding.dag_root) {
            return Err(prop_err(
                E_UCM_PROPAGATE_CYCLE,
                format!("post-rewrite self-referential cycle on `{curr_path}`"),
            ));
        }
        for callee_root in &binding.callee_roots {
            if let Some(providers) = root_to_paths.get(callee_root) {
                for &prov_path in providers {
                    if closure.insert(prov_path.to_string()) {
                        queue.push_back(prov_path.to_string());
                    }
                }
            }
        }
    }

    let _ordered = kahn_topological_sort(next_terms, &closure, None)?;
    Ok(())
}

struct AffectedDagGraph {
    in_degree: BTreeMap<String, usize>,
    dependents: BTreeMap<String, BTreeSet<String>>,
    depths: BTreeMap<String, usize>,
}

fn build_affected_dag_graph(
    terms: &BTreeMap<String, TermBinding>,
    affected: &BTreeSet<String>,
) -> Result<AffectedDagGraph, StoreError> {
    let mut root_to_affected: BTreeMap<&Blake3Hex32, Vec<&str>> = BTreeMap::new();
    for path in affected {
        if let Some(binding) = terms.get(path.as_str()) {
            root_to_affected
                .entry(&binding.dag_root)
                .or_default()
                .push(path.as_str());
        }
    }

    let mut in_degree: BTreeMap<String, usize> = BTreeMap::new();
    let mut dependents: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut depths: BTreeMap<String, usize> = BTreeMap::new();
    for path in affected {
        in_degree.insert(path.clone(), 0);
        depths.insert(path.clone(), 1);
    }

    for caller_path in affected {
        let Some(caller_binding) = terms.get(caller_path.as_str()) else {
            continue;
        };
        let mut upstream_paths: BTreeSet<&str> = BTreeSet::new();
        for callee in &caller_binding.callee_roots {
            if let Some(providers) = root_to_affected.get(callee) {
                upstream_paths.extend(providers.iter().copied());
            }
        }
        for provider in upstream_paths {
            if provider == caller_path.as_str() {
                return Err(prop_err(
                    E_UCM_PROPAGATE_CYCLE,
                    format!("dependency self-cycle on `{caller_path}`"),
                ));
            }
            if dependents
                .entry(provider.to_string())
                .or_default()
                .insert(caller_path.clone())
            {
                if let Some(deg) = in_degree.get_mut(caller_path.as_str()) {
                    *deg = deg.saturating_add(1);
                }
            }
        }
    }

    Ok(AffectedDagGraph {
        in_degree,
        dependents,
        depths,
    })
}

fn kahn_topological_sort(
    terms: &BTreeMap<String, TermBinding>,
    affected: &BTreeSet<String>,
    max_depth: Option<usize>,
) -> Result<Vec<(String, usize)>, StoreError> {
    let mut graph = build_affected_dag_graph(terms, affected)?;
    let mut ready: BTreeSet<String> = graph
        .in_degree
        .iter()
        .filter(|&(_, &deg)| deg == 0)
        .map(|(path, _)| path.clone())
        .collect();

    let mut ordered: Vec<(String, usize)> = Vec::with_capacity(affected.len());
    while let Some(curr) = ready.pop_first() {
        let curr_depth = graph.depths.get(&curr).copied().unwrap_or(1);
        if let Some(limit) = max_depth {
            if curr_depth > limit {
                return Err(prop_err(
                    E_UCM_PROPAGATE_DEPTH_EXCEEDED,
                    format!("caller `{curr}` depth {curr_depth} exceeds {limit}"),
                ));
            }
        }
        ordered.push((curr.clone(), curr_depth));
        if let Some(nexts) = graph.dependents.get(&curr) {
            for next in nexts {
                let candidate_depth = curr_depth.saturating_add(1);
                if let Some(d) = graph.depths.get_mut(next) {
                    *d = (*d).max(candidate_depth);
                }
                if let Some(deg) = graph.in_degree.get_mut(next) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        ready.insert(next.clone());
                    }
                }
            }
        }
    }

    if ordered.len() != affected.len() {
        return Err(prop_err(
            E_UCM_PROPAGATE_CYCLE,
            format!(
                "dependency cycle detected among {} affected callers ({} resolved topologically)",
                affected.len(),
                ordered.len()
            ),
        ));
    }
    Ok(ordered)
}

fn verify_equiv_edge_proof_in_storage<S: SlotStoragePort>(
    storage: &S,
    proof_blob: &Blake3Hex32,
) -> Result<(), StoreError> {
    let bytes = match storage.get_blob(proof_blob)? {
        Some(raw) => raw,
        None => {
            return Err(prop_err(
                E_UCM_CLOSURE_BLOB_MISSING,
                format!(
                    "equivalence edge proof_blob `{}` missing from storage",
                    proof_blob.to_hex()
                ),
            ));
        }
    };
    if bytes.is_empty() {
        return Err(prop_err(
            E_UCM_EQUIV_INVALID,
            format!("equivalence edge proof_blob `{}` is empty", proof_blob.to_hex()),
        ));
    }
    verify_blob_digest(proof_blob, &bytes)
}

enum RootBindingScan {
    NotFound,
    Unique(TermBinding),
    Ambiguous,
}

fn scan_snapshot_for_root_binding(
    terms: &BTreeMap<String, TermBinding>,
    target_root: &Blake3Hex32,
) -> RootBindingScan {
    let mut matched: Option<&TermBinding> = None;
    for binding in terms.values() {
        if &binding.dag_root != target_root {
            continue;
        }
        match matched {
            None => matched = Some(binding),
            Some(first) => {
                if first.signature_digest != binding.signature_digest
                    || first.spec_id != binding.spec_id
                {
                    return RootBindingScan::Ambiguous;
                }
            }
        }
    }
    match matched {
        Some(found) => RootBindingScan::Unique(found.clone()),
        None => RootBindingScan::NotFound,
    }
}

fn find_term_binding_by_root<S: SlotStoragePort>(
    storage: &S,
    snap: &NamespaceSnapshot,
    target_root: &Blake3Hex32,
) -> Result<Option<TermBinding>, StoreError> {
    match scan_snapshot_for_root_binding(&snap.terms, target_root) {
        RootBindingScan::Unique(found) => return Ok(Some(found)),
        RootBindingScan::Ambiguous => return Ok(None),
        RootBindingScan::NotFound => {}
    }
    let mut cursor = snap.parent_snapshot.clone();
    let mut visited_parents: BTreeSet<Blake3Hex32> = BTreeSet::new();
    for _ in 0..MAX_PROPAGATE_DEPTH {
        let Some(parent_digest) = cursor else {
            break;
        };
        if !visited_parents.insert(parent_digest.clone()) {
            break;
        }
        if storage.get_blob(&parent_digest)?.is_none() {
            break;
        }
        let parent_snap = get_snapshot(storage, &parent_digest)?;
        match scan_snapshot_for_root_binding(&parent_snap.terms, target_root) {
            RootBindingScan::Unique(found) => return Ok(Some(found)),
            RootBindingScan::Ambiguous => return Ok(None),
            RootBindingScan::NotFound => {}
        }
        cursor = parent_snap.parent_snapshot;
    }
    Ok(None)
}

fn lookup_equiv_advisory<S: SlotStoragePort>(
    storage: &S,
    equiv_edges_root: Option<&Blake3Hex32>,
    lhs: &Blake3Hex32,
    rhs: &Blake3Hex32,
) -> Result<Option<CutoffReason>, StoreError> {
    let Some(root) = equiv_edges_root else {
        return Ok(None);
    };
    let Some(edge) = lookup_equiv_edge(storage, Some(root), lhs, rhs)? else {
        return Ok(None);
    };
    verify_equiv_edge_proof_in_storage(storage, edge.proof_blob())?;
    // Without an explicit changed-dependency bitmask, fail closed against any non-zero
    // `dep_cut_mask` by checking against the conservative `u64::MAX` mask.
    if !check_dep_cut_unaffected(u64::MAX, edge.dep_cut_mask()) {
        return Ok(None);
    }
    Ok(Some(CutoffReason::EquivEdgeAdvisoryUnverified {
        proof_blob: edge.proof_blob().clone(),
        dep_cut_mask: edge.dep_cut_mask(),
    }))
}

fn determine_cutoff_reason<S: SlotStoragePort>(
    storage: &S,
    snap: &NamespaceSnapshot,
    equiv_edges_root: Option<&Blake3Hex32>,
    old_root: &Blake3Hex32,
    new_root: &Blake3Hex32,
) -> Result<CutoffReason, StoreError> {
    let Some(old_b) = find_term_binding_by_root(storage, snap, old_root)? else {
        return Ok(CutoffReason::NoneReproofRequired);
    };
    let Some(new_b) = find_term_binding_by_root(storage, snap, new_root)? else {
        return Ok(CutoffReason::NoneReproofRequired);
    };
    if old_b.signature_digest != new_b.signature_digest {
        return Ok(CutoffReason::NoneReproofRequired);
    }
    if let Some(reason) = lookup_equiv_advisory(storage, equiv_edges_root, old_root, new_root)? {
        return Ok(reason);
    }
    if let (Some(old_spec), Some(new_spec)) = (&old_b.spec_id, &new_b.spec_id) {
        if old_spec != new_spec {
            if let Some(reason) =
                lookup_equiv_advisory(storage, equiv_edges_root, old_spec, new_spec)?
            {
                return Ok(reason);
            }
        }
    }
    Ok(CutoffReason::NoneReproofRequired)
}

// ---------------------------------------------------------------------------
// Pareto-Optimal Multi-ISA Resolution over `merkle_world`
// ---------------------------------------------------------------------------

/// Explicit budget parameters for [`resolve_ucm_term_pareto`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoResolveBudget {
    pub isa_tag: String,
    pub max_stack_bytes: u64,
    pub max_step_bound: Option<u64>,
    pub min_ct_level: u8,
    pub require_proof_admitted: bool,
}

/// Read-only diagnostic summary of a single Pareto frontier entry (including unadmitted entries).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoCandidateSummary {
    spec_id: Blake3Hex32,
    isa_tag: String,
    npkg_blob_blake3: Blake3Hex32,
    proof_blob_blake3: Blake3Hex32,
    step_bound: u64,
    stack_bytes: u64,
    code_bytes: u64,
    ct_level: u8,
    dep_cut_mask: u64,
    admission_tier: ParetoAdmissionTier,
}

impl ParetoCandidateSummary {
    fn from_candidate(cand: &ParetoCandidate) -> Self {
        Self {
            spec_id: cand.spec_id().clone(),
            isa_tag: cand.isa_tag().to_string(),
            npkg_blob_blake3: cand.npkg_blob_blake3().clone(),
            proof_blob_blake3: cand.proof_blob_blake3().clone(),
            step_bound: cand.step_bound(),
            stack_bytes: cand.stack_bytes(),
            code_bytes: cand.code_bytes(),
            ct_level: cand.ct_level(),
            dep_cut_mask: cand.dep_cut_mask(),
            admission_tier: cand.admission_tier(),
        }
    }

    #[must_use]
    pub const fn spec_id(&self) -> &Blake3Hex32 {
        &self.spec_id
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        self.isa_tag.as_str()
    }

    #[must_use]
    pub const fn npkg_blob_blake3(&self) -> &Blake3Hex32 {
        &self.npkg_blob_blake3
    }

    #[must_use]
    pub const fn proof_blob_blake3(&self) -> &Blake3Hex32 {
        &self.proof_blob_blake3
    }

    #[must_use]
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }

    #[must_use]
    pub const fn stack_bytes(&self) -> u64 {
        self.stack_bytes
    }

    #[must_use]
    pub const fn code_bytes(&self) -> u64 {
        self.code_bytes
    }

    #[must_use]
    pub const fn ct_level(&self) -> u8 {
        self.ct_level
    }

    #[must_use]
    pub const fn dep_cut_mask(&self) -> u64 {
        self.dep_cut_mask
    }

    #[must_use]
    pub const fn admission_tier(&self) -> ParetoAdmissionTier {
        self.admission_tier
    }

    #[must_use]
    pub const fn is_proof_admitted(&self) -> bool {
        self.admission_tier.is_proof_admitted()
    }
}

/// Complete Pareto resolution report carrying both the resolved optimal candidate (when present)
/// and full frontier diagnostics so callers never conflate `StructuralUnadmitted` with
/// `ProofAdmitted`.
///
/// Private fields prevent forging `execution_admitted: true` (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::ucm_propagate::ParetoResolutionReport;
///
/// fn forge(h: Blake3Hex32) -> ParetoResolutionReport {
///     ParetoResolutionReport {
///         matched_spec_id: h,
///         canonical_isa: String::from("x86_64-baseline"),
///         frontier_size: 1,
///         candidates_checked: 1,
///         proof_admitted_in_frontier: 1,
///         structural_unadmitted_in_frontier: 0,
///         admitted_candidate: None,
///         unadmitted_fallback: None,
///         execution_admitted: true,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoResolutionReport {
    matched_spec_id: Blake3Hex32,
    canonical_isa: String,
    frontier_size: usize,
    candidates_checked: usize,
    proof_admitted_in_frontier: usize,
    structural_unadmitted_in_frontier: usize,
    admitted_candidate: Option<ParetoCandidate>,
    unadmitted_fallback: Option<ParetoCandidateSummary>,
    execution_admitted: bool,
}

impl ParetoResolutionReport {
    #[must_use]
    pub const fn matched_spec_id(&self) -> &Blake3Hex32 {
        &self.matched_spec_id
    }

    #[must_use]
    pub fn canonical_isa(&self) -> &str {
        self.canonical_isa.as_str()
    }

    #[must_use]
    pub const fn frontier_size(&self) -> usize {
        self.frontier_size
    }

    #[must_use]
    pub const fn candidates_checked(&self) -> usize {
        self.candidates_checked
    }

    #[must_use]
    pub const fn proof_admitted_in_frontier(&self) -> usize {
        self.proof_admitted_in_frontier
    }

    #[must_use]
    pub const fn structural_unadmitted_in_frontier(&self) -> usize {
        self.structural_unadmitted_in_frontier
    }

    #[must_use]
    pub const fn admitted_candidate(&self) -> Option<&ParetoCandidate> {
        self.admitted_candidate.as_ref()
    }

    #[must_use]
    pub const fn unadmitted_fallback(&self) -> Option<&ParetoCandidateSummary> {
        self.unadmitted_fallback.as_ref()
    }

    /// Always returns `false`: Pareto resolution selects a CAS candidate only; executable RX
    /// sealing remains strictly gated by typed Gate 17 `.npkg` v3 admission.
    #[must_use]
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

fn validate_pareto_resolve_inputs(
    term: &TermBinding,
    budget: &ParetoResolveBudget,
) -> Result<(Blake3Hex32, &'static str), StoreError> {
    term.validate()?;
    let spec_id = match term.spec_id.as_ref() {
        Some(sid) => sid.clone(),
        None => {
            return Err(prop_err(
                E_UCM_NO_SPEC_ID,
                "term binding lacks a spec_id; attach `--spec-id <hex64>` before Pareto resolution",
            ));
        }
    };
    let canonical_isa = normalize_pareto_isa_tag(&budget.isa_tag)?;
    if budget.min_ct_level > MAX_PARETO_CT_LEVEL {
        return Err(prop_err(
            E_UCM_PROPAGATE_INVALID,
            format!(
                "min_ct_level {} exceeds MAX_PARETO_CT_LEVEL ({MAX_PARETO_CT_LEVEL})",
                budget.min_ct_level
            ),
        ));
    }
    if budget.max_step_bound == Some(0) {
        return Err(prop_err(
            E_UCM_PROPAGATE_INVALID,
            "max_step_bound must be > 0 when specified",
        ));
    }
    Ok((spec_id, canonical_isa))
}

fn candidate_meets_budget(cand: &ParetoCandidate, budget: &ParetoResolveBudget) -> bool {
    cand.stack_bytes() <= budget.max_stack_bytes
        && cand.ct_level() >= budget.min_ct_level
        && budget
            .max_step_bound
            .is_none_or(|ms| cand.step_bound() <= ms)
}

fn cmp_candidate_canonical(a: &ParetoCandidate, b: &ParetoCandidate) -> core::cmp::Ordering {
    (
        a.step_bound(),
        a.code_bytes(),
        a.stack_bytes(),
        Reverse(a.ct_level()),
        Reverse(a.admission_tier()),
        a.npkg_blob_blake3(),
        a.proof_blob_blake3(),
        a.dep_cut_mask(),
    )
        .cmp(&(
            b.step_bound(),
            b.code_bytes(),
            b.stack_bytes(),
            Reverse(b.ct_level()),
            Reverse(b.admission_tier()),
            b.npkg_blob_blake3(),
            b.proof_blob_blake3(),
            b.dep_cut_mask(),
        ))
}

/// Bridge a UCM [`TermBinding`]'s `spec_id` to `merkle_world::load_pareto_frontier` in one single
/// verified CAS read under explicit ISA, stack, step, and constant-time budgets.
pub fn resolve_ucm_term_pareto<S: SlotStoragePort>(
    storage: &S,
    pareto_egraph_root: Option<&Blake3Hex32>,
    term: &TermBinding,
    budget: &ParetoResolveBudget,
) -> Result<ParetoResolutionReport, StoreError> {
    let (spec_id, canonical_isa) = validate_pareto_resolve_inputs(term, budget)?;
    let frontier = load_pareto_frontier(storage, pareto_egraph_root, &spec_id, canonical_isa)?;
    let frontier_size = frontier.len();
    let proof_admitted_in_frontier = frontier.iter().filter(|c| c.is_proof_admitted()).count();
    let structural_unadmitted_in_frontier = frontier_size.saturating_sub(proof_admitted_in_frontier);

    let admitted_candidate = frontier
        .iter()
        .filter(|c| c.is_proof_admitted() && candidate_meets_budget(c, budget))
        .min_by(|a, b| cmp_candidate_canonical(a, b))
        .cloned();
    let unadmitted_fallback = if admitted_candidate.is_none() {
        frontier
            .iter()
            .filter(|c| !c.is_proof_admitted() && candidate_meets_budget(c, budget))
            .min_by(|a, b| cmp_candidate_canonical(a, b))
            .map(ParetoCandidateSummary::from_candidate)
    } else {
        None
    };

    if budget.require_proof_admitted && admitted_candidate.is_none() && unadmitted_fallback.is_some()
    {
        return Err(prop_err(
            E_UCM_PARETO_UNADMITTED,
            format!(
                "frontier for spec `{}` on ISA `{canonical_isa}` contains only \
                 StructuralUnadmitted candidates meeting budgets, and proof admission was required",
                spec_id.to_hex()
            ),
        ));
    }

    Ok(ParetoResolutionReport {
        matched_spec_id: spec_id,
        canonical_isa: canonical_isa.to_string(),
        frontier_size,
        candidates_checked: frontier_size,
        proof_admitted_in_frontier,
        structural_unadmitted_in_frontier,
        admitted_candidate,
        unadmitted_fallback,
        execution_admitted: false,
    })
}

// ---------------------------------------------------------------------------
// Semantic Equivalence Edge Registration (`register_ucm_equiv_edge`)
// ---------------------------------------------------------------------------

/// Register an equivalence edge `(lhs_digest == rhs_digest)` in `merkle_world`'s
/// `equiv_edges_root` HAMT after verifying `lhs_digest != rhs_digest` and confirming `proof_blob`
/// exists and is digest-verified in CAS.
///
/// Honest boundary: verifies CAS existence and BLAKE3 digest of `proof_blob` only (NOT a Lean
/// kernel proof replay); propagation treats registered edges as unverified advisories and never
/// preserves stale concrete `.npkg` v3 blobs.
pub fn register_ucm_equiv_edge<S: SlotStoragePort>(
    storage: &mut S,
    equiv_edges_root: Option<&Blake3Hex32>,
    lhs_digest: &Blake3Hex32,
    rhs_digest: &Blake3Hex32,
    proof_blob: &Blake3Hex32,
    dep_cut_mask: u64,
) -> Result<EquivEdgeReceipt, StoreError> {
    if lhs_digest == rhs_digest {
        return Err(prop_err(
            E_UCM_EQUIV_INVALID,
            "cannot register self-equivalence edge (lhs_digest == rhs_digest)",
        ));
    }
    verify_equiv_edge_proof_in_storage(storage, proof_blob)?;
    record_equiv_edge(
        storage,
        equiv_edges_root,
        lhs_digest,
        rhs_digest,
        proof_blob,
        dep_cut_mask,
    )
}
