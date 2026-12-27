//! Verus-verified Pure `#![no_std]` Zero-Dependency Option B Consumer Statement
//! Binding, Linked-Companion Refusal, Transitive DAG Closure Acyclicity,
//! Permitted-Axiom Subset (`⊆ [propext, Classical.choice, Quot.sound]`), and
//! Pinned Prelude Digest Verification Core (`noble-pcc-elf-core`).
//!
//! Single-source design verified by Verus (`--no-cheating`) and compiled by
//! `rustc` with ZERO external dependencies, ZERO `std`, ZERO `alloc`,
//! ZERO `unsafe`, ZERO `#[allow(...)]`, ZERO proof bypasses, and ZERO `..`
//! struct wildcards.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::blake3_core::{blake3_digest_eq, Blake3CoreHasher};

/// Domain separation string for Option B pinned base declaration structural digests.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BASE_DECL_DIGEST_DOMAIN: &'static str = "noble-pcc-optb-base-decl/v1";

/// Exact UTF-8 bytes of [`OPTB_BASE_DECL_DIGEST_DOMAIN`] (`27` bytes).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_BASE_DECL_DIGEST_DOMAIN_BYTES: [u8; 27] = [
    110u8, 111u8, 98u8, 108u8, 101u8, 45u8, 112u8, 99u8, 99u8, 45u8, 111u8, 112u8, 116u8, 98u8,
    45u8, 98u8, 97u8, 115u8, 101u8, 45u8, 100u8, 101u8, 99u8, 108u8, 47u8, 118u8, 49u8,
];

/// Exact number of permitted Lean 4.35 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_PERMITTED_AXIOM_COUNT: usize = 3;

/// Maximum recursive traversal depth for Option B DAG declaration closure checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const OPTB_MAX_DAG_DECL_DEPTH: usize = 2048;

/// Closed DFS node visitation color for transitive DAG closure checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptBDagVisitState {
    Unvisited,
    Visiting,
    Done,
}

/// Closed DFS transition decision for a node visit step.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptBDagVisitAction {
    EnterAndRecurse,
    UseMemoized,
}

/// Closed enum of the exact 3 permitted Lean 4.35 kernel axioms.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CorePermittedAxiom {
    Propext,
    ClassicalChoice,
    QuotSound,
}

/// Closed enum specifying how a consumer-owned Option B theorem binds `StoreWorldProg`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreProgBindingMode {
    DirectExactDef,
    CompanionProgEq,
}

/// Closed enum of Option B theorem shapes (`RegAllocLinked` is quarantined fail-closed).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreOptionBTheoremShape {
    StoreWorldLinked,
    RegAllocLinked,
}

/// Closed taxonomy of the 7 non-dischargeable residual TCB assumptions (bitmask-backed).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoreResidualAssumption {
    PhysicalCpuSilicon,
    MicroarchitecturalSideChannels,
    HostLinuxKernelAndSandbox,
    PinnedExternalVerifierBinaries,
    HostWasmJitOutsideLeanTcb,
    FpgaPlaceRouteBitstreamTooling,
    PvhLoaderAndMmuHardware,
}

/// Narrow closed error enum for all Option B statement-binding, DAG-closure,
/// permitted-axiom, and pinned-prelude checks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptBStmtCoreError {
    InvalidIdentifier,
    LinkedCompanionForbidden,
    LinkedContractMismatch,
    LinkedCalleeSubstitution,
    LinkedStackBudgetExceeded,
    RegAllocLinkedQuarantined,
    MissingArtifactByteDef,
    ForbiddenAxiom,
    MissingAxiomPin,
    MissingRequiredBaseDecl,
    PinnedDigestMismatch,
    UnpinnedProtectedNamespaceDecl,
    DagEdgeSliceMismatch,
    DagRankBufTooShort,
    DagNodeOutOfBounds,
    DagCycleDetected,
    DagDepthExceeded,
    AxiomSliceMismatch,
    ResidualAssumptionsEmpty,
    ResidualAssumptionUnknown,
}

/// Complete POD input describing consumer-owned Option B statement binding invariants.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreStatementBindingInput {
    pub theorem_name_nonempty: bool,
    pub artifact_def_name_nonempty: bool,
    pub prog_def_name_nonempty: bool,
    pub entry_pre_def_name_nonempty: bool,
    pub nonvacuous_theorem_name_nonempty: bool,
    pub prog_binding_mode: CoreProgBindingMode,
    pub companion_theorem_name_nonempty: bool,
    pub is_linked: bool,
    pub caller_def_name_nonempty: bool,
    pub caller_equals_artifact_def: bool,
    pub direct_callees_empty: bool,
    pub caller_ssa_matches: bool,
    pub linked_image_matches: bool,
    pub caller_code_matches_artifact: bool,
    pub composed_stack_bytes: u64,
    pub max_stack_bytes: u64,
    pub has_behavioral_spec: bool,
}

/// Verified statement-binding decision returned by [`validate_consumer_statement_binding`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreStatementBindingVerdict {
    pub requires_caller_def: bool,
    pub is_spec_verified: bool,
    pub uses_companion_prog_eq: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_PROPEXT_BYTES: [u8; 7] = [112u8, 114u8, 111u8, 112u8, 101u8, 120u8, 116u8];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_CLASSICAL_CHOICE_BYTES: [u8; 16] = [
    67u8, 108u8, 97u8, 115u8, 115u8, 105u8, 99u8, 97u8, 108u8, 46u8, 99u8, 104u8, 111u8, 105u8,
    99u8, 101u8,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const AXIOM_QUOT_SOUND_BYTES: [u8; 10] = [
    81u8, 117u8, 111u8, 116u8, 46u8, 115u8, 111u8, 117u8, 110u8, 100u8,
];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESID_CPU_BYTES: [u8; 20] = [
    112u8, 104u8, 121u8, 115u8, 105u8, 99u8, 97u8, 108u8, 95u8, 99u8, 112u8, 117u8, 95u8, 115u8,
    105u8, 108u8, 105u8, 99u8, 111u8, 110u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESID_SIDE_BYTES: [u8; 32] = [
    109u8, 105u8, 99u8, 114u8, 111u8, 97u8, 114u8, 99u8, 104u8, 105u8, 116u8, 101u8, 99u8, 116u8,
    117u8, 114u8, 97u8, 108u8, 95u8, 115u8, 105u8, 100u8, 101u8, 95u8, 99u8, 104u8, 97u8, 110u8,
    110u8, 101u8, 108u8, 115u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESID_HOST_BYTES: [u8; 29] = [
    104u8, 111u8, 115u8, 116u8, 95u8, 108u8, 105u8, 110u8, 117u8, 120u8, 95u8, 107u8, 101u8,
    114u8, 110u8, 101u8, 108u8, 95u8, 97u8, 110u8, 100u8, 95u8, 115u8, 97u8, 110u8, 100u8, 98u8,
    111u8, 120u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESID_VERIFIER_BYTES: [u8; 33] = [
    112u8, 105u8, 110u8, 110u8, 101u8, 100u8, 95u8, 101u8, 120u8, 116u8, 101u8, 114u8, 110u8,
    97u8, 108u8, 95u8, 118u8, 101u8, 114u8, 105u8, 102u8, 105u8, 101u8, 114u8, 95u8, 98u8, 105u8,
    110u8, 97u8, 114u8, 105u8, 101u8, 115u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESID_WASM_BYTES: [u8; 30] = [
    104u8, 111u8, 115u8, 116u8, 95u8, 119u8, 97u8, 115u8, 109u8, 95u8, 106u8, 105u8, 116u8, 95u8,
    111u8, 117u8, 116u8, 115u8, 105u8, 100u8, 101u8, 95u8, 108u8, 101u8, 97u8, 110u8, 95u8, 116u8,
    99u8, 98u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESID_FPGA_BYTES: [u8; 34] = [
    102u8, 112u8, 103u8, 97u8, 95u8, 112u8, 108u8, 97u8, 99u8, 101u8, 95u8, 114u8, 111u8, 117u8,
    116u8, 101u8, 95u8, 98u8, 105u8, 116u8, 115u8, 116u8, 114u8, 101u8, 97u8, 109u8, 95u8, 116u8,
    111u8, 111u8, 108u8, 105u8, 110u8, 103u8,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RESID_PVH_BYTES: [u8; 27] = [
    112u8, 118u8, 104u8, 95u8, 108u8, 111u8, 97u8, 100u8, 101u8, 114u8, 95u8, 97u8, 110u8, 100u8,
    95u8, 109u8, 109u8, 117u8, 95u8, 104u8, 97u8, 114u8, 100u8, 119u8, 97u8, 114u8, 101u8,
];

#[cfg(verus_keep_ghost)]
verus! {

/// Exact byte-sequence equality specification.
pub open spec fn spec_bytes_eq(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]
}

/// Pure specification of the exact 3 permitted Lean 4.35 kernel axioms.
pub open spec fn spec_classify_permitted_axiom(name: Seq<u8>) -> Option<CorePermittedAxiom> {
    if spec_bytes_eq(name, AXIOM_PROPEXT_BYTES@) {
        Some(CorePermittedAxiom::Propext)
    } else if spec_bytes_eq(name, AXIOM_CLASSICAL_CHOICE_BYTES@) {
        Some(CorePermittedAxiom::ClassicalChoice)
    } else if spec_bytes_eq(name, AXIOM_QUOT_SOUND_BYTES@) {
        Some(CorePermittedAxiom::QuotSound)
    } else {
        None
    }
}

/// True iff `name` is in the permitted axiom subset `{propext, Classical.choice, Quot.sound}`.
pub open spec fn spec_is_permitted_axiom(name: Seq<u8>) -> bool {
    spec_classify_permitted_axiom(name).is_some()
}

/// Pure specification of consumer statement binding admissibility.
pub open spec fn spec_consumer_statement_binding_valid(inp: CoreStatementBindingInput) -> bool {
    let base_ids_ok = inp.theorem_name_nonempty
        && inp.artifact_def_name_nonempty
        && inp.prog_def_name_nonempty
        && inp.entry_pre_def_name_nonempty
        && inp.nonvacuous_theorem_name_nonempty;
    let prog_mode_ok = match inp.prog_binding_mode {
        CoreProgBindingMode::DirectExactDef => true,
        CoreProgBindingMode::CompanionProgEq => {
            !inp.is_linked && inp.companion_theorem_name_nonempty
        },
    };
    let linked_ok = if inp.is_linked {
        inp.caller_def_name_nonempty
            && inp.caller_ssa_matches
            && inp.linked_image_matches
            && inp.composed_stack_bytes <= inp.max_stack_bytes
            && (!inp.caller_equals_artifact_def
                || (inp.direct_callees_empty && inp.caller_code_matches_artifact))
    } else {
        true
    };
    base_ids_ok && prog_mode_ok && linked_ok
}

/// Pure specification of a valid strict topological rank witness over a directed graph.
pub open spec fn spec_optb_topological_rank_valid(
    num_nodes: int,
    edge_from: Seq<usize>,
    edge_to: Seq<usize>,
    ranks: Seq<usize>,
) -> bool {
    edge_from.len() == edge_to.len()
        && ranks.len() >= num_nodes
        && (forall|k: int|
            #![trigger edge_from[k]]
            0 <= k < edge_from.len() ==> {
                let u = edge_from[k] as int;
                let v = edge_to[k] as int;
                0 <= u < num_nodes && 0 <= v < num_nodes && (ranks[u] as int) < (ranks[v] as int)
            })
}

/// Pure specification of a non-empty directed path in `(edge_from, edge_to)`.
pub open spec fn spec_optb_directed_path(
    path: Seq<int>,
    edge_from: Seq<usize>,
    edge_to: Seq<usize>,
) -> bool {
    path.len() >= 2
        && (forall|i: int|
            #![trigger path[i]]
            0 <= i < path.len() - 1 ==> exists|e: int|
                #![trigger edge_from[e]]
                0 <= e < edge_from.len()
                    && (edge_from[e] as int) == path[i]
                    && (edge_to[e] as int) == path[i + 1])
}

/// Proof lemma: any strict topological rank witness guarantees strict rank growth along
/// every directed path, ruling out all directed cycles (including self-loops).
pub proof fn lemma_optb_topological_rank_implies_no_directed_cycle(
    num_nodes: int,
    edge_from: Seq<usize>,
    edge_to: Seq<usize>,
    ranks: Seq<usize>,
    path: Seq<int>,
)
    requires
        spec_optb_topological_rank_valid(num_nodes, edge_from, edge_to, ranks),
        spec_optb_directed_path(path, edge_from, edge_to),
    ensures
        (ranks[path[0]] as int) < (ranks[path[path.len() - 1]] as int),
        path[0] != path[path.len() - 1],
    decreases path.len(),
{
    let n = path.len();
    let e_last = choose|e: int|
        #![trigger edge_from[e]]
        0 <= e < edge_from.len()
            && (edge_from[e] as int) == path[n - 2]
            && (edge_to[e] as int) == path[n - 1];
    assert((ranks[path[n - 2]] as int) < (ranks[path[n - 1]] as int));
    if n > 2 {
        let prefix = path.subrange(0, n - 1);
        assert forall|i: int| #![trigger prefix[i]] 0 <= i < prefix.len() - 1 implies exists|e: int|
            #![trigger edge_from[e]]
            0 <= e < edge_from.len()
                && (edge_from[e] as int) == prefix[i]
                && (edge_to[e] as int) == prefix[i + 1] by {
            assert(prefix[i] == path[i]);
            assert(prefix[i + 1] == path[i + 1]);
            let e = choose|e: int|
                #![trigger edge_from[e]]
                0 <= e < edge_from.len()
                    && (edge_from[e] as int) == path[i]
                    && (edge_to[e] as int) == path[i + 1];
            assert(0 <= e < edge_from.len()
                && (edge_from[e] as int) == prefix[i]
                && (edge_to[e] as int) == prefix[i + 1]);
        };
        lemma_optb_topological_rank_implies_no_directed_cycle(
            num_nodes,
            edge_from,
            edge_to,
            ranks,
            prefix,
        );
        assert(prefix[0] == path[0]);
        assert(prefix[prefix.len() - 1] == path[n - 2]);
    }
}

/// Pure specification of a single permitted-axiom + pin-match entry.
pub open spec fn spec_axiom_entry_ok(perm: Seq<bool>, pin_ok: Seq<bool>, k: int) -> bool {
    perm[k] && pin_ok[k]
}

/// Pure specification of closed 7-variant residual assumption recognition.
pub open spec fn spec_parse_residual_assumption(raw: Seq<u8>) -> Option<CoreResidualAssumption> {
    if spec_bytes_eq(raw, RESID_CPU_BYTES@) {
        Some(CoreResidualAssumption::PhysicalCpuSilicon)
    } else if spec_bytes_eq(raw, RESID_SIDE_BYTES@) {
        Some(CoreResidualAssumption::MicroarchitecturalSideChannels)
    } else if spec_bytes_eq(raw, RESID_HOST_BYTES@) {
        Some(CoreResidualAssumption::HostLinuxKernelAndSandbox)
    } else if spec_bytes_eq(raw, RESID_VERIFIER_BYTES@) {
        Some(CoreResidualAssumption::PinnedExternalVerifierBinaries)
    } else if spec_bytes_eq(raw, RESID_WASM_BYTES@) {
        Some(CoreResidualAssumption::HostWasmJitOutsideLeanTcb)
    } else if spec_bytes_eq(raw, RESID_FPGA_BYTES@) {
        Some(CoreResidualAssumption::FpgaPlaceRouteBitstreamTooling)
    } else if spec_bytes_eq(raw, RESID_PVH_BYTES@) {
        Some(CoreResidualAssumption::PvhLoaderAndMmuHardware)
    } else {
        None
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> spec_bytes_eq(a@, b@),
))]
fn slices_equal(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len(),
            b@.len() == n,
            0 <= i <= n,
            forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Verus-verified consumer-owned Option B statement binding validator.
///
/// Proves:
/// - `input.is_linked && input.prog_binding_mode == CompanionProgEq` is ALWAYS refused
///   with [`OptBStmtCoreError::LinkedCompanionForbidden`].
/// - Empty required identifiers, mismatched linked SSA/image digests, stack-budget
///   exceedances, and aliased `caller_def_name == artifact_def_name` with callees or
///   differing bytes fail closed.
/// - `Ok(verdict)` holds iff [`spec_consumer_statement_binding_valid`] holds.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_consumer_statement_binding_valid(*input),
        (input.is_linked && input.prog_binding_mode == CoreProgBindingMode::CompanionProgEq)
            ==> !res.is_ok(),
        match res {
            Ok(v) => v.is_spec_verified == input.has_behavioral_spec
                && v.requires_caller_def == (input.is_linked && !input.caller_equals_artifact_def)
                && v.uses_companion_prog_eq
                    == (input.prog_binding_mode == CoreProgBindingMode::CompanionProgEq),
            Err(_) => !spec_consumer_statement_binding_valid(*input),
        },
))]
pub fn validate_consumer_statement_binding(
    input: &CoreStatementBindingInput,
) -> Result<CoreStatementBindingVerdict, OptBStmtCoreError> {
    if !input.theorem_name_nonempty
        || !input.artifact_def_name_nonempty
        || !input.prog_def_name_nonempty
        || !input.entry_pre_def_name_nonempty
        || !input.nonvacuous_theorem_name_nonempty
    {
        return Err(OptBStmtCoreError::InvalidIdentifier);
    }

    let uses_companion_prog_eq = match input.prog_binding_mode {
        CoreProgBindingMode::DirectExactDef => false,
        CoreProgBindingMode::CompanionProgEq => {
            if input.is_linked {
                return Err(OptBStmtCoreError::LinkedCompanionForbidden);
            }
            if !input.companion_theorem_name_nonempty {
                return Err(OptBStmtCoreError::InvalidIdentifier);
            }
            true
        }
    };

    let requires_caller_def = if input.is_linked {
        if !input.caller_def_name_nonempty {
            return Err(OptBStmtCoreError::InvalidIdentifier);
        }
        if !input.caller_ssa_matches {
            return Err(OptBStmtCoreError::LinkedContractMismatch);
        }
        if !input.linked_image_matches {
            return Err(OptBStmtCoreError::LinkedCalleeSubstitution);
        }
        if input.composed_stack_bytes > input.max_stack_bytes {
            return Err(OptBStmtCoreError::LinkedStackBudgetExceeded);
        }
        if input.caller_equals_artifact_def {
            if !input.direct_callees_empty || !input.caller_code_matches_artifact {
                return Err(OptBStmtCoreError::InvalidIdentifier);
            }
            false
        } else {
            true
        }
    } else {
        false
    };

    Ok(CoreStatementBindingVerdict {
        requires_caller_def,
        is_spec_verified: input.has_behavioral_spec,
        uses_companion_prog_eq,
    })
}

/// Verus-verified Option B theorem shape admission guard (`RegAllocLinked` quarantined).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (shape == CoreOptionBTheoremShape::StoreWorldLinked),
        (shape == CoreOptionBTheoremShape::RegAllocLinked)
            ==> res == Err(OptBStmtCoreError::RegAllocLinkedQuarantined),
))]
pub const fn validate_option_b_theorem_shape(
    shape: CoreOptionBTheoremShape,
) -> Result<(), OptBStmtCoreError> {
    match shape {
        CoreOptionBTheoremShape::StoreWorldLinked => Ok(()),
        CoreOptionBTheoremShape::RegAllocLinked => Err(OptBStmtCoreError::RegAllocLinkedQuarantined),
    }
}

/// Verus-verified guard requiring at least one `ByteListMatchingBlake3` expected def
/// matching `artifact_blake3`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> has_matching_artifact_def,
))]
pub const fn validate_artifact_byte_binding(
    has_matching_artifact_def: bool,
) -> Result<(), OptBStmtCoreError> {
    if has_matching_artifact_def {
        Ok(())
    } else {
        Err(OptBStmtCoreError::MissingArtifactByteDef)
    }
}

/// Verus-verified classifier for the exact 3 permitted Lean 4.35 kernel axioms:
/// `{"propext", "Classical.choice", "Quot.sound"}`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_classify_permitted_axiom(name@),
        res.is_some() <==> spec_is_permitted_axiom(name@),
))]
#[must_use]
pub fn classify_permitted_axiom(name: &[u8]) -> Option<CorePermittedAxiom> {
    if slices_equal(name, &AXIOM_PROPEXT_BYTES) {
        Some(CorePermittedAxiom::Propext)
    } else if slices_equal(name, &AXIOM_CLASSICAL_CHOICE_BYTES) {
        Some(CorePermittedAxiom::ClassicalChoice)
    } else if slices_equal(name, &AXIOM_QUOT_SOUND_BYTES) {
        Some(CorePermittedAxiom::QuotSound)
    } else {
        None
    }
}

/// Verus-verified permitted-axiom + compiled-in Merkle pin validator.
///
/// Proves that `Ok(ax)` is returned iff `name` is one of the 3 permitted axioms,
/// a compiled-in pin is present, AND `actual_digest` matches `expected_digest` byte-for-byte.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (spec_is_permitted_axiom(name@)
            && has_compiled_pin
            && crate::blake3_core::spec_digest_eq(actual_digest@, expected_digest@)),
        !spec_is_permitted_axiom(name@) ==> res == Err(OptBStmtCoreError::ForbiddenAxiom),
))]
pub fn validate_permitted_axiom_and_pin(
    name: &[u8],
    has_compiled_pin: bool,
    actual_digest: &[u8; 32],
    expected_digest: &[u8; 32],
) -> Result<CorePermittedAxiom, OptBStmtCoreError> {
    let ax = match classify_permitted_axiom(name) {
        Some(a) => a,
        None => return Err(OptBStmtCoreError::ForbiddenAxiom),
    };
    if !has_compiled_pin {
        return Err(OptBStmtCoreError::MissingAxiomPin);
    }
    if !blake3_digest_eq(actual_digest, expected_digest) {
        return Err(OptBStmtCoreError::PinnedDigestMismatch);
    }
    Ok(ax)
}

/// Verus-verified batch permitted-axiom subset check over parallel slices of
/// `(is_permitted_name, pin_matched)` flags for every axiom declared in an export DAG.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (
            axiom_is_permitted@.len() == axiom_pin_matched@.len()
                && (forall|k: int|
                    0 <= k < axiom_is_permitted@.len() ==>
                        #[trigger] spec_axiom_entry_ok(axiom_is_permitted@, axiom_pin_matched@, k))
        ),
        match res {
            Ok(count) => count == axiom_is_permitted@.len(),
            Err(_) => true,
        },
))]
pub fn validate_dag_axiom_subset(
    axiom_is_permitted: &[bool],
    axiom_pin_matched: &[bool],
) -> Result<usize, OptBStmtCoreError> {
    let n = axiom_is_permitted.len();
    if axiom_pin_matched.len() != n {
        return Err(OptBStmtCoreError::AxiomSliceMismatch);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == axiom_is_permitted@.len(),
            axiom_pin_matched@.len() == n,
            0 <= i <= n,
            forall|k: int|
                0 <= k < i ==>
                    #[trigger] spec_axiom_entry_ok(axiom_is_permitted@, axiom_pin_matched@, k),
        decreases n - i,
    ))]
    while i < n {
        let perm = axiom_is_permitted[i];
        let matched = axiom_pin_matched[i];
        if !perm {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!spec_axiom_entry_ok(axiom_is_permitted@, axiom_pin_matched@, i as int));
            }
            return Err(OptBStmtCoreError::ForbiddenAxiom);
        }
        if !matched {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!spec_axiom_entry_ok(axiom_is_permitted@, axiom_pin_matched@, i as int));
            }
            return Err(OptBStmtCoreError::PinnedDigestMismatch);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(spec_axiom_entry_ok(axiom_is_permitted@, axiom_pin_matched@, i as int));
        }
        i = i + 1;
    }
    Ok(n)
}

/// Verus-verified pinned prelude / base declaration digest check.
///
/// Proves:
/// - Missing required declarations fail closed with [`OptBStmtCoreError::MissingRequiredBaseDecl`].
/// - Missing optional (`!required`) declarations return `Ok(false)`.
/// - Present declarations return `Ok(true)` iff `actual_digest@ == expected_digest@`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (!present_in_dag && required) ==> res == Err(OptBStmtCoreError::MissingRequiredBaseDecl),
        (!present_in_dag && !required) ==> res == Ok(false),
        (present_in_dag && crate::blake3_core::spec_digest_eq(actual_digest@, expected_digest@))
            ==> res == Ok(true),
        (present_in_dag && !crate::blake3_core::spec_digest_eq(actual_digest@, expected_digest@))
            ==> res == Err(OptBStmtCoreError::PinnedDigestMismatch),
))]
pub fn validate_pinned_base_decl_digest(
    required: bool,
    present_in_dag: bool,
    actual_digest: &[u8; 32],
    expected_digest: &[u8; 32],
) -> Result<bool, OptBStmtCoreError> {
    if !present_in_dag {
        if required {
            return Err(OptBStmtCoreError::MissingRequiredBaseDecl);
        }
        return Ok(false);
    }
    if !blake3_digest_eq(actual_digest, expected_digest) {
        return Err(OptBStmtCoreError::PinnedDigestMismatch);
    }
    Ok(true)
}

/// Verus-verified protected base namespace admission guard.
///
/// Any declaration inside a protected namespace prefix MUST be reachable from the
/// pinned base closure (`is_authorized_base == true`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (!in_protected_namespace || is_authorized_base),
        (in_protected_namespace && !is_authorized_base)
            ==> res == Err(OptBStmtCoreError::UnpinnedProtectedNamespaceDecl),
))]
pub const fn validate_protected_namespace_membership(
    in_protected_namespace: bool,
    is_authorized_base: bool,
) -> Result<(), OptBStmtCoreError> {
    if in_protected_namespace && !is_authorized_base {
        Err(OptBStmtCoreError::UnpinnedProtectedNamespaceDecl)
    } else {
        Ok(())
    }
}

/// Verus-verified domain-framed BLAKE3-256 digest for a pinned Option B base
/// declaration header under [`OPTB_BASE_DECL_DIGEST_DOMAIN`]:
/// `BLAKE3(OPTB_BASE_DECL_DIGEST_DOMAIN || 0x00 || kind || 0x00 || name || 0x00 || body_digest)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[must_use]
pub fn compute_optb_base_decl_frame_digest(
    kind_bytes: &[u8],
    name_bytes: &[u8],
    body_digest: &[u8; 32],
) -> [u8; 32] {
    let mut h = Blake3CoreHasher::new();
    h.update(&OPTB_BASE_DECL_DIGEST_DOMAIN_BYTES);
    h.update_byte(0u8);
    h.update(kind_bytes);
    h.update_byte(0u8);
    h.update(name_bytes);
    h.update_byte(0u8);
    h.update(body_digest);
    h.finalize()
}

/// Verus-verified verifier checking a pinned base declaration frame digest against an
/// expected 32-byte digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_optb_base_decl_frame_digest(
    kind_bytes: &[u8],
    name_bytes: &[u8],
    body_digest: &[u8; 32],
    expected_digest: &[u8; 32],
) -> Result<(), OptBStmtCoreError> {
    let actual = compute_optb_base_decl_frame_digest(kind_bytes, name_bytes, body_digest);
    if blake3_digest_eq(&actual, expected_digest) {
        Ok(())
    } else {
        Err(OptBStmtCoreError::PinnedDigestMismatch)
    }
}

/// Verus-verified DFS visit-state & depth guard for transitive DAG traversal.
///
/// Proves:
/// - `depth >= max_depth` fails closed with [`OptBStmtCoreError::DagDepthExceeded`].
/// - `Visiting` (back-edge onto active DFS stack) fails closed with [`OptBStmtCoreError::DagCycleDetected`].
/// - `Done` returns `Ok(OptBDagVisitAction::UseMemoized)`.
/// - `Unvisited` with `depth < max_depth` returns `Ok(OptBDagVisitAction::EnterAndRecurse)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (depth >= max_depth) ==> res == Err(OptBStmtCoreError::DagDepthExceeded),
        (depth < max_depth && state == OptBDagVisitState::Visiting)
            ==> res == Err(OptBStmtCoreError::DagCycleDetected),
        (depth < max_depth && state == OptBDagVisitState::Done)
            ==> res == Ok(OptBDagVisitAction::UseMemoized),
        (depth < max_depth && state == OptBDagVisitState::Unvisited)
            ==> res == Ok(OptBDagVisitAction::EnterAndRecurse),
))]
pub const fn check_optb_dag_visit_step(
    state: OptBDagVisitState,
    depth: usize,
    max_depth: usize,
) -> Result<OptBDagVisitAction, OptBStmtCoreError> {
    if depth >= max_depth {
        return Err(OptBStmtCoreError::DagDepthExceeded);
    }
    match state {
        OptBDagVisitState::Visiting => Err(OptBStmtCoreError::DagCycleDetected),
        OptBDagVisitState::Done => Ok(OptBDagVisitAction::UseMemoized),
        OptBDagVisitState::Unvisited => Ok(OptBDagVisitAction::EnterAndRecurse),
    }
}

/// Verus-verified transitive DAG closure acyclicity validator.
///
/// Computes a bounded longest-path topological rank assignment into `rank_buf[0..num_nodes]`
/// and checks `rank_buf[u] < rank_buf[v]` for every edge `(u -> v)`. By
/// [`lemma_optb_topological_rank_implies_no_directed_cycle`], returning `Ok(())` proves that
/// NO directed cycle of any length (including self-loops) exists in the DAG closure.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(rank_buf)@.len() == old(rank_buf)@.len(),
        res.is_ok() ==> spec_optb_topological_rank_valid(
            num_nodes as int,
            edge_from@,
            edge_to@,
            final(rank_buf)@,
        ),
))]
pub fn validate_optb_dag_acyclic(
    num_nodes: usize,
    edge_from: &[usize],
    edge_to: &[usize],
    rank_buf: &mut [usize],
) -> Result<(), OptBStmtCoreError> {
    let m = edge_from.len();
    if edge_to.len() != m {
        return Err(OptBStmtCoreError::DagEdgeSliceMismatch);
    }
    if rank_buf.len() < num_nodes {
        return Err(OptBStmtCoreError::DagRankBufTooShort);
    }

    let mut e_chk: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= e_chk <= m,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < e_chk ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
        decreases m - e_chk,
    ))]
    while e_chk < m {
        if edge_from[e_chk] >= num_nodes || edge_to[e_chk] >= num_nodes {
            return Err(OptBStmtCoreError::DagNodeOutOfBounds);
        }
        e_chk = e_chk + 1;
    }

    let mut z: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= z <= num_nodes,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < m ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
        decreases num_nodes - z,
    ))]
    while z < num_nodes {
        rank_buf[z] = 0usize;
        z = z + 1;
    }

    let mut round: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= round <= num_nodes,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < m ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
        decreases num_nodes - round,
    ))]
    while round < num_nodes {
        let mut changed = false;
        let mut e: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                m == edge_from@.len(),
                edge_to@.len() == m,
                rank_buf@.len() == old(rank_buf)@.len(),
                rank_buf@.len() >= num_nodes,
                0 <= round < num_nodes,
                0 <= e <= m,
                forall|k: int| #![trigger edge_from@[k]]
                    0 <= k < m ==>
                        (edge_from@[k] as int) < (num_nodes as int)
                        && (edge_to@[k] as int) < (num_nodes as int),
            decreases m - e,
        ))]
        while e < m {
            let u = edge_from[e];
            let v = edge_to[e];
            if u == v {
                return Err(OptBStmtCoreError::DagCycleDetected);
            }
            let ru = rank_buf[u];
            if ru >= num_nodes {
                return Err(OptBStmtCoreError::DagCycleDetected);
            }
            let cand = ru + 1usize;
            if rank_buf[v] < cand {
                rank_buf[v] = cand;
                changed = true;
            }
            e = e + 1;
        }
        if !changed {
            break;
        }
        round = round + 1;
    }

    let mut v_idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == edge_from@.len(),
            edge_to@.len() == m,
            rank_buf@.len() == old(rank_buf)@.len(),
            rank_buf@.len() >= num_nodes,
            0 <= v_idx <= m,
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < m ==>
                    (edge_from@[k] as int) < (num_nodes as int)
                    && (edge_to@[k] as int) < (num_nodes as int),
            forall|k: int| #![trigger edge_from@[k]]
                0 <= k < v_idx ==>
                    (rank_buf@[edge_from@[k] as int] as int)
                        < (rank_buf@[edge_to@[k] as int] as int),
        decreases m - v_idx,
    ))]
    while v_idx < m {
        let u = edge_from[v_idx];
        let v = edge_to[v_idx];
        if rank_buf[u] >= rank_buf[v] {
            return Err(OptBStmtCoreError::DagCycleDetected);
        }
        v_idx = v_idx + 1;
    }

    Ok(())
}

/// Verus-verified parser for the closed 7-variant [`CoreResidualAssumption`] taxonomy.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_parse_residual_assumption(raw@),
))]
#[must_use]
pub fn parse_core_residual_assumption(raw: &[u8]) -> Option<CoreResidualAssumption> {
    if slices_equal(raw, &RESID_CPU_BYTES) {
        Some(CoreResidualAssumption::PhysicalCpuSilicon)
    } else if slices_equal(raw, &RESID_SIDE_BYTES) {
        Some(CoreResidualAssumption::MicroarchitecturalSideChannels)
    } else if slices_equal(raw, &RESID_HOST_BYTES) {
        Some(CoreResidualAssumption::HostLinuxKernelAndSandbox)
    } else if slices_equal(raw, &RESID_VERIFIER_BYTES) {
        Some(CoreResidualAssumption::PinnedExternalVerifierBinaries)
    } else if slices_equal(raw, &RESID_WASM_BYTES) {
        Some(CoreResidualAssumption::HostWasmJitOutsideLeanTcb)
    } else if slices_equal(raw, &RESID_FPGA_BYTES) {
        Some(CoreResidualAssumption::FpgaPlaceRouteBitstreamTooling)
    } else if slices_equal(raw, &RESID_PVH_BYTES) {
        Some(CoreResidualAssumption::PvhLoaderAndMmuHardware)
    } else {
        None
    }
}

/// Bitmask bit for a [`CoreResidualAssumption`] (`0x01` .. `0x40`, strictly `< 0x80`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res != 0u8,
        res <= 0x40u8,
))]
#[must_use]
pub const fn core_residual_assumption_bit(a: CoreResidualAssumption) -> u8 {
    match a {
        CoreResidualAssumption::PhysicalCpuSilicon => 0x01u8,
        CoreResidualAssumption::MicroarchitecturalSideChannels => 0x02u8,
        CoreResidualAssumption::HostLinuxKernelAndSandbox => 0x04u8,
        CoreResidualAssumption::PinnedExternalVerifierBinaries => 0x08u8,
        CoreResidualAssumption::HostWasmJitOutsideLeanTcb => 0x10u8,
        CoreResidualAssumption::FpgaPlaceRouteBitstreamTooling => 0x20u8,
        CoreResidualAssumption::PvhLoaderAndMmuHardware => 0x40u8,
    }
}

/// Verus-verified non-empty closed residual-assumption bitmask validator.
///
/// Proves that `Ok(mask)` holds iff `mask != 0` and no unknown upper bit (`bit 7`) is set.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> (mask != 0u8 && (mask & 0x80u8) == 0u8),
        (mask == 0u8) ==> res == Err(OptBStmtCoreError::ResidualAssumptionsEmpty),
        (mask != 0u8 && (mask & 0x80u8) != 0u8)
            ==> res == Err(OptBStmtCoreError::ResidualAssumptionUnknown),
))]
pub const fn validate_residual_assumption_mask(mask: u8) -> Result<u8, OptBStmtCoreError> {
    if mask == 0u8 {
        Err(OptBStmtCoreError::ResidualAssumptionsEmpty)
    } else if (mask & 0x80u8) != 0u8 {
        Err(OptBStmtCoreError::ResidualAssumptionUnknown)
    } else {
        Ok(mask)
    }
}
