#![forbid(unsafe_code)]
//! HoTT Idea #2: Proof-Relevant `OptPath` Groupoid vs. Mere-Proposition Spec Receipts.
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - Lives strictly inside untrusted `noble-lower` (`#![forbid(unsafe_code)]`,
//!   ZERO `#[allow(...)]`, ZERO `..` wildcards in digest/validation/composition functions,
//!   ZERO `Deserialize` on proof/path/witness/verdict/receipt types, ZERO `.unwrap()`/`.expect()`).
//! - Distinguishes **proof-relevant 1-cell optimization trajectories** (`OptPath`,
//!   identified by `canonical_path_blake3()`) from **2-cell homotopy classes**
//!   (`homotopy_class_key_blake3()`, depending ONLY on `(spec_id, src_node, dst_sem_class)`)
//!   and **mere-proposition truncated spec receipts** (`SpecRefinementPropReceipt`,
//!   obtained via [`OptPath::collapse_to_spec_receipt`]).
//! - [`VerifiedOptEdge`] has a private constructor and can ONLY be minted from live
//!   self-hosted `tv_*.nssa` verdicts ([`SelfTvPassVerdict`], [`SelfTvBundleVerdict`])
//!   or bijectivity-verified representation equivalences ([`RepEquivWitness`]).
//! - [`HomotopyPathArchive`] ingests parallel optimization trajectories (e.g.,
//!   `canonical → regalloc → peephole` vs. `canonical → superopt` vs.
//!   `canonical → rep_transport → regalloc`), groups & deduplicates homotopic paths,
//!   selects the strictly Pareto-best [`ParetoWinner`], and emits an honest
//!   [`OptPathGroupoidReceipt`] (`schema: "noble.opt-path-groupoid.v1"`,
//!   `trust_role: "untrusted_opt_path_groupoid"`, `execution_admitted: false`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::Serialize;

use crate::rep_transport_rsi::{RepEquivWitness, RepKind};
use crate::self_evolving_passes::{CompilerPassFamily, SelfTvBundleVerdict, SelfTvPassVerdict};

/// Honest schema identifier for `OptPath` groupoid archive receipts.
pub const OPT_PATH_GROUPOID_SCHEMA: &str = "noble.opt-path-groupoid.v1";

/// Honest schema identifier for proof-irrelevant mere-proposition spec refinement receipts.
pub const SPEC_REFINEMENT_PROP_SCHEMA: &str = "noble.spec-refinement-prop.v1";

/// Honest trust role label (outside the Lean/Verus TCB).
pub const OPT_PATH_GROUPOID_TRUST_ROLE: &str = "untrusted_opt_path_groupoid";

const OPT_NODE_DOMAIN: &str = "noble-opt-node/v1";
const OPT_EDGE_DOMAIN: &str = "noble-opt-edge/v1";
const OPT_PATH_CANONICAL_DOMAIN: &str = "noble-opt-path-canonical/v1";
const OPT_PATH_HOMOTOPY_DOMAIN: &str = "noble-opt-path-homotopy/v1";
const OPT_SEM_CLASS_DOMAIN: &str = "noble-opt-sem-class/v1";
const SPEC_PROP_RECEIPT_DOMAIN: &str = "noble-spec-refinement-prop/v1";
const GROUPOID_RECEIPT_DOMAIN: &str = "noble-opt-path-groupoid-receipt/v1";

/// Fail-closed error code when `self.dst != next.src` during [`OptPath::compose`].
pub const E_OPT_PATH_ENDPOINT_MISMATCH: &str = "E_OPT_PATH_ENDPOINT_MISMATCH";

/// Fail-closed error code when `ct_preserved` degrades (`true -> false`) along an edge or composition.
pub const E_OPT_PATH_CT_REGRESSION: &str = "E_OPT_PATH_CT_REGRESSION";

/// Fail-closed error code when endpoints belong to different `spec_id`s.
pub const E_OPT_PATH_SPEC_MISMATCH: &str = "E_OPT_PATH_SPEC_MISMATCH";

/// Fail-closed error code when a `RepEquivWitness` repr tag disagrees with `src`/`dst` nodes.
pub const E_OPT_PATH_REPR_MISMATCH: &str = "E_OPT_PATH_REPR_MISMATCH";

/// Fail-closed error code when any stored BLAKE3 digest fails exhaustive recomputation.
pub const E_OPT_PATH_DIGEST_MISMATCH: &str = "E_OPT_PATH_DIGEST_MISMATCH";

/// Fail-closed error code when emitting a receipt from an empty [`HomotopyPathArchive`].
pub const E_OPT_PATH_EMPTY_ARCHIVE: &str = "E_OPT_PATH_EMPTY_ARCHIVE";

/// Structured fail-closed error returned by `OptPath` groupoid operations.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OptPathError {
    pub code: &'static str,
    pub detail: String,
}

impl OptPathError {
    pub fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for OptPathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for OptPathError {}

// ============================================================================
// 1. Typed Optimization Step Taxonomy, Cost Model, and Private Node Identity
// ============================================================================

/// Strongly typed optimization step family in the proof-relevant groupoid.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OptStepKind {
    PeepholeRewrite,
    RegAllocHeuristic,
    AutoVecPattern,
    NstoDagLinkSchedule,
    RepTransform,
}

impl OptStepKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PeepholeRewrite => "peephole_rewrite",
            Self::RegAllocHeuristic => "regalloc_heuristic",
            Self::AutoVecPattern => "autovec_pattern",
            Self::NstoDagLinkSchedule => "nsto_dag_link_schedule",
            Self::RepTransform => "rep_transform",
        }
    }

    pub const fn from_pass_family(family: CompilerPassFamily) -> Self {
        match family {
            CompilerPassFamily::PeepholeRewrite => Self::PeepholeRewrite,
            CompilerPassFamily::RegAllocHeuristic => Self::RegAllocHeuristic,
            CompilerPassFamily::AutoVecPattern => Self::AutoVecPattern,
            CompilerPassFamily::NstoDagLinkSchedule => Self::NstoDagLinkSchedule,
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::PeepholeRewrite => 1,
            Self::RegAllocHeuristic => 2,
            Self::AutoVecPattern => 3,
            Self::NstoDagLinkSchedule => 4,
            Self::RepTransform => 5,
        }
    }
}

/// Groupoid orientation of a verified optimization edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum StepDirection {
    Forward,
    Inverse,
}

impl StepDirection {
    pub const fn flip(self) -> Self {
        match self {
            Self::Forward => Self::Inverse,
            Self::Inverse => Self::Forward,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Forward => "forward",
            Self::Inverse => "inverse",
        }
    }

    const fn tag_byte(self) -> u8 {
        match self {
            Self::Forward => 1,
            Self::Inverse => 2,
        }
    }
}

/// Multi-objective cost vector attached to every node/endpoint in the optimization groupoid.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct PathCost {
    pub code_bytes: usize,
    pub stack_bytes: usize,
    pub insn_count: usize,
    pub ct_preserved: bool,
}

impl PathCost {
    pub const fn new(
        code_bytes: usize,
        stack_bytes: usize,
        insn_count: usize,
        ct_preserved: bool,
    ) -> Self {
        Self {
            code_bytes,
            stack_bytes,
            insn_count,
            ct_preserved,
        }
    }

    /// True iff `self` strictly Pareto-dominates `other` (never worse on any axis,
    /// strictly better on at least one of `(ct_preserved, code_bytes, stack_bytes, insn_count)`).
    pub const fn pareto_dominates(&self, other: &Self) -> bool {
        let Self {
            code_bytes: a_code,
            stack_bytes: a_stack,
            insn_count: a_insn,
            ct_preserved: a_ct,
        } = *self;
        let Self {
            code_bytes: b_code,
            stack_bytes: b_stack,
            insn_count: b_insn,
            ct_preserved: b_ct,
        } = *other;

        // CT-non-preserving candidate can never dominate a CT-preserving candidate.
        if !a_ct && b_ct {
            return false;
        }
        let no_worse = a_code <= b_code && a_stack <= b_stack && a_insn <= b_insn;
        let strictly_better =
            (a_ct && !b_ct) || a_code < b_code || a_stack < b_stack || a_insn < b_insn;
        no_worse && strictly_better
    }

    /// Deterministic lexicographic ordering key for breaking Pareto ties
    /// (CT-preserved first, then smallest code bytes, stack bytes, instruction count).
    pub const fn total_order_key(&self) -> (u8, usize, usize, usize) {
        let Self {
            code_bytes,
            stack_bytes,
            insn_count,
            ct_preserved,
        } = *self;
        let ct_penalty = if ct_preserved { 0 } else { 1 };
        (ct_penalty, code_bytes, stack_bytes, insn_count)
    }
}

/// Private-constructor BLAKE3 node identity over `(spec_id, repr_tag, code_blake3)`.
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct OptNodeId {
    spec_id: String,
    repr_tag: String,
    code_blake3: String,
    node_blake3: String,
}

impl OptNodeId {
    /// Construct a content-addressed [`OptNodeId`] bound to `(spec_id, repr_tag, code_blake3)`.
    pub fn new(
        spec_id: impl Into<String>,
        repr_tag: impl Into<String>,
        code_blake3: impl Into<String>,
    ) -> Self {
        let spec_id = spec_id.into();
        let repr_tag = repr_tag.into();
        let code_blake3 = code_blake3.into();
        let node_blake3 = compute_opt_node_blake3(&spec_id, &repr_tag, &code_blake3);
        Self {
            spec_id,
            repr_tag,
            code_blake3,
            node_blake3,
        }
    }

    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    pub fn repr_tag(&self) -> &str {
        &self.repr_tag
    }

    pub fn code_blake3(&self) -> &str {
        &self.code_blake3
    }

    pub fn node_blake3(&self) -> &str {
        &self.node_blake3
    }

    /// Canonical univalent semantic equivalence class identifier derived strictly from `spec_id`.
    pub fn sem_class_id(&self) -> String {
        compute_sem_class_id(&self.spec_id)
    }

    /// Exhaustively verify `node_blake3` (ZERO `..` wildcards).
    pub fn verify_digest(&self) -> Result<(), OptPathError> {
        let Self {
            spec_id,
            repr_tag,
            code_blake3,
            node_blake3,
        } = self;
        let expected = compute_opt_node_blake3(spec_id, repr_tag, code_blake3);
        if *node_blake3 != expected {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                format!(
                    "OptNodeId digest mismatch for spec `{spec_id}`: stored={node_blake3}, computed={expected}"
                ),
            ));
        }
        Ok(())
    }
}

// ============================================================================
// 2. Private-Constructor VerifiedOptEdge (Only Mintable via Live TV / RepEquiv)
// ============================================================================

/// Cryptographic proof-relevant evidence justifying one [`VerifiedOptEdge`].
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum EdgeEvidenceSummary {
    SelfTvPass {
        candidate_id: String,
        rule_blake3: String,
        tv_checker: &'static str,
        checker_rc: i64,
        witness_blake3: String,
    },
    SelfTvBundle {
        dst_code_blake3: String,
        cfg_witnesses_checked: usize,
        peephole_batches_checked: usize,
        peephole_rules_checked: usize,
        autovec_batches_checked: usize,
        autovec_records_checked: usize,
    },
    RepEquivTransport {
        rep_kind: RepKind,
        source_repr_tag: &'static str,
        target_repr_tag: &'static str,
        is_involution: bool,
        vectors_checked: usize,
        witness_blake3: String,
    },
}

/// Private-constructor verified 1-cell optimization step.
///
/// Can ONLY be minted from a live [`SelfTvPassVerdict`], [`SelfTvBundleVerdict`],
/// or [`RepEquivWitness`] — NEVER via `Deserialize` or raw struct literals.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedOptEdge {
    edge_label: String,
    step_kind: OptStepKind,
    direction: StepDirection,
    src: OptNodeId,
    dst: OptNodeId,
    src_cost: PathCost,
    dst_cost: PathCost,
    evidence: EdgeEvidenceSummary,
    edge_blake3: String,
}

impl VerifiedOptEdge {
    /// Mint a [`VerifiedOptEdge`] strictly from a live self-hosted `tv_*.nssa` pass verdict.
    pub fn from_self_tv_pass_verdict(
        edge_label: impl Into<String>,
        src: OptNodeId,
        dst: OptNodeId,
        src_cost: PathCost,
        dst_cost: PathCost,
        verdict: &SelfTvPassVerdict,
    ) -> Result<Self, OptPathError> {
        validate_edge_endpoints(&src, &dst, src_cost, dst_cost)?;
        let step_kind = OptStepKind::from_pass_family(verdict.family());
        let evidence = EdgeEvidenceSummary::SelfTvPass {
            candidate_id: verdict.candidate_id().to_string(),
            rule_blake3: verdict.rule_blake3().to_string(),
            tv_checker: verdict.tv_checker(),
            checker_rc: verdict.checker_rc(),
            witness_blake3: verdict.witness_blake3().to_string(),
        };
        Ok(Self::build_verified(
            edge_label.into(),
            step_kind,
            StepDirection::Forward,
            src,
            dst,
            src_cost,
            dst_cost,
            evidence,
        ))
    }

    /// Mint a [`VerifiedOptEdge`] strictly from a live self-hosted `FastTvWitnessBundle` verdict.
    pub fn from_self_tv_bundle_verdict(
        edge_label: impl Into<String>,
        step_kind: OptStepKind,
        src: OptNodeId,
        dst: OptNodeId,
        src_cost: PathCost,
        dst_cost: PathCost,
        verdict: &SelfTvBundleVerdict,
    ) -> Result<Self, OptPathError> {
        validate_edge_endpoints(&src, &dst, src_cost, dst_cost)?;
        let evidence = EdgeEvidenceSummary::SelfTvBundle {
            dst_code_blake3: dst.code_blake3().to_string(),
            cfg_witnesses_checked: verdict.cfg_witnesses_checked(),
            peephole_batches_checked: verdict.peephole_batches_checked(),
            peephole_rules_checked: verdict.peephole_rules_checked(),
            autovec_batches_checked: verdict.autovec_batches_checked(),
            autovec_records_checked: verdict.autovec_records_checked(),
        };
        Ok(Self::build_verified(
            edge_label.into(),
            step_kind,
            StepDirection::Forward,
            src,
            dst,
            src_cost,
            dst_cost,
            evidence,
        ))
    }

    /// Mint a [`VerifiedOptEdge`] strictly from a bijectivity-verified [`RepEquivWitness`].
    pub fn from_rep_equiv_witness(
        edge_label: impl Into<String>,
        src: OptNodeId,
        dst: OptNodeId,
        src_cost: PathCost,
        dst_cost: PathCost,
        witness: &RepEquivWitness,
    ) -> Result<Self, OptPathError> {
        witness.verify_digest().map_err(|e| {
            OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                format!("RepEquivWitness digest check failed: {e}"),
            )
        })?;
        validate_edge_endpoints(&src, &dst, src_cost, dst_cost)?;
        if src.repr_tag() != witness.source_repr_tag()
            || dst.repr_tag() != witness.target_repr_tag()
        {
            return Err(OptPathError::new(
                E_OPT_PATH_REPR_MISMATCH,
                format!(
                    "RepEquivWitness maps `{}` -> `{}`, but edge endpoints have `{}` -> `{}`",
                    witness.source_repr_tag(),
                    witness.target_repr_tag(),
                    src.repr_tag(),
                    dst.repr_tag()
                ),
            ));
        }
        let evidence = EdgeEvidenceSummary::RepEquivTransport {
            rep_kind: witness.rep_kind(),
            source_repr_tag: witness.source_repr_tag(),
            target_repr_tag: witness.target_repr_tag(),
            is_involution: witness.is_involution(),
            vectors_checked: witness.vectors_checked(),
            witness_blake3: witness.witness_blake3().to_string(),
        };
        Ok(Self::build_verified(
            edge_label.into(),
            OptStepKind::RepTransform,
            StepDirection::Forward,
            src,
            dst,
            src_cost,
            dst_cost,
            evidence,
        ))
    }

    fn build_verified(
        edge_label: String,
        step_kind: OptStepKind,
        direction: StepDirection,
        src: OptNodeId,
        dst: OptNodeId,
        src_cost: PathCost,
        dst_cost: PathCost,
        evidence: EdgeEvidenceSummary,
    ) -> Self {
        let edge_blake3 = compute_opt_edge_blake3(&EdgeDigestInput {
            edge_label: &edge_label,
            step_kind,
            direction,
            src: &src,
            dst: &dst,
            src_cost,
            dst_cost,
            evidence: &evidence,
        });
        Self {
            edge_label,
            step_kind,
            direction,
            src,
            dst,
            src_cost,
            dst_cost,
            evidence,
            edge_blake3,
        }
    }

    /// Symbolic groupoid inverse of this verified edge: swaps endpoints & costs,
    /// flips [`StepDirection`], and preserves semantic equivalence.
    pub fn invert(&self) -> Self {
        let Self {
            edge_label,
            step_kind,
            direction,
            src,
            dst,
            src_cost,
            dst_cost,
            evidence,
            edge_blake3: _,
        } = self;
        Self::build_verified(
            edge_label.clone(),
            *step_kind,
            direction.flip(),
            dst.clone(),
            src.clone(),
            *dst_cost,
            *src_cost,
            evidence.clone(),
        )
    }

    pub fn edge_label(&self) -> &str {
        &self.edge_label
    }

    pub const fn step_kind(&self) -> OptStepKind {
        self.step_kind
    }

    pub const fn direction(&self) -> StepDirection {
        self.direction
    }

    pub fn src(&self) -> &OptNodeId {
        &self.src
    }

    pub fn dst(&self) -> &OptNodeId {
        &self.dst
    }

    pub const fn src_cost(&self) -> PathCost {
        self.src_cost
    }

    pub const fn dst_cost(&self) -> PathCost {
        self.dst_cost
    }

    pub fn evidence(&self) -> &EdgeEvidenceSummary {
        &self.evidence
    }

    pub fn edge_blake3(&self) -> &str {
        &self.edge_blake3
    }

    /// Exhaustively verify `edge_blake3` and endpoint node digests (ZERO `..` wildcards).
    pub fn verify_digest(&self) -> Result<(), OptPathError> {
        let Self {
            edge_label,
            step_kind,
            direction,
            src,
            dst,
            src_cost,
            dst_cost,
            evidence,
            edge_blake3,
        } = self;
        src.verify_digest()?;
        dst.verify_digest()?;
        if src.spec_id() != dst.spec_id() {
            return Err(OptPathError::new(
                E_OPT_PATH_SPEC_MISMATCH,
                format!(
                    "edge `{edge_label}` spec mismatch: src=`{}`, dst=`{}`",
                    src.spec_id(),
                    dst.spec_id()
                ),
            ));
        }
        let expected = compute_opt_edge_blake3(&EdgeDigestInput {
            edge_label,
            step_kind: *step_kind,
            direction: *direction,
            src,
            dst,
            src_cost: *src_cost,
            dst_cost: *dst_cost,
            evidence,
        });
        if *edge_blake3 != expected {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                format!(
                    "VerifiedOptEdge `{edge_label}` digest mismatch: stored={edge_blake3}, computed={expected}"
                ),
            ));
        }
        Ok(())
    }
}

fn validate_edge_endpoints(
    src: &OptNodeId,
    dst: &OptNodeId,
    src_cost: PathCost,
    dst_cost: PathCost,
) -> Result<(), OptPathError> {
    src.verify_digest()?;
    dst.verify_digest()?;
    if src.spec_id() != dst.spec_id() {
        return Err(OptPathError::new(
            E_OPT_PATH_SPEC_MISMATCH,
            format!(
                "edge endpoints have incompatible spec_id: src=`{}`, dst=`{}`",
                src.spec_id(),
                dst.spec_id()
            ),
        ));
    }
    if src_cost.ct_preserved && !dst_cost.ct_preserved {
        return Err(OptPathError::new(
            E_OPT_PATH_CT_REGRESSION,
            format!(
                "edge regresses constant-time preservation (`true -> false`) on spec `{}`",
                src.spec_id()
            ),
        ));
    }
    Ok(())
}

// ============================================================================
// 3. Proof-Relevant OptPath Groupoid & Mere-Proposition Spec Truncation
// ============================================================================

/// Proof-irrelevant mere-proposition receipt (`||OptPath||_{-1}`) obtained by
/// collapsing a proof-relevant [`OptPath`] via [`OptPath::collapse_to_spec_receipt`].
///
/// Any two homotopic paths (`p1.homotopy_class_key_blake3() == p2.homotopy_class_key_blake3()`)
/// with the same `ct_preserved` flag collapse to the **exact same** [`SpecRefinementPropReceipt`].
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpecRefinementPropReceipt {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub spec_id: String,
    pub src_node_blake3: String,
    pub dst_sem_class: String,
    pub homotopy_class_key_blake3: String,
    pub ct_preserved: bool,
    pub prop_blake3: String,
}

impl SpecRefinementPropReceipt {
    /// Exhaustively verify `prop_blake3` (ZERO `..` wildcards).
    pub fn verify_prop_blake3(&self) -> Result<(), OptPathError> {
        let Self {
            schema,
            trust_role,
            execution_admitted,
            spec_id,
            src_node_blake3,
            dst_sem_class,
            homotopy_class_key_blake3,
            ct_preserved,
            prop_blake3,
        } = self;
        if *schema != SPEC_REFINEMENT_PROP_SCHEMA
            || *trust_role != OPT_PATH_GROUPOID_TRUST_ROLE
            || *execution_admitted
        {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                "SpecRefinementPropReceipt schema/trust_role/execution_admitted invariant violated",
            ));
        }
        let expected = compute_spec_prop_blake3(&SpecPropDigestInput {
            schema,
            trust_role,
            execution_admitted: *execution_admitted,
            spec_id,
            src_node_blake3,
            dst_sem_class,
            homotopy_class_key_blake3,
            ct_preserved: *ct_preserved,
        });
        if *prop_blake3 != expected {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                format!(
                    "SpecRefinementPropReceipt digest mismatch: stored={prop_blake3}, computed={expected}"
                ),
            ));
        }
        Ok(())
    }
}

/// Proof-relevant 1-cell trajectory in the optimization groupoid.
///
/// - Distinct trajectories between the same endpoints (or within the same homotopy class)
///   have **distinct** `canonical_path_blake3()`.
/// - Parallel trajectories from the same `src` refining the same `(spec_id, dst_sem_class)`
///   share an **identical** `homotopy_class_key_blake3()`.
/// - Supports groupoid identity (`refl`), verified composition (`compose`), symbolic
///   inversion (`invert`), and mere-proposition truncation (`collapse_to_spec_receipt`).
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OptPath {
    src: OptNodeId,
    dst: OptNodeId,
    src_cost: PathCost,
    dst_cost: PathCost,
    edges: Vec<VerifiedOptEdge>,
    canonical_path_blake3: String,
    homotopy_class_key_blake3: String,
}

impl OptPath {
    /// Groupoid identity path (`refl_x : x -> x`) with zero steps.
    pub fn refl(node: OptNodeId, cost: PathCost) -> Self {
        Self::build(node.clone(), node, cost, cost, Vec::new())
    }

    /// Lift a single [`VerifiedOptEdge`] into a 1-step [`OptPath`].
    pub fn from_edge(edge: VerifiedOptEdge) -> Self {
        let src = edge.src().clone();
        let dst = edge.dst().clone();
        let src_cost = edge.src_cost();
        let dst_cost = edge.dst_cost();
        Self::build(src, dst, src_cost, dst_cost, vec![edge])
    }

    /// Groupoid path composition `self ; next` (`src -> mid -> dst`).
    ///
    /// Fails closed with:
    /// - [`E_OPT_PATH_SPEC_MISMATCH`] if `self.dst.spec_id() != next.src.spec_id()`
    /// - [`E_OPT_PATH_ENDPOINT_MISMATCH`] if `self.dst != next.src`
    /// - [`E_OPT_PATH_CT_REGRESSION`] if constant-time preservation degrades (`true -> false`)
    pub fn compose(&self, next: &OptPath) -> Result<OptPath, OptPathError> {
        self.verify_integrity()?;
        next.verify_integrity()?;

        if self.dst.spec_id() != next.src.spec_id() {
            return Err(OptPathError::new(
                E_OPT_PATH_SPEC_MISMATCH,
                format!(
                    "cannot compose paths across specs: left dst spec=`{}`, right src spec=`{}`",
                    self.dst.spec_id(),
                    next.src.spec_id()
                ),
            ));
        }

        if self.dst != next.src {
            return Err(OptPathError::new(
                E_OPT_PATH_ENDPOINT_MISMATCH,
                format!(
                    "cannot compose paths: left dst node `{}` (repr=`{}`) != right src node `{}` (repr=`{}`)",
                    self.dst.node_blake3(),
                    self.dst.repr_tag(),
                    next.src.node_blake3(),
                    next.src.repr_tag()
                ),
            ));
        }

        if (self.src_cost.ct_preserved && !next.dst_cost.ct_preserved)
            || (self.dst_cost.ct_preserved && !next.dst_cost.ct_preserved)
            || (self.dst_cost.ct_preserved && !next.src_cost.ct_preserved)
        {
            return Err(OptPathError::new(
                E_OPT_PATH_CT_REGRESSION,
                format!(
                    "composition regresses constant-time preservation on spec `{}` (left_ct={}, mid_ct={}, right_ct={})",
                    self.src.spec_id(),
                    self.src_cost.ct_preserved,
                    self.dst_cost.ct_preserved,
                    next.dst_cost.ct_preserved
                ),
            ));
        }

        let mut combined_edges = Vec::with_capacity(self.edges.len().saturating_add(next.edges.len()));
        combined_edges.extend(self.edges.iter().cloned());
        combined_edges.extend(next.edges.iter().cloned());

        Ok(Self::build(
            self.src.clone(),
            next.dst.clone(),
            self.src_cost,
            next.dst_cost,
            combined_edges,
        ))
    }

    /// Symbolic groupoid inverse `p^{-1} : dst -> src`, reversing step order and
    /// flipping each edge's [`StepDirection`] while preserving semantic equivalence.
    pub fn invert(&self) -> OptPath {
        let inverted_edges: Vec<VerifiedOptEdge> =
            self.edges.iter().rev().map(VerifiedOptEdge::invert).collect();
        Self::build(
            self.dst.clone(),
            self.src.clone(),
            self.dst_cost,
            self.src_cost,
            inverted_edges,
        )
    }

    fn build(
        src: OptNodeId,
        dst: OptNodeId,
        src_cost: PathCost,
        dst_cost: PathCost,
        edges: Vec<VerifiedOptEdge>,
    ) -> Self {
        let canonical_path_blake3 = compute_canonical_path_blake3(&src, &dst, &edges);
        let dst_sem_class = dst.sem_class_id();
        let homotopy_class_key_blake3 =
            compute_homotopy_class_key_blake3(src.spec_id(), src.node_blake3(), &dst_sem_class);
        Self {
            src,
            dst,
            src_cost,
            dst_cost,
            edges,
            canonical_path_blake3,
            homotopy_class_key_blake3,
        }
    }

    pub fn src(&self) -> &OptNodeId {
        &self.src
    }

    pub fn dst(&self) -> &OptNodeId {
        &self.dst
    }

    pub const fn src_cost(&self) -> PathCost {
        self.src_cost
    }

    pub const fn dst_cost(&self) -> PathCost {
        self.dst_cost
    }

    pub fn edges(&self) -> &[VerifiedOptEdge] {
        &self.edges
    }

    pub fn step_count(&self) -> usize {
        self.edges.len()
    }

    /// Proof-relevant path digest: distinct trajectories between the same endpoints
    /// produce distinct `canonical_path_blake3` values.
    pub fn canonical_path_blake3(&self) -> &str {
        &self.canonical_path_blake3
    }

    /// 2-cell homotopy class key: depends ONLY on `(spec_id, src_node, dst_sem_class)`,
    /// grouping parallel optimization trajectories into one homotopy class.
    pub fn homotopy_class_key_blake3(&self) -> &str {
        &self.homotopy_class_key_blake3
    }

    /// Mere-proposition truncation (`||OptPath||_{-1}`): discards all proof-relevant
    /// intermediate trajectory history and returns a canonical proof-irrelevant receipt.
    pub fn collapse_to_spec_receipt(&self) -> SpecRefinementPropReceipt {
        let spec_id = self.src.spec_id().to_string();
        let src_node_blake3 = self.src.node_blake3().to_string();
        let dst_sem_class = self.dst.sem_class_id();
        let homotopy_class_key_blake3 = self.homotopy_class_key_blake3.clone();
        let ct_preserved = self.dst_cost.ct_preserved;
        let prop_blake3 = compute_spec_prop_blake3(&SpecPropDigestInput {
            schema: SPEC_REFINEMENT_PROP_SCHEMA,
            trust_role: OPT_PATH_GROUPOID_TRUST_ROLE,
            execution_admitted: false,
            spec_id: &spec_id,
            src_node_blake3: &src_node_blake3,
            dst_sem_class: &dst_sem_class,
            homotopy_class_key_blake3: &homotopy_class_key_blake3,
            ct_preserved,
        });
        SpecRefinementPropReceipt {
            schema: SPEC_REFINEMENT_PROP_SCHEMA,
            trust_role: OPT_PATH_GROUPOID_TRUST_ROLE,
            execution_admitted: false,
            spec_id,
            src_node_blake3,
            dst_sem_class,
            homotopy_class_key_blake3,
            ct_preserved,
            prop_blake3,
        }
    }

    /// Exhaustively verify every node digest, edge chain, and path digest (ZERO `..` wildcards).
    pub fn verify_integrity(&self) -> Result<(), OptPathError> {
        let Self {
            src,
            dst,
            src_cost: _,
            dst_cost: _,
            edges,
            canonical_path_blake3,
            homotopy_class_key_blake3,
        } = self;

        src.verify_digest()?;
        dst.verify_digest()?;
        if src.spec_id() != dst.spec_id() {
            return Err(OptPathError::new(
                E_OPT_PATH_SPEC_MISMATCH,
                format!(
                    "OptPath endpoints disagree on spec_id: src=`{}`, dst=`{}`",
                    src.spec_id(),
                    dst.spec_id()
                ),
            ));
        }

        if edges.is_empty() {
            if src != dst {
                return Err(OptPathError::new(
                    E_OPT_PATH_ENDPOINT_MISMATCH,
                    "zero-edge OptPath must have src == dst",
                ));
            }
        } else {
            let mut cursor = src;
            for (idx, edge) in edges.iter().enumerate() {
                edge.verify_digest()?;
                if edge.src() != cursor {
                    return Err(OptPathError::new(
                        E_OPT_PATH_ENDPOINT_MISMATCH,
                        format!(
                            "broken edge chain at step #{idx}: expected src `{}`, found `{}`",
                            cursor.node_blake3(),
                            edge.src().node_blake3()
                        ),
                    ));
                }
                cursor = edge.dst();
            }
            if cursor != dst {
                return Err(OptPathError::new(
                    E_OPT_PATH_ENDPOINT_MISMATCH,
                    format!(
                        "final edge dst `{}` disagrees with OptPath dst `{}`",
                        cursor.node_blake3(),
                        dst.node_blake3()
                    ),
                ));
            }
        }

        let expected_canon = compute_canonical_path_blake3(src, dst, edges);
        if *canonical_path_blake3 != expected_canon {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                format!(
                    "OptPath canonical_path_blake3 mismatch: stored={canonical_path_blake3}, computed={expected_canon}"
                ),
            ));
        }

        let dst_sem_class = dst.sem_class_id();
        let expected_homotopy =
            compute_homotopy_class_key_blake3(src.spec_id(), src.node_blake3(), &dst_sem_class);
        if *homotopy_class_key_blake3 != expected_homotopy {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                format!(
                    "OptPath homotopy_class_key_blake3 mismatch: stored={homotopy_class_key_blake3}, computed={expected_homotopy}"
                ),
            ));
        }

        Ok(())
    }
}

// ============================================================================
// 4. HomotopyPathArchive, ParetoWinner & OptPathGroupoidReceipt
// ============================================================================

/// Outcome of ingesting a verified [`OptPath`] into [`HomotopyPathArchive`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ArchiveIngestOutcome {
    /// Opened a brand-new 2-cell homotopy class and set this path as its initial Pareto winner.
    NewHomotopyClassWinner,
    /// Grouped into an existing homotopy class and replaced the Pareto winner with a strictly better path.
    PromotedParetoWinner,
    /// Grouped into an existing homotopy class and deduplicated (existing winner remains strictly better or equal).
    DeduplicatedHomotopicPath,
    /// Exact `canonical_path_blake3` was already present in the archive (idempotent dedup).
    DuplicateCanonicalPath,
}

/// Strictly Pareto-selected winning trajectory for one 2-cell homotopy class.
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParetoWinner {
    pub canonical_path_blake3: String,
    pub dst_node_blake3: String,
    pub dst_repr_tag: String,
    pub dst_code_blake3: String,
    pub step_count: usize,
    pub step_labels: Vec<String>,
    pub step_kinds: Vec<OptStepKind>,
    pub cost: PathCost,
}

impl ParetoWinner {
    fn from_path(path: &OptPath) -> Self {
        Self {
            canonical_path_blake3: path.canonical_path_blake3().to_string(),
            dst_node_blake3: path.dst().node_blake3().to_string(),
            dst_repr_tag: path.dst().repr_tag().to_string(),
            dst_code_blake3: path.dst().code_blake3().to_string(),
            step_count: path.step_count(),
            step_labels: path
                .edges()
                .iter()
                .map(|e| e.edge_label().to_string())
                .collect(),
            step_kinds: path.edges().iter().map(VerifiedOptEdge::step_kind).collect(),
            cost: path.dst_cost(),
        }
    }
}

/// Summary of one 2-cell homotopy class inside [`OptPathGroupoidReceipt`].
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HomotopyClassSummary {
    pub homotopy_class_key_blake3: String,
    pub spec_id: String,
    pub src_node_blake3: String,
    pub dst_sem_class: String,
    pub trajectory_count: usize,
    pub homotopic_dedup_count: usize,
    pub distinct_canonical_path_hashes: Vec<String>,
    pub winner: ParetoWinner,
    pub collapsed_prop_receipt: SpecRefinementPropReceipt,
}

/// Honest content-addressed receipt emitted by [`HomotopyPathArchive::emit_receipt`].
///
/// ZERO `Deserialize` derive.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OptPathGroupoidReceipt {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub homotopy_class_count: usize,
    pub total_paths_ingested: usize,
    pub unique_canonical_paths: usize,
    pub homotopic_paths_deduplicated: usize,
    pub classes: Vec<HomotopyClassSummary>,
    pub receipt_blake3: String,
}

impl OptPathGroupoidReceipt {
    /// Exhaustively verify `receipt_blake3` and every collapsed prop receipt (ZERO `..` wildcards).
    pub fn verify_receipt_blake3(&self) -> Result<(), OptPathError> {
        let Self {
            schema,
            trust_role,
            execution_admitted,
            homotopy_class_count,
            total_paths_ingested,
            unique_canonical_paths,
            homotopic_paths_deduplicated,
            classes,
            receipt_blake3,
        } = self;

        if *schema != OPT_PATH_GROUPOID_SCHEMA
            || *trust_role != OPT_PATH_GROUPOID_TRUST_ROLE
            || *execution_admitted
        {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                "OptPathGroupoidReceipt schema/trust_role/execution_admitted invariant violated",
            ));
        }

        for class in classes {
            class.collapsed_prop_receipt.verify_prop_blake3()?;
        }

        let expected = compute_groupoid_receipt_blake3(&GroupoidReceiptDigestInput {
            schema,
            trust_role,
            execution_admitted: *execution_admitted,
            homotopy_class_count: *homotopy_class_count,
            total_paths_ingested: *total_paths_ingested,
            unique_canonical_paths: *unique_canonical_paths,
            homotopic_paths_deduplicated: *homotopic_paths_deduplicated,
            classes,
        });
        if *receipt_blake3 != expected {
            return Err(OptPathError::new(
                E_OPT_PATH_DIGEST_MISMATCH,
                format!(
                    "OptPathGroupoidReceipt digest mismatch: stored={receipt_blake3}, computed={expected}"
                ),
            ));
        }
        Ok(())
    }
}

struct HomotopyClassBucket {
    spec_id: String,
    src_node_blake3: String,
    dst_sem_class: String,
    distinct_canonical_paths: BTreeSet<String>,
    winner_path: OptPath,
}

/// Archive that ingests parallel proof-relevant [`OptPath`] trajectories,
/// groups homotopic paths by `homotopy_class_key_blake3`, deduplicates redundant
/// 1-cells, and maintains the strictly Pareto-best [`ParetoWinner`] per class.
pub struct HomotopyPathArchive {
    buckets: BTreeMap<String, HomotopyClassBucket>,
    total_paths_ingested: usize,
    unique_canonical_paths: usize,
    homotopic_paths_deduplicated: usize,
}

impl Default for HomotopyPathArchive {
    fn default() -> Self {
        Self::new()
    }
}

impl HomotopyPathArchive {
    pub fn new() -> Self {
        Self {
            buckets: BTreeMap::new(),
            total_paths_ingested: 0,
            unique_canonical_paths: 0,
            homotopic_paths_deduplicated: 0,
        }
    }

    /// Ingest a verified [`OptPath`] into its 2-cell homotopy class and update Pareto selection.
    pub fn ingest_path(&mut self, path: OptPath) -> Result<ArchiveIngestOutcome, OptPathError> {
        path.verify_integrity()?;
        self.total_paths_ingested = self.total_paths_ingested.saturating_add(1);

        let hkey = path.homotopy_class_key_blake3().to_string();
        let ckey = path.canonical_path_blake3().to_string();

        if let Some(bucket) = self.buckets.get_mut(&hkey) {
            if !bucket.distinct_canonical_paths.insert(ckey) {
                return Ok(ArchiveIngestOutcome::DuplicateCanonicalPath);
            }
            self.unique_canonical_paths = self.unique_canonical_paths.saturating_add(1);
            self.homotopic_paths_deduplicated = self.homotopic_paths_deduplicated.saturating_add(1);

            let new_cost = path.dst_cost();
            let cur_cost = bucket.winner_path.dst_cost();
            let is_better = new_cost.pareto_dominates(&cur_cost)
                || (!cur_cost.pareto_dominates(&new_cost)
                    && new_cost.total_order_key() < cur_cost.total_order_key());
            if is_better {
                bucket.winner_path = path;
                Ok(ArchiveIngestOutcome::PromotedParetoWinner)
            } else {
                Ok(ArchiveIngestOutcome::DeduplicatedHomotopicPath)
            }
        } else {
            let mut distinct_canonical_paths = BTreeSet::new();
            distinct_canonical_paths.insert(ckey);
            let spec_id = path.src().spec_id().to_string();
            let src_node_blake3 = path.src().node_blake3().to_string();
            let dst_sem_class = path.dst().sem_class_id();
            self.buckets.insert(
                hkey,
                HomotopyClassBucket {
                    spec_id,
                    src_node_blake3,
                    dst_sem_class,
                    distinct_canonical_paths,
                    winner_path: path,
                },
            );
            self.unique_canonical_paths = self.unique_canonical_paths.saturating_add(1);
            Ok(ArchiveIngestOutcome::NewHomotopyClassWinner)
        }
    }

    pub fn homotopy_class_count(&self) -> usize {
        self.buckets.len()
    }

    pub fn total_paths_ingested(&self) -> usize {
        self.total_paths_ingested
    }

    pub fn unique_canonical_paths(&self) -> usize {
        self.unique_canonical_paths
    }

    pub fn homotopic_paths_deduplicated(&self) -> usize {
        self.homotopic_paths_deduplicated
    }

    pub fn winner_for_class(&self, homotopy_class_key_blake3: &str) -> Option<&OptPath> {
        self.buckets
            .get(homotopy_class_key_blake3)
            .map(|b| &b.winner_path)
    }

    /// Emit an honest, content-addressed [`OptPathGroupoidReceipt`] (`noble.opt-path-groupoid.v1`).
    pub fn emit_receipt(&self) -> Result<OptPathGroupoidReceipt, OptPathError> {
        if self.buckets.is_empty() {
            return Err(OptPathError::new(
                E_OPT_PATH_EMPTY_ARCHIVE,
                "cannot emit OptPathGroupoidReceipt from an empty HomotopyPathArchive",
            ));
        }

        let mut classes = Vec::with_capacity(self.buckets.len());
        for (hkey, bucket) in &self.buckets {
            let trajectory_count = bucket.distinct_canonical_paths.len();
            let homotopic_dedup_count = trajectory_count.saturating_sub(1);
            let distinct_canonical_path_hashes: Vec<String> =
                bucket.distinct_canonical_paths.iter().cloned().collect();
            let winner = ParetoWinner::from_path(&bucket.winner_path);
            let collapsed_prop_receipt = bucket.winner_path.collapse_to_spec_receipt();
            classes.push(HomotopyClassSummary {
                homotopy_class_key_blake3: hkey.clone(),
                spec_id: bucket.spec_id.clone(),
                src_node_blake3: bucket.src_node_blake3.clone(),
                dst_sem_class: bucket.dst_sem_class.clone(),
                trajectory_count,
                homotopic_dedup_count,
                distinct_canonical_path_hashes,
                winner,
                collapsed_prop_receipt,
            });
        }

        let homotopy_class_count = classes.len();
        let receipt_blake3 = compute_groupoid_receipt_blake3(&GroupoidReceiptDigestInput {
            schema: OPT_PATH_GROUPOID_SCHEMA,
            trust_role: OPT_PATH_GROUPOID_TRUST_ROLE,
            execution_admitted: false,
            homotopy_class_count,
            total_paths_ingested: self.total_paths_ingested,
            unique_canonical_paths: self.unique_canonical_paths,
            homotopic_paths_deduplicated: self.homotopic_paths_deduplicated,
            classes: &classes,
        });

        Ok(OptPathGroupoidReceipt {
            schema: OPT_PATH_GROUPOID_SCHEMA,
            trust_role: OPT_PATH_GROUPOID_TRUST_ROLE,
            execution_admitted: false,
            homotopy_class_count,
            total_paths_ingested: self.total_paths_ingested,
            unique_canonical_paths: self.unique_canonical_paths,
            homotopic_paths_deduplicated: self.homotopic_paths_deduplicated,
            classes,
            receipt_blake3,
        })
    }
}

// ============================================================================
// 5. Exhaustive Domain-Separated BLAKE3 Digests (ZERO `..` Wildcards)
// ============================================================================

fn hash_len_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_path_cost(h: &mut blake3::Hasher, cost: PathCost) {
    let PathCost {
        code_bytes,
        stack_bytes,
        insn_count,
        ct_preserved,
    } = cost;
    h.update(&(code_bytes as u64).to_le_bytes());
    h.update(&(stack_bytes as u64).to_le_bytes());
    h.update(&(insn_count as u64).to_le_bytes());
    h.update(&[u8::from(ct_preserved)]);
}

fn compute_opt_node_blake3(spec_id: &str, repr_tag: &str, code_blake3: &str) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, OPT_NODE_DOMAIN);
    hash_len_str(&mut h, spec_id);
    hash_len_str(&mut h, repr_tag);
    hash_len_str(&mut h, code_blake3);
    h.finalize().to_hex().to_string()
}

fn compute_sem_class_id(spec_id: &str) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, OPT_SEM_CLASS_DOMAIN);
    hash_len_str(&mut h, spec_id);
    h.finalize().to_hex().to_string()
}

struct EdgeDigestInput<'a> {
    edge_label: &'a str,
    step_kind: OptStepKind,
    direction: StepDirection,
    src: &'a OptNodeId,
    dst: &'a OptNodeId,
    src_cost: PathCost,
    dst_cost: PathCost,
    evidence: &'a EdgeEvidenceSummary,
}

fn compute_opt_edge_blake3(input: &EdgeDigestInput<'_>) -> String {
    let EdgeDigestInput {
        edge_label,
        step_kind,
        direction,
        src,
        dst,
        src_cost,
        dst_cost,
        evidence,
    } = input;
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, OPT_EDGE_DOMAIN);
    hash_len_str(&mut h, edge_label);
    h.update(&[step_kind.tag_byte(), direction.tag_byte()]);
    hash_len_str(&mut h, src.node_blake3());
    hash_len_str(&mut h, dst.node_blake3());
    hash_path_cost(&mut h, *src_cost);
    hash_path_cost(&mut h, *dst_cost);
    match evidence {
        EdgeEvidenceSummary::SelfTvPass {
            candidate_id,
            rule_blake3,
            tv_checker,
            checker_rc,
            witness_blake3,
        } => {
            h.update(&[1u8]);
            hash_len_str(&mut h, candidate_id);
            hash_len_str(&mut h, rule_blake3);
            hash_len_str(&mut h, tv_checker);
            h.update(&checker_rc.to_le_bytes());
            hash_len_str(&mut h, witness_blake3);
        }
        EdgeEvidenceSummary::SelfTvBundle {
            dst_code_blake3,
            cfg_witnesses_checked,
            peephole_batches_checked,
            peephole_rules_checked,
            autovec_batches_checked,
            autovec_records_checked,
        } => {
            h.update(&[2u8]);
            hash_len_str(&mut h, dst_code_blake3);
            h.update(&(*cfg_witnesses_checked as u64).to_le_bytes());
            h.update(&(*peephole_batches_checked as u64).to_le_bytes());
            h.update(&(*peephole_rules_checked as u64).to_le_bytes());
            h.update(&(*autovec_batches_checked as u64).to_le_bytes());
            h.update(&(*autovec_records_checked as u64).to_le_bytes());
        }
        EdgeEvidenceSummary::RepEquivTransport {
            rep_kind,
            source_repr_tag,
            target_repr_tag,
            is_involution,
            vectors_checked,
            witness_blake3,
        } => {
            h.update(&[3u8]);
            hash_len_str(&mut h, rep_kind.as_str());
            hash_len_str(&mut h, source_repr_tag);
            hash_len_str(&mut h, target_repr_tag);
            h.update(&[u8::from(*is_involution)]);
            h.update(&(*vectors_checked as u64).to_le_bytes());
            hash_len_str(&mut h, witness_blake3);
        }
    }
    h.finalize().to_hex().to_string()
}

fn compute_canonical_path_blake3(
    src: &OptNodeId,
    dst: &OptNodeId,
    edges: &[VerifiedOptEdge],
) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, OPT_PATH_CANONICAL_DOMAIN);
    hash_len_str(&mut h, src.node_blake3());
    hash_len_str(&mut h, dst.node_blake3());
    h.update(&(edges.len() as u64).to_le_bytes());
    for edge in edges {
        hash_len_str(&mut h, edge.edge_blake3());
    }
    h.finalize().to_hex().to_string()
}

fn compute_homotopy_class_key_blake3(
    spec_id: &str,
    src_node_blake3: &str,
    dst_sem_class: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, OPT_PATH_HOMOTOPY_DOMAIN);
    hash_len_str(&mut h, spec_id);
    hash_len_str(&mut h, src_node_blake3);
    hash_len_str(&mut h, dst_sem_class);
    h.finalize().to_hex().to_string()
}

struct SpecPropDigestInput<'a> {
    schema: &'a str,
    trust_role: &'a str,
    execution_admitted: bool,
    spec_id: &'a str,
    src_node_blake3: &'a str,
    dst_sem_class: &'a str,
    homotopy_class_key_blake3: &'a str,
    ct_preserved: bool,
}

fn compute_spec_prop_blake3(input: &SpecPropDigestInput<'_>) -> String {
    let SpecPropDigestInput {
        schema,
        trust_role,
        execution_admitted,
        spec_id,
        src_node_blake3,
        dst_sem_class,
        homotopy_class_key_blake3,
        ct_preserved,
    } = input;
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, SPEC_PROP_RECEIPT_DOMAIN);
    hash_len_str(&mut h, schema);
    hash_len_str(&mut h, trust_role);
    h.update(&[u8::from(*execution_admitted)]);
    hash_len_str(&mut h, spec_id);
    hash_len_str(&mut h, src_node_blake3);
    hash_len_str(&mut h, dst_sem_class);
    hash_len_str(&mut h, homotopy_class_key_blake3);
    h.update(&[u8::from(*ct_preserved)]);
    h.finalize().to_hex().to_string()
}

struct GroupoidReceiptDigestInput<'a> {
    schema: &'a str,
    trust_role: &'a str,
    execution_admitted: bool,
    homotopy_class_count: usize,
    total_paths_ingested: usize,
    unique_canonical_paths: usize,
    homotopic_paths_deduplicated: usize,
    classes: &'a [HomotopyClassSummary],
}

fn compute_groupoid_receipt_blake3(input: &GroupoidReceiptDigestInput<'_>) -> String {
    let GroupoidReceiptDigestInput {
        schema,
        trust_role,
        execution_admitted,
        homotopy_class_count,
        total_paths_ingested,
        unique_canonical_paths,
        homotopic_paths_deduplicated,
        classes,
    } = input;
    let mut h = blake3::Hasher::new();
    hash_len_str(&mut h, GROUPOID_RECEIPT_DOMAIN);
    hash_len_str(&mut h, schema);
    hash_len_str(&mut h, trust_role);
    h.update(&[u8::from(*execution_admitted)]);
    h.update(&(*homotopy_class_count as u64).to_le_bytes());
    h.update(&(*total_paths_ingested as u64).to_le_bytes());
    h.update(&(*unique_canonical_paths as u64).to_le_bytes());
    h.update(&(*homotopic_paths_deduplicated as u64).to_le_bytes());
    h.update(&(classes.len() as u64).to_le_bytes());
    for class in *classes {
        let HomotopyClassSummary {
            homotopy_class_key_blake3,
            spec_id,
            src_node_blake3,
            dst_sem_class,
            trajectory_count,
            homotopic_dedup_count,
            distinct_canonical_path_hashes,
            winner,
            collapsed_prop_receipt,
        } = class;
        hash_len_str(&mut h, homotopy_class_key_blake3);
        hash_len_str(&mut h, spec_id);
        hash_len_str(&mut h, src_node_blake3);
        hash_len_str(&mut h, dst_sem_class);
        h.update(&(*trajectory_count as u64).to_le_bytes());
        h.update(&(*homotopic_dedup_count as u64).to_le_bytes());
        h.update(&(distinct_canonical_path_hashes.len() as u64).to_le_bytes());
        for cpath in distinct_canonical_path_hashes {
            hash_len_str(&mut h, cpath);
        }
        let ParetoWinner {
            canonical_path_blake3,
            dst_node_blake3,
            dst_repr_tag,
            dst_code_blake3,
            step_count,
            step_labels,
            step_kinds,
            cost,
        } = winner;
        hash_len_str(&mut h, canonical_path_blake3);
        hash_len_str(&mut h, dst_node_blake3);
        hash_len_str(&mut h, dst_repr_tag);
        hash_len_str(&mut h, dst_code_blake3);
        h.update(&(*step_count as u64).to_le_bytes());
        h.update(&(step_labels.len() as u64).to_le_bytes());
        for lbl in step_labels {
            hash_len_str(&mut h, lbl);
        }
        h.update(&(step_kinds.len() as u64).to_le_bytes());
        for kind in step_kinds {
            h.update(&[kind.tag_byte()]);
        }
        hash_path_cost(&mut h, *cost);
        hash_len_str(&mut h, &collapsed_prop_receipt.prop_blake3);
    }
    h.finalize().to_hex().to_string()
}
