//! Deterministic Bounded E-Graph / Equality-Saturation MIR Superoptimizer (`r[LOWRA-SUPEROPT-01]`).
//!
//! Runs on `shared_ra::mir` strictly after guard-dominated `facts.rs` analysis and before
//! liveness/register allocation, emitting a self-contained, content-addressed data-only
//! [`SuperoptRewriteWitness`] (`execution_admitted = false`, ZERO `Deserialize`, ZERO Lean emission,
//! ZERO `HashMap`, ZERO `#[allow]`).
//!
//! Supported verified rewrite classes:
//! - Strength reduction: `mul x (2^k) -> shl x k` (`1 <= k <= 63`), `udiv x (2^k) -> shr x k`,
//!   `urem x (2^k) -> band x (2^k - 1)`
//! - Algebraic identities: `x ^ x -> 0`, `x & 0 -> 0`, `x | 0 -> x`, `x + 0 -> x`, `x - 0 -> x`,
//!   `x - x -> 0`, `x ^ 0 -> x`, `x & !0 -> x`, `x * 1 -> x`, `x * 0 -> 0`, `x << 0 -> x`,
//!   `x >> 0 -> x`, `x & x -> x`, `x | x -> x`, double negation (`-(-x) -> x`, `~~x -> x`,
//!   `bswap64(bswap64(x)) -> x`)
//! - Constant folding & copy propagation
//! - Loop-Invariant Code Motion (LICM) for pure non-trapping loop-invariant expressions
//! - Fact-driven dead-branch & redundant bounds-check elision (delegated strictly to `facts.rs`)
//! - Liveness-verified dead pure instruction elimination

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::facts::{apply_fact_elisions, ElisionKind, ElisionReport, FactEnvironment};
use super::liveness::analyze_liveness;
use super::mir::{
    BlockArgEdge, BlockId, MirBinOp, MirBlock, MirEndian, MirFunc, MirInst, MirLoopMeta,
    MirMemRegion, MirTerminator, MirUnaryOp, MirWidth, RegClass, VReg, MAX_MIR_VREGS,
};
use super::SharedRaError;

/// Schema identifier for data-only MIR superoptimization witnesses.
pub const SUPEROPT_WITNESS_SCHEMA: &str = "noble-lowra-superopt-witness/v1";

/// Fail-closed error code for tampered or malformed superoptimization witnesses.
pub const E_LOWRA_SUPEROPT_WITNESS_INVALID: &str = "E_LOWRA_SUPEROPT_WITNESS_INVALID";

/// Hard upper bound on e-graph nodes per basic block to guarantee deterministic linear-bounded time.
pub const MAX_EGRAPH_NODES: usize = 4_096;

/// Hard upper bound on equality-saturation iterations per basic block.
pub const MAX_EGRAPH_ITERS: usize = 16;

/// Hard upper bound on recorded rewrite steps per function.
pub const MAX_REWRITE_STEPS: usize = 8_192;

/// Closed enum of sound MIR rewrite rules recorded in [`SuperoptRewriteWitness`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "rule", rename_all = "snake_case")]
pub enum SuperoptRewriteRule {
    StrengthReduceMulPow2 { shift: u8 },
    StrengthReduceUdivPow2 { shift: u8 },
    StrengthReduceUremPow2 { mask: u64 },
    AlgXorSelf,
    AlgSubSelf,
    AlgAndZero,
    AlgOrZero,
    AlgAddZero,
    AlgSubZero,
    AlgXorZero,
    AlgAndAllOnes,
    AlgAndSelf,
    AlgOrSelf,
    AlgMulOne,
    AlgMulZero,
    AlgUdivOne,
    AlgUremOne,
    AlgShiftZero,
    AlgDoubleNeg,
    AlgDoubleBitNot,
    AlgDoubleBswap64,
    AlgConstFold { value: u64 },
    CopyPropagation,
    LicmHoist {
        loop_ordinal: usize,
        from_block: BlockId,
        to_preheader: BlockId,
    },
    FactDeadBranchElision {
        taken_branch: bool,
        justifying_guard_block: BlockId,
    },
    FactBoundsCheckElision {
        site_id: u32,
        justifying_guard_block: BlockId,
    },
    DeadPureInstElim,
}

/// One recorded rewrite application inside [`SuperoptRewriteWitness`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SuperoptRewriteStep {
    pub block: BlockId,
    pub inst_index: u32,
    pub rule: SuperoptRewriteRule,
    pub dst_vreg: Option<VReg>,
    pub eclass_id: Option<u32>,
    pub before_summary: String,
    pub after_summary: String,
}

/// Self-contained, content-addressed, strictly data-only witness of MIR superoptimization.
///
/// Untrusted (`execution_admitted: false`), ZERO `Deserialize`, ZERO Lean tactics.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SuperoptRewriteWitness {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub pre_mir_blake3: String,
    pub post_mir_blake3: String,
    pub egraph_iterations: usize,
    pub egraph_nodes_peak: usize,
    pub egraph_classes_peak: usize,
    pub pre_active_insts: usize,
    pub post_active_insts: usize,
    pub steps: Vec<SuperoptRewriteStep>,
    pub elision_report: ElisionReport,
    pub witness_blake3: String,
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_edge(h: &mut blake3::Hasher, edge: &BlockArgEdge) {
    let BlockArgEdge { target, args } = edge;
    h.update(&target.0.to_le_bytes());
    h.update(&(args.len() as u64).to_le_bytes());
    for v in args {
        h.update(&v.0.to_le_bytes());
    }
}

fn binop_tag(op: MirBinOp) -> u8 {
    match op {
        MirBinOp::Add => 1,
        MirBinOp::Sub => 2,
        MirBinOp::Mul => 3,
        MirBinOp::Udiv => 4,
        MirBinOp::Urem => 5,
        MirBinOp::Band => 6,
        MirBinOp::Bor => 7,
        MirBinOp::Bxor => 8,
        MirBinOp::Shl => 9,
        MirBinOp::Shr => 10,
        MirBinOp::Rol => 11,
        MirBinOp::Eq => 12,
        MirBinOp::Ne => 13,
        MirBinOp::Ult => 14,
        MirBinOp::Ule => 15,
        MirBinOp::Slt => 16,
        MirBinOp::Sle => 17,
    }
}

fn unaryop_tag(op: MirUnaryOp) -> u8 {
    match op {
        MirUnaryOp::Neg => 1,
        MirUnaryOp::BitNot => 2,
        MirUnaryOp::Bswap32 => 3,
        MirUnaryOp::Bswap64 => 4,
    }
}

fn width_tag(w: MirWidth) -> u8 {
    match w {
        MirWidth::U8 => 1,
        MirWidth::U16 => 2,
        MirWidth::U32 => 4,
        MirWidth::U64 => 8,
    }
}

fn region_tag(r: MirMemRegion) -> u8 {
    match r {
        MirMemRegion::Ram => 1,
        MirMemRegion::MmioVolatile => 2,
    }
}

fn endian_tag(e: MirEndian) -> u8 {
    match e {
        MirEndian::Little => 1,
        MirEndian::Big => 2,
    }
}

fn reg_class_tag(c: RegClass) -> u8 {
    match c {
        RegClass::Gpr => 1,
        RegClass::FpSimd => 2,
        RegClass::Flags => 3,
    }
}

/// Compute a deterministic, domain-separated BLAKE3 digest over every field of a [`MirFunc`]
/// (exhaustive field destructuring, ZERO `..` wildcards).
pub fn compute_mir_blake3(func: &MirFunc) -> String {
    let MirFunc {
        name,
        ssa_blake3,
        arity,
        num_vregs,
        vreg_classes,
        entry_vregs,
        ret_vreg,
        blocks,
        loops,
        source_slot_map,
        source_num_slots,
        source_ret_slot,
    } = func;

    let mut h = blake3::Hasher::new();
    h.update(b"noble-lowra-mir/v1\0");
    hash_str(&mut h, name);
    hash_str(&mut h, ssa_blake3);
    h.update(&(*arity as u64).to_le_bytes());
    h.update(&num_vregs.to_le_bytes());
    h.update(&(vreg_classes.len() as u64).to_le_bytes());
    for &rc in vreg_classes {
        h.update(&[reg_class_tag(rc)]);
    }
    h.update(&(entry_vregs.len() as u64).to_le_bytes());
    for &v in entry_vregs {
        h.update(&v.0.to_le_bytes());
    }
    h.update(&ret_vreg.0.to_le_bytes());
    h.update(&(blocks.len() as u64).to_le_bytes());
    for blk in blocks {
        let MirBlock {
            id,
            params,
            insts,
            terminator,
            loop_depth,
        } = blk;
        h.update(&id.0.to_le_bytes());
        h.update(&loop_depth.to_le_bytes());
        h.update(&(params.len() as u64).to_le_bytes());
        for &p in params {
            h.update(&p.0.to_le_bytes());
        }
        h.update(&(insts.len() as u64).to_le_bytes());
        for inst in insts {
            match inst {
                MirInst::Nop => {
                    h.update(&[0]);
                }
                MirInst::Const { dst, imm } => {
                    h.update(&[1]);
                    h.update(&dst.0.to_le_bytes());
                    h.update(&imm.to_le_bytes());
                }
                MirInst::Copy { dst, src } => {
                    h.update(&[2]);
                    h.update(&dst.0.to_le_bytes());
                    h.update(&src.0.to_le_bytes());
                }
                MirInst::UnaryOp { op, dst, src } => {
                    h.update(&[3, unaryop_tag(*op)]);
                    h.update(&dst.0.to_le_bytes());
                    h.update(&src.0.to_le_bytes());
                }
                MirInst::BinOp { op, dst, lhs, rhs } => {
                    h.update(&[4, binop_tag(*op)]);
                    h.update(&dst.0.to_le_bytes());
                    h.update(&lhs.0.to_le_bytes());
                    h.update(&rhs.0.to_le_bytes());
                }
                MirInst::Load {
                    region,
                    width,
                    endian,
                    dst,
                    base,
                    idx,
                } => {
                    h.update(&[5, region_tag(*region), width_tag(*width), endian_tag(*endian)]);
                    h.update(&dst.0.to_le_bytes());
                    h.update(&base.0.to_le_bytes());
                    h.update(&idx.0.to_le_bytes());
                }
                MirInst::Store {
                    region,
                    width,
                    endian,
                    base,
                    idx,
                    val,
                } => {
                    h.update(&[6, region_tag(*region), width_tag(*width), endian_tag(*endian)]);
                    h.update(&base.0.to_le_bytes());
                    h.update(&idx.0.to_le_bytes());
                    h.update(&val.0.to_le_bytes());
                }
                MirInst::BoundsCheck {
                    value,
                    limit,
                    inclusive,
                    site_id,
                } => {
                    h.update(&[7, u8::from(*inclusive)]);
                    h.update(&value.0.to_le_bytes());
                    h.update(&limit.0.to_le_bytes());
                    h.update(&site_id.to_le_bytes());
                }
                MirInst::Call {
                    dst,
                    callee_idx,
                    callee_hash,
                    is_store_world,
                    args,
                } => {
                    h.update(&[8, u8::from(*is_store_world)]);
                    h.update(&dst.0.to_le_bytes());
                    h.update(&(*callee_idx as u64).to_le_bytes());
                    hash_str(&mut h, callee_hash);
                    h.update(&(args.len() as u64).to_le_bytes());
                    for &a in args {
                        h.update(&a.0.to_le_bytes());
                    }
                }
            }
        }
        match terminator {
            MirTerminator::Jump(edge) => {
                h.update(&[1]);
                hash_edge(&mut h, edge);
            }
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => {
                h.update(&[2]);
                h.update(&cond.0.to_le_bytes());
                hash_edge(&mut h, then_edge);
                hash_edge(&mut h, else_edge);
            }
            MirTerminator::Return { value } => {
                h.update(&[3]);
                h.update(&value.0.to_le_bytes());
            }
            MirTerminator::Trap { code } => {
                h.update(&[4]);
                h.update(&code.to_le_bytes());
            }
        }
    }
    h.update(&(loops.len() as u64).to_le_bytes());
    for lp in loops {
        let MirLoopMeta {
            ordinal,
            header_block,
            body_entry_block,
            latch_block,
            exit_block,
            iter_vreg,
            count_vreg,
            iter_slot,
            count_slot,
            body_blocks,
        } = lp;
        h.update(&(*ordinal as u64).to_le_bytes());
        h.update(&header_block.0.to_le_bytes());
        h.update(&body_entry_block.0.to_le_bytes());
        h.update(&latch_block.0.to_le_bytes());
        h.update(&exit_block.0.to_le_bytes());
        h.update(&iter_vreg.0.to_le_bytes());
        h.update(&count_vreg.0.to_le_bytes());
        h.update(&(*iter_slot as u64).to_le_bytes());
        h.update(&(*count_slot as u64).to_le_bytes());
        h.update(&(body_blocks.len() as u64).to_le_bytes());
        for &bb in body_blocks {
            h.update(&bb.0.to_le_bytes());
        }
    }
    h.update(&(source_slot_map.len() as u64).to_le_bytes());
    for (&slot, &vreg) in source_slot_map {
        h.update(&(slot as u64).to_le_bytes());
        h.update(&vreg.0.to_le_bytes());
    }
    h.update(&(*source_num_slots as u64).to_le_bytes());
    h.update(&(*source_ret_slot as u64).to_le_bytes());
    h.finalize().to_hex().to_string()
}

/// Compute a deterministic domain-separated BLAKE3 digest over every field of
/// [`SuperoptRewriteWitness`] (exhaustive field destructuring, ZERO `..` wildcards).
pub fn compute_superopt_witness_blake3(w: &SuperoptRewriteWitness) -> String {
    let SuperoptRewriteWitness {
        schema,
        trust_role,
        execution_admitted,
        pre_mir_blake3,
        post_mir_blake3,
        egraph_iterations,
        egraph_nodes_peak,
        egraph_classes_peak,
        pre_active_insts,
        post_active_insts,
        steps,
        elision_report,
        witness_blake3: _,
    } = w;

    let mut h = blake3::Hasher::new();
    h.update(b"noble-lowra-superopt-witness/v1\0");
    hash_str(&mut h, schema);
    hash_str(&mut h, trust_role);
    h.update(&[u8::from(*execution_admitted)]);
    hash_str(&mut h, pre_mir_blake3);
    hash_str(&mut h, post_mir_blake3);
    h.update(&(*egraph_iterations as u64).to_le_bytes());
    h.update(&(*egraph_nodes_peak as u64).to_le_bytes());
    h.update(&(*egraph_classes_peak as u64).to_le_bytes());
    h.update(&(*pre_active_insts as u64).to_le_bytes());
    h.update(&(*post_active_insts as u64).to_le_bytes());
    hash_str(&mut h, &elision_report.witness_blake3);
    h.update(&(steps.len() as u64).to_le_bytes());
    for step in steps {
        let SuperoptRewriteStep {
            block,
            inst_index,
            rule,
            dst_vreg,
            eclass_id,
            before_summary,
            after_summary,
        } = step;
        h.update(&block.0.to_le_bytes());
        h.update(&inst_index.to_le_bytes());
        let rule_json = serde_json::to_vec(rule).unwrap_or_default();
        h.update(&(rule_json.len() as u64).to_le_bytes());
        h.update(&rule_json);
        match dst_vreg {
            Some(v) => {
                h.update(&[1]);
                h.update(&v.0.to_le_bytes());
            }
            None => {
                h.update(&[0]);
            }
        }
        match eclass_id {
            Some(id) => {
                h.update(&[1]);
                h.update(&id.to_le_bytes());
            }
            None => {
                h.update(&[0]);
            }
        }
        hash_str(&mut h, before_summary);
        hash_str(&mut h, after_summary);
    }
    h.finalize().to_hex().to_string()
}

/// Fail-closed integrity check for a [`SuperoptRewriteWitness`] against `(pre, post)` MIR.
pub fn verify_superopt_witness_integrity(
    pre: &MirFunc,
    post: &MirFunc,
    witness: &SuperoptRewriteWitness,
) -> Result<(), SharedRaError> {
    let SuperoptRewriteWitness {
        schema,
        trust_role,
        execution_admitted,
        pre_mir_blake3,
        post_mir_blake3,
        egraph_iterations,
        egraph_nodes_peak,
        egraph_classes_peak: _,
        pre_active_insts,
        post_active_insts,
        steps,
        elision_report,
        witness_blake3,
    } = witness;

    if *schema != SUPEROPT_WITNESS_SCHEMA {
        return Err(SharedRaError::ForgedFact {
            detail: format!("{E_LOWRA_SUPEROPT_WITNESS_INVALID}: schema mismatch `{schema}`"),
        });
    }
    if *trust_role != "untrusted_compiler_data_only" || *execution_admitted {
        return Err(SharedRaError::ForgedFact {
            detail: format!(
                "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: untrusted witness must have execution_admitted=false"
            ),
        });
    }
    if *egraph_iterations > MAX_EGRAPH_ITERS * pre.blocks.len().max(1)
        || *egraph_nodes_peak > MAX_EGRAPH_NODES
    {
        return Err(SharedRaError::ForgedFact {
            detail: format!("{E_LOWRA_SUPEROPT_WITNESS_INVALID}: e-graph budget exceeded"),
        });
    }
    let expected_pre = compute_mir_blake3(pre);
    if *pre_mir_blake3 != expected_pre {
        return Err(SharedRaError::ForgedFact {
            detail: format!(
                "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: pre_mir_blake3 mismatch (expected {expected_pre}, got {pre_mir_blake3})"
            ),
        });
    }
    let expected_post = compute_mir_blake3(post);
    if *post_mir_blake3 != expected_post {
        return Err(SharedRaError::ForgedFact {
            detail: format!(
                "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: post_mir_blake3 mismatch (expected {expected_post}, got {post_mir_blake3})"
            ),
        });
    }
    if *pre_active_insts != pre.active_inst_count() {
        return Err(SharedRaError::ForgedFact {
            detail: format!(
                "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: pre_active_insts mismatch"
            ),
        });
    }
    if *post_active_insts != post.active_inst_count() {
        return Err(SharedRaError::ForgedFact {
            detail: format!(
                "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: post_active_insts mismatch"
            ),
        });
    }
    if elision_report.execution_admitted {
        return Err(SharedRaError::ForgedFact {
            detail: format!(
                "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: embedded elision_report forged execution_admitted=true"
            ),
        });
    }
    for step in steps {
        match step.rule {
            SuperoptRewriteRule::StrengthReduceMulPow2 { shift }
            | SuperoptRewriteRule::StrengthReduceUdivPow2 { shift } => {
                if shift == 0 || shift >= 64 {
                    return Err(SharedRaError::ForgedFact {
                        detail: format!(
                            "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: invalid shift amount {shift} (must be 1..=63)"
                        ),
                    });
                }
            }
            SuperoptRewriteRule::StrengthReduceUremPow2 { mask } => {
                if mask == 0 || mask == u64::MAX || !(mask + 1).is_power_of_two() {
                    return Err(SharedRaError::ForgedFact {
                        detail: format!(
                            "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: invalid urem mask {mask:#x} (mask+1 must be pow2 >= 2)"
                        ),
                    });
                }
            }
            SuperoptRewriteRule::AlgXorSelf
            | SuperoptRewriteRule::AlgSubSelf
            | SuperoptRewriteRule::AlgAndZero
            | SuperoptRewriteRule::AlgOrZero
            | SuperoptRewriteRule::AlgAddZero
            | SuperoptRewriteRule::AlgSubZero
            | SuperoptRewriteRule::AlgXorZero
            | SuperoptRewriteRule::AlgAndAllOnes
            | SuperoptRewriteRule::AlgAndSelf
            | SuperoptRewriteRule::AlgOrSelf
            | SuperoptRewriteRule::AlgMulOne
            | SuperoptRewriteRule::AlgMulZero
            | SuperoptRewriteRule::AlgUdivOne
            | SuperoptRewriteRule::AlgUremOne
            | SuperoptRewriteRule::AlgShiftZero
            | SuperoptRewriteRule::AlgDoubleNeg
            | SuperoptRewriteRule::AlgDoubleBitNot
            | SuperoptRewriteRule::AlgDoubleBswap64
            | SuperoptRewriteRule::AlgConstFold { value: _ }
            | SuperoptRewriteRule::CopyPropagation
            | SuperoptRewriteRule::LicmHoist {
                loop_ordinal: _,
                from_block: _,
                to_preheader: _,
            }
            | SuperoptRewriteRule::FactDeadBranchElision {
                taken_branch: _,
                justifying_guard_block: _,
            }
            | SuperoptRewriteRule::FactBoundsCheckElision {
                site_id: _,
                justifying_guard_block: _,
            }
            | SuperoptRewriteRule::DeadPureInstElim => {}
        }
    }
    let expected_digest = compute_superopt_witness_blake3(witness);
    if *witness_blake3 != expected_digest {
        return Err(SharedRaError::ForgedFact {
            detail: format!(
                "{E_LOWRA_SUPEROPT_WITNESS_INVALID}: witness_blake3 mismatch (expected {expected_digest}, got {witness_blake3})"
            ),
        });
    }
    post.validate()?;
    Ok(())
}

// ============================================================================
// Bounded Deterministic E-Graph (Zero `HashMap`, Union-Find + Congruence)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct EClassId(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ENode {
    Const(u64),
    /// SSA-versioned symbol `(vreg, version)` preventing stale-register aliasing on mutable slots.
    Sym(VReg, u32),
    Unary(MirUnaryOp, EClassId),
    Bin(MirBinOp, EClassId, EClassId),
}

struct MirEGraph {
    parent: Vec<u32>,
    classes: BTreeMap<EClassId, BTreeSet<ENode>>,
    hashcons: BTreeMap<ENode, EClassId>,
    const_val: BTreeMap<EClassId, u64>,
    node_count: usize,
    pending_rebuilds: Vec<EClassId>,
}

impl MirEGraph {
    fn new() -> Self {
        Self {
            parent: Vec::new(),
            classes: BTreeMap::new(),
            hashcons: BTreeMap::new(),
            const_val: BTreeMap::new(),
            node_count: 0,
            pending_rebuilds: Vec::new(),
        }
    }

    fn find(&mut self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        while self.parent[cur as usize] != cur {
            cur = self.parent[cur as usize];
        }
        let root = cur;
        let mut walk = id.0;
        while self.parent[walk as usize] != root {
            let next = self.parent[walk as usize];
            self.parent[walk as usize] = root;
            walk = next;
        }
        EClassId(root)
    }

    fn find_const(&self, id: EClassId) -> EClassId {
        let mut cur = id.0;
        while self.parent[cur as usize] != cur {
            cur = self.parent[cur as usize];
        }
        EClassId(cur)
    }

    fn canonicalize(&mut self, node: ENode) -> ENode {
        match node {
            ENode::Const(c) => ENode::Const(c),
            ENode::Sym(v, ver) => ENode::Sym(v, ver),
            ENode::Unary(op, a) => ENode::Unary(op, self.find(a)),
            ENode::Bin(op, a, b) => {
                let ca = self.find(a);
                let cb = self.find(b);
                if op.is_commutative() {
                    // Canonical order: keep Const on rhs when mixed, else ascending EClassId.
                    let a_is_c = self.const_val.contains_key(&ca);
                    let b_is_c = self.const_val.contains_key(&cb);
                    if a_is_c && !b_is_c {
                        ENode::Bin(op, cb, ca)
                    } else if !a_is_c && b_is_c {
                        ENode::Bin(op, ca, cb)
                    } else if ca <= cb {
                        ENode::Bin(op, ca, cb)
                    } else {
                        ENode::Bin(op, cb, ca)
                    }
                } else {
                    ENode::Bin(op, ca, cb)
                }
            }
        }
    }

    fn add(&mut self, raw: ENode) -> Option<EClassId> {
        let node = self.canonicalize(raw);
        if let Some(&existing) = self.hashcons.get(&node) {
            return Some(self.find(existing));
        }
        if self.node_count >= MAX_EGRAPH_NODES {
            return None;
        }
        let id = EClassId(self.parent.len() as u32);
        self.parent.push(id.0);
        let mut set = BTreeSet::new();
        set.insert(node);
        self.classes.insert(id, set);
        self.hashcons.insert(node, id);
        if let ENode::Const(c) = node {
            self.const_val.insert(id, c);
        }
        self.node_count += 1;
        Some(id)
    }

    fn union(&mut self, a: EClassId, b: EClassId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        // Deterministic canonical root: smaller EClassId wins.
        let (keep, drop_id) = if ra.0 < rb.0 { (ra, rb) } else { (rb, ra) };
        self.parent[drop_id.0 as usize] = keep.0;
        if let Some(dropped_nodes) = self.classes.remove(&drop_id) {
            if let Some(keep_nodes) = self.classes.get_mut(&keep) {
                keep_nodes.extend(dropped_nodes);
            }
        }
        if let Some(c) = self.const_val.remove(&drop_id) {
            self.const_val.entry(keep).or_insert(c);
        }
        self.pending_rebuilds.push(keep);
        true
    }

    fn rebuild(&mut self) {
        while !self.pending_rebuilds.is_empty() {
            self.pending_rebuilds.clear();
            let class_ids: Vec<EClassId> = self.classes.keys().copied().collect();
            let mut new_hashcons: BTreeMap<ENode, EClassId> = BTreeMap::new();
            let mut merges: Vec<(EClassId, EClassId)> = Vec::new();
            for cid in class_ids {
                let root = self.find(cid);
                let old_nodes: Vec<ENode> = self
                    .classes
                    .get(&root)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default();
                let mut rebuilt = BTreeSet::new();
                for n in old_nodes {
                    let cn = self.canonicalize(n);
                    if let Some(&prev) = new_hashcons.get(&cn) {
                        let pr = self.find(prev);
                        if pr != root {
                            merges.push((pr, root));
                        }
                    } else {
                        new_hashcons.insert(cn, root);
                    }
                    rebuilt.insert(cn);
                }
                self.classes.insert(root, rebuilt);
            }
            self.hashcons = new_hashcons;
            for (x, y) in merges {
                self.union(x, y);
            }
        }
    }

    fn const_of(&self, id: EClassId) -> Option<u64> {
        let root = self.find_const(id);
        self.const_val.get(&root).copied()
    }

    /// Run bounded equality saturation for at most `MAX_EGRAPH_ITERS` rounds.
    /// Returns the number of saturation iterations executed.
    fn saturate(&mut self) -> usize {
        let mut iters = 0usize;
        while iters < MAX_EGRAPH_ITERS && self.node_count < MAX_EGRAPH_NODES {
            iters += 1;
            let mut changed = false;
            let snapshot: Vec<(EClassId, Vec<ENode>)> = self
                .classes
                .iter()
                .map(|(&cid, nodes)| (cid, nodes.iter().copied().collect()))
                .collect();

            let mut to_add_and_union: Vec<(EClassId, ENode)> = Vec::new();
            let mut direct_unions: Vec<(EClassId, EClassId)> = Vec::new();

            for (cid, nodes) in &snapshot {
                for &node in nodes {
                    match node {
                        ENode::Const(_) | ENode::Sym(_, _) => {}
                        ENode::Unary(op, a) => {
                            if let Some(ca) = self.const_of(a) {
                                to_add_and_union.push((*cid, ENode::Const(op.eval(ca))));
                            }
                            // Double-involution rules: Neg(Neg(x)) -> x, BitNot(BitNot(x)) -> x,
                            // Bswap64(Bswap64(x)) -> x.
                            let a_root = self.find_const(a);
                            if let Some(inner_nodes) = self.classes.get(&a_root) {
                                for &inner in inner_nodes {
                                    match (op, inner) {
                                        (MirUnaryOp::Neg, ENode::Unary(MirUnaryOp::Neg, x))
                                        | (MirUnaryOp::BitNot, ENode::Unary(MirUnaryOp::BitNot, x))
                                        | (
                                            MirUnaryOp::Bswap64,
                                            ENode::Unary(MirUnaryOp::Bswap64, x),
                                        ) => {
                                            direct_unions.push((*cid, x));
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                        ENode::Bin(op, a, b) => {
                            let ra = self.find_const(a);
                            let rb = self.find_const(b);
                            let ca = self.const_of(ra);
                            let cb = self.const_of(rb);

                            // 1. Pure constant folding (skip div/rem by zero).
                            if let (Some(va), Some(vb)) = (ca, cb) {
                                if op.is_total_pure() || vb != 0 {
                                    to_add_and_union.push((*cid, ENode::Const(op.eval(va, vb))));
                                }
                            }

                            // 2. Same-operand identities (`x ^ x -> 0`, `x - x -> 0`, `x & x -> x`, `x | x -> x`).
                            if ra == rb {
                                match op {
                                    MirBinOp::Bxor | MirBinOp::Sub => {
                                        to_add_and_union.push((*cid, ENode::Const(0)));
                                    }
                                    MirBinOp::Band | MirBinOp::Bor => {
                                        direct_unions.push((*cid, ra));
                                    }
                                    MirBinOp::Eq | MirBinOp::Ule | MirBinOp::Sle => {
                                        to_add_and_union.push((*cid, ENode::Const(1)));
                                    }
                                    MirBinOp::Ne | MirBinOp::Ult | MirBinOp::Slt => {
                                        to_add_and_union.push((*cid, ENode::Const(0)));
                                    }
                                    _ => {}
                                }
                            }

                            // 3. Right-hand constant identities & strength reduction.
                            if let Some(vb) = cb {
                                match op {
                                    MirBinOp::Add | MirBinOp::Sub | MirBinOp::Bor | MirBinOp::Bxor
                                        if vb == 0 =>
                                    {
                                        direct_unions.push((*cid, ra));
                                    }
                                    MirBinOp::Band if vb == 0 => {
                                        to_add_and_union.push((*cid, ENode::Const(0)));
                                    }
                                    MirBinOp::Band if vb == u64::MAX => {
                                        direct_unions.push((*cid, ra));
                                    }
                                    MirBinOp::Mul if vb == 0 => {
                                        to_add_and_union.push((*cid, ENode::Const(0)));
                                    }
                                    MirBinOp::Mul if vb == 1 => {
                                        direct_unions.push((*cid, ra));
                                    }
                                    MirBinOp::Mul if vb >= 2 && vb.is_power_of_two() => {
                                        let sh = vb.trailing_zeros() as u64;
                                        if let Some(sh_id) = self.add(ENode::Const(sh)) {
                                            to_add_and_union
                                                .push((*cid, ENode::Bin(MirBinOp::Shl, ra, sh_id)));
                                        }
                                    }
                                    MirBinOp::Udiv if vb == 1 => {
                                        direct_unions.push((*cid, ra));
                                    }
                                    MirBinOp::Udiv if vb >= 2 && vb.is_power_of_two() => {
                                        let sh = vb.trailing_zeros() as u64;
                                        if let Some(sh_id) = self.add(ENode::Const(sh)) {
                                            to_add_and_union
                                                .push((*cid, ENode::Bin(MirBinOp::Shr, ra, sh_id)));
                                        }
                                    }
                                    MirBinOp::Urem if vb == 1 => {
                                        to_add_and_union.push((*cid, ENode::Const(0)));
                                    }
                                    MirBinOp::Urem if vb >= 2 && vb.is_power_of_two() => {
                                        let mask = vb - 1;
                                        if let Some(m_id) = self.add(ENode::Const(mask)) {
                                            to_add_and_union
                                                .push((*cid, ENode::Bin(MirBinOp::Band, ra, m_id)));
                                        }
                                    }
                                    MirBinOp::Shl | MirBinOp::Shr | MirBinOp::Rol
                                        if (vb & 63) == 0 =>
                                    {
                                        direct_unions.push((*cid, ra));
                                    }
                                    // Double bitwise negation via `Bxor(Bxor(x, !0), !0) -> x`.
                                    MirBinOp::Bxor if vb == u64::MAX => {
                                        if let Some(inner_nodes) = self.classes.get(&ra) {
                                            for &inner in inner_nodes {
                                                if let ENode::Bin(MirBinOp::Bxor, x, m) = inner {
                                                    if self.const_of(m) == Some(u64::MAX) {
                                                        direct_unions.push((*cid, x));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }

                            // 4. Double arithmetic negation via `Sub(0, Sub(0, x)) -> x`.
                            if op == MirBinOp::Sub && ca == Some(0) {
                                if let Some(inner_nodes) = self.classes.get(&rb) {
                                    for &inner in inner_nodes {
                                        if let ENode::Bin(MirBinOp::Sub, z, x) = inner {
                                            if self.const_of(z) == Some(0) {
                                                direct_unions.push((*cid, x));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            for (cid, new_node) in to_add_and_union {
                if let Some(nid) = self.add(new_node) {
                    if self.union(cid, nid) {
                        changed = true;
                    }
                }
            }
            for (x, y) in direct_unions {
                if self.union(x, y) {
                    changed = true;
                }
            }
            if changed {
                self.rebuild();
            } else {
                break;
            }
        }
        iters
    }
}

fn summarize_inst(inst: &MirInst) -> String {
    match inst {
        MirInst::Nop => "nop".to_string(),
        MirInst::Const { dst, imm } => format!("{dst} = const {imm:#x}"),
        MirInst::Copy { dst, src } => format!("{dst} = copy {src}"),
        MirInst::UnaryOp { op, dst, src } => format!("{dst} = {op:?} {src}"),
        MirInst::BinOp { op, dst, lhs, rhs } => format!("{dst} = {op:?} {lhs}, {rhs}"),
        MirInst::Load {
            width,
            endian,
            dst,
            base,
            idx,
            ..
        } => format!("{dst} = load.{width:?}.{endian:?} [{base}+{idx}]"),
        MirInst::Store {
            width,
            endian,
            base,
            idx,
            val,
            ..
        } => format!("store.{width:?}.{endian:?} [{base}+{idx}], {val}"),
        MirInst::BoundsCheck {
            value,
            limit,
            inclusive,
            site_id,
        } => format!("bchk#{site_id} {value} {} {limit}", if *inclusive { "<=" } else { "<" }),
        MirInst::Call {
            dst,
            callee_idx,
            args,
            ..
        } => format!("{dst} = call#{callee_idx}({} args)", args.len()),
    }
}

fn push_step(steps: &mut Vec<SuperoptRewriteStep>, step: SuperoptRewriteStep) {
    if steps.len() < MAX_REWRITE_STEPS {
        steps.push(step);
    }
}

/// Allocate a fresh single-def GPR temporary vreg inside `func`.
fn alloc_fresh_vreg(func: &mut MirFunc) -> Result<VReg, SharedRaError> {
    if func.num_vregs >= MAX_MIR_VREGS {
        return Err(SharedRaError::InvalidMir {
            detail: format!("superopt vreg allocation exceeds MAX_MIR_VREGS ({MAX_MIR_VREGS})"),
        });
    }
    let v = VReg(func.num_vregs);
    func.num_vregs += 1;
    func.vreg_classes.push(RegClass::Gpr);
    Ok(v)
}

/// Collect single-def global constants across the function (identical discipline to `facts.rs`).
fn collect_global_consts(func: &MirFunc) -> BTreeMap<VReg, u64> {
    let mut def_counts: BTreeMap<VReg, usize> = BTreeMap::new();
    let mut const_vals: BTreeMap<VReg, u64> = BTreeMap::new();
    for &v in &func.entry_vregs {
        *def_counts.entry(v).or_insert(0) += 1;
    }
    for blk in &func.blocks {
        for &p in &blk.params {
            *def_counts.entry(p).or_insert(0) += 1;
        }
        for inst in &blk.insts {
            if let Some(d) = inst.def() {
                *def_counts.entry(d).or_insert(0) += 1;
                if let MirInst::Const { imm, .. } = inst {
                    const_vals.insert(d, *imm);
                }
            }
        }
    }
    let mut out = BTreeMap::new();
    for (v, c) in const_vals {
        if def_counts.get(&v).copied().unwrap_or(0) == 1 {
            out.insert(v, c);
        }
    }
    out
}

/// Hoist strictly pure, non-trapping, loop-invariant instructions out of structured `ForLoop`
/// bodies into a unique dominating preheader block (`LicmHoist`).
fn run_licm(func: &mut MirFunc, steps: &mut Vec<SuperoptRewriteStep>) {
    if func.loops.is_empty() {
        return;
    }
    let (_, preds) = func.cfg_edges();
    let global_consts = collect_global_consts(func);

    // Count total definitions per vreg across the entire function; we ONLY hoist defs of
    // single-def vregs (excluding entry params) so hoisting can NEVER clobber a value live
    // on a zero-trip path bypassing the loop!
    let mut total_defs: BTreeMap<VReg, usize> = BTreeMap::new();
    let mut entry_set: BTreeSet<VReg> = BTreeSet::new();
    for &v in &func.entry_vregs {
        entry_set.insert(v);
        *total_defs.entry(v).or_insert(0) += 1;
    }
    for blk in &func.blocks {
        for &p in &blk.params {
            *total_defs.entry(p).or_insert(0) += 1;
        }
        for inst in &blk.insts {
            if let Some(d) = inst.def() {
                *total_defs.entry(d).or_insert(0) += 1;
            }
        }
    }

    let loops_snapshot = func.loops.clone();
    for lp in &loops_snapshot {
        let mut loop_blocks: BTreeSet<BlockId> = lp.body_blocks.clone();
        loop_blocks.insert(lp.header_block);

        // Find the unique outside predecessor of `header_block` ending with `Jump(header_block)`.
        let outside_preds: Vec<BlockId> = preds[lp.header_block.index()]
            .iter()
            .copied()
            .filter(|p| !loop_blocks.contains(p))
            .collect();
        if outside_preds.len() != 1 {
            continue;
        }
        let preheader = outside_preds[0];
        let valid_preheader = matches!(
            &func.blocks[preheader.index()].terminator,
            MirTerminator::Jump(edge) if edge.target == lp.header_block && edge.args.is_empty()
        );
        if !valid_preheader {
            continue;
        }

        // Compute all vregs written anywhere in the loop; iteratively peel off hoistable defs.
        let mut loop_written: BTreeSet<VReg> = BTreeSet::new();
        for &bid in &loop_blocks {
            let blk = &func.blocks[bid.index()];
            for &p in &blk.params {
                loop_written.insert(p);
            }
            for inst in &blk.insts {
                if let Some(d) = inst.def() {
                    loop_written.insert(d);
                }
            }
        }

        // Fixed-point hoisting within this loop so chains of pure loop-invariant ops hoist in order.
        let mut hoisted_any = true;
        while hoisted_any {
            hoisted_any = false;
            let ordered_body: Vec<BlockId> = lp.body_blocks.iter().copied().collect();
            for bid in ordered_body {
                let n_insts = func.blocks[bid.index()].insts.len();
                for inst_idx in 0..n_insts {
                    let inst = func.blocks[bid.index()].insts[inst_idx].clone();
                    let Some(dst) = inst.def() else {
                        continue;
                    };
                    if entry_set.contains(&dst)
                        || total_defs.get(&dst).copied().unwrap_or(0) != 1
                        || dst == lp.iter_vreg
                        || dst == lp.count_vreg
                    {
                        continue;
                    }
                    // Must be strictly pure and non-trapping.
                    let is_pure_hoistable = match &inst {
                        MirInst::Const { .. }
                        | MirInst::Copy { .. }
                        | MirInst::UnaryOp { .. } => true,
                        MirInst::BinOp { op, rhs, .. } => {
                            op.is_total_pure()
                                || global_consts.get(rhs).copied().unwrap_or(0) != 0
                        }
                        MirInst::Nop
                        | MirInst::Load { .. }
                        | MirInst::Store { .. }
                        | MirInst::BoundsCheck { .. }
                        | MirInst::Call { .. } => false,
                    };
                    if !is_pure_hoistable {
                        continue;
                    }
                    // Avoid hoisting loop-latch increment constant `1` if it's only used by latch
                    //? Actually hoisting a `Const 1` used only in the latch is ALSO strictly valid
                    // and saves re-materializing `1` every iteration!
                    let mut uses = Vec::new();
                    inst.uses(&mut uses);
                    if uses.iter().any(|u| loop_written.contains(u)) {
                        continue;
                    }

                    // Hoist into `preheader`!
                    let before_summary = summarize_inst(&inst);
                    func.blocks[preheader.index()].insts.push(inst);
                    func.blocks[bid.index()].insts[inst_idx] = MirInst::Nop;
                    loop_written.remove(&dst);
                    hoisted_any = true;

                    push_step(
                        steps,
                        SuperoptRewriteStep {
                            block: bid,
                            inst_index: inst_idx as u32,
                            rule: SuperoptRewriteRule::LicmHoist {
                                loop_ordinal: lp.ordinal,
                                from_block: bid,
                                to_preheader: preheader,
                            },
                            dst_vreg: Some(dst),
                            eclass_id: None,
                            before_summary,
                            after_summary: format!("hoisted to {preheader}"),
                        },
                    );
                }
            }
        }
    }
}

/// Run block-local bounded e-graph equality saturation + strength reduction + algebraic
/// simplification + copy propagation across every reachable block in deterministic RPO order.
fn run_egraph_block_superopt(
    func: &mut MirFunc,
    steps: &mut Vec<SuperoptRewriteStep>,
) -> Result<(usize, usize, usize), SharedRaError> {
    let global_consts = collect_global_consts(func);
    let rpo = func.reachable_rpo();
    let mut total_iters = 0usize;
    let mut peak_nodes = 0usize;
    let mut peak_classes = 0usize;

    for bid in rpo {
        let orig_insts = func.blocks[bid.index()].insts.clone();
        if orig_insts.is_empty() {
            continue;
        }

        // Phase A: Build SSA-versioned e-graph for this block.
        let mut eg = MirEGraph::new();
        let mut cur_val: BTreeMap<VReg, EClassId> = BTreeMap::new();
        let mut versions: BTreeMap<VReg, u32> = BTreeMap::new();
        let mut inst_eclass: Vec<Option<EClassId>> = vec![None; orig_insts.len()];

        // Seed globally constant single-def vregs into this block's e-graph.
        for (&v, &c) in &global_consts {
            if let Some(ec) = eg.add(ENode::Const(c)) {
                cur_val.insert(v, ec);
            }
        }

        let get_or_sym =
            |v: VReg, eg: &mut MirEGraph, cur_val: &mut BTreeMap<VReg, EClassId>| -> Option<EClassId> {
                if let Some(&ec) = cur_val.get(&v) {
                    return Some(eg.find(ec));
                }
                let ec = eg.add(ENode::Sym(v, 0))?;
                cur_val.insert(v, ec);
                Some(ec)
            };

        for (idx, inst) in orig_insts.iter().enumerate() {
            match *inst {
                MirInst::Nop => {}
                MirInst::Const { dst, imm } => {
                    if let Some(ec) = eg.add(ENode::Const(imm)) {
                        cur_val.insert(dst, ec);
                        inst_eclass[idx] = Some(ec);
                    }
                }
                MirInst::Copy { dst, src } => {
                    if let Some(src_ec) = get_or_sym(src, &mut eg, &mut cur_val) {
                        cur_val.insert(dst, src_ec);
                        inst_eclass[idx] = Some(src_ec);
                    }
                }
                MirInst::UnaryOp { op, dst, src } => {
                    if let Some(src_ec) = get_or_sym(src, &mut eg, &mut cur_val) {
                        if let Some(ec) = eg.add(ENode::Unary(op, src_ec)) {
                            cur_val.insert(dst, ec);
                            inst_eclass[idx] = Some(ec);
                        }
                    }
                }
                MirInst::BinOp { op, dst, lhs, rhs } => {
                    if let (Some(l_ec), Some(r_ec)) = (
                        get_or_sym(lhs, &mut eg, &mut cur_val),
                        get_or_sym(rhs, &mut eg, &mut cur_val),
                    ) {
                        if let Some(ec) = eg.add(ENode::Bin(op, l_ec, r_ec)) {
                            cur_val.insert(dst, ec);
                            inst_eclass[idx] = Some(ec);
                        }
                    }
                }
                MirInst::Load { dst, .. } | MirInst::Call { dst, .. } => {
                    let ver = versions.entry(dst).or_insert(0);
                    *ver += 1;
                    if let Some(ec) = eg.add(ENode::Sym(dst, *ver)) {
                        cur_val.insert(dst, ec);
                        inst_eclass[idx] = Some(ec);
                    }
                }
                MirInst::Store { .. } | MirInst::BoundsCheck { .. } => {}
            }
        }

        // Phase B: Bounded equality saturation!
        let iters = eg.saturate();
        total_iters += iters;
        peak_nodes = peak_nodes.max(eg.node_count);
        peak_classes = peak_classes.max(eg.classes.len());

        // Phase C: Re-walk block sequentially, maintaining exact currently-live vreg->eclass map
        // so every extracted rewrite is 100% sound under mutable StoreWorld slots!
        let mut live_ec: BTreeMap<VReg, EClassId> = BTreeMap::new();
        for (&v, &c) in &global_consts {
            if let Some(&ec) = eg.hashcons.get(&ENode::Const(c)) {
                live_ec.insert(v, eg.find(ec));
            }
        }
        // Also seed entry symbols for vregs read before being written in this block.
        for (&v, &ec) in &cur_val {
            if let Some(&sym0) = eg.hashcons.get(&ENode::Sym(v, 0)) {
                live_ec.entry(v).or_insert_with(|| eg.find(sym0));
            }
            let _ = ec;
        }

        let find_live_vreg_for = |target: EClassId,
                                  eg: &mut MirEGraph,
                                  live_ec: &BTreeMap<VReg, EClassId>,
                                  prefer: Option<VReg>|
         -> Option<VReg> {
            let root = eg.find(target);
            if let Some(pv) = prefer {
                if live_ec.get(&pv).map(|&e| eg.find(e)) == Some(root) {
                    return Some(pv);
                }
            }
            // Deterministic lowest-VReg match.
            for (&v, &e) in live_ec {
                if eg.find(e) == root {
                    return Some(v);
                }
            }
            None
        };

        let mut new_insts: Vec<MirInst> = Vec::with_capacity(orig_insts.len() + 8);
        let mut copy_alias: BTreeMap<VReg, VReg> = BTreeMap::new();

        for (idx, inst) in orig_insts.iter().enumerate() {
            // Apply intra-block copy propagation to operand reads first.
            let resolve_copy = |v: VReg, aliases: &BTreeMap<VReg, VReg>| -> VReg {
                let mut cur = v;
                let mut guard = 0usize;
                while let Some(&next) = aliases.get(&cur) {
                    if next == cur || guard > 32 {
                        break;
                    }
                    cur = next;
                    guard += 1;
                }
                cur
            };

            let before_summary = summarize_inst(inst);
            let mut emitted_replacement: Option<(Vec<MirInst>, SuperoptRewriteRule, Option<u32>)> =
                None;

            if let Some(ec_raw) = inst_eclass[idx] {
                let ec = eg.find(ec_raw);
                match *inst {
                    MirInst::BinOp { op, dst, lhs, rhs } => {
                        let lhs_p = resolve_copy(lhs, &copy_alias);
                        let rhs_p = resolve_copy(rhs, &copy_alias);
                        let l_ec = live_ec.get(&lhs_p).copied().map(|e| eg.find(e));
                        let r_ec = live_ec.get(&rhs_p).copied().map(|e| eg.find(e));
                        let c_l = l_ec.and_then(|e| eg.const_of(e));
                        let c_r = r_ec.and_then(|e| eg.const_of(e));

                        // Priority 1: Constant result discovered by e-graph!
                        if let Some(val) = eg.const_of(ec) {
                            let rule = if l_ec.is_some() && l_ec == r_ec && op == MirBinOp::Bxor {
                                SuperoptRewriteRule::AlgXorSelf
                            } else if l_ec.is_some() && l_ec == r_ec && op == MirBinOp::Sub {
                                SuperoptRewriteRule::AlgSubSelf
                            } else if op == MirBinOp::Band && (c_l == Some(0) || c_r == Some(0)) {
                                SuperoptRewriteRule::AlgAndZero
                            } else if op == MirBinOp::Mul && (c_l == Some(0) || c_r == Some(0)) {
                                SuperoptRewriteRule::AlgMulZero
                            } else if op == MirBinOp::Urem && c_r == Some(1) {
                                SuperoptRewriteRule::AlgUremOne
                            } else {
                                SuperoptRewriteRule::AlgConstFold { value: val }
                            };
                            emitted_replacement = Some((
                                vec![MirInst::Const { dst, imm: val }],
                                rule,
                                Some(ec.0),
                            ));
                        }
                        // Priority 2: Algebraic identity collapsing to an already-live vreg!
                        else if let Some(src_v) = find_live_vreg_for(ec, &mut eg, &live_ec, Some(lhs_p))
                        {
                            let rule = if op == MirBinOp::Add && (c_l == Some(0) || c_r == Some(0)) {
                                SuperoptRewriteRule::AlgAddZero
                            } else if op == MirBinOp::Sub && c_r == Some(0) {
                                SuperoptRewriteRule::AlgSubZero
                            } else if op == MirBinOp::Bor && (c_l == Some(0) || c_r == Some(0)) {
                                SuperoptRewriteRule::AlgOrZero
                            } else if op == MirBinOp::Bxor && (c_l == Some(0) || c_r == Some(0)) {
                                SuperoptRewriteRule::AlgXorZero
                            } else if op == MirBinOp::Band
                                && (c_l == Some(u64::MAX) || c_r == Some(u64::MAX))
                            {
                                SuperoptRewriteRule::AlgAndAllOnes
                            } else if op == MirBinOp::Band && l_ec == r_ec {
                                SuperoptRewriteRule::AlgAndSelf
                            } else if op == MirBinOp::Bor && l_ec == r_ec {
                                SuperoptRewriteRule::AlgOrSelf
                            } else if op == MirBinOp::Mul && (c_l == Some(1) || c_r == Some(1)) {
                                SuperoptRewriteRule::AlgMulOne
                            } else if op == MirBinOp::Udiv && c_r == Some(1) {
                                SuperoptRewriteRule::AlgUdivOne
                            } else if matches!(op, MirBinOp::Shl | MirBinOp::Shr | MirBinOp::Rol)
                                && c_r.is_some_and(|v| (v & 63) == 0)
                            {
                                SuperoptRewriteRule::AlgShiftZero
                            } else if op == MirBinOp::Sub && c_l == Some(0) {
                                SuperoptRewriteRule::AlgDoubleNeg
                            } else if op == MirBinOp::Bxor
                                && (c_l == Some(u64::MAX) || c_r == Some(u64::MAX))
                            {
                                SuperoptRewriteRule::AlgDoubleBitNot
                            } else {
                                SuperoptRewriteRule::CopyPropagation
                            };
                            let rep_inst = if src_v == dst {
                                MirInst::Nop
                            } else {
                                MirInst::Copy { dst, src: src_v }
                            };
                            emitted_replacement = Some((vec![rep_inst], rule, Some(ec.0)));
                        }
                        // Priority 3: Strength reduction (`mul pow2 -> shl`, `udiv pow2 -> shr`, `urem pow2 -> band`)!
                        else if op == MirBinOp::Mul {
                            let pow2_pair = if let Some(v) = c_r.filter(|&c| c >= 2 && c.is_power_of_two()) {
                                Some((lhs_p, v.trailing_zeros() as u8))
                            } else if let Some(v) = c_l.filter(|&c| c >= 2 && c.is_power_of_two()) {
                                Some((rhs_p, v.trailing_zeros() as u8))
                            } else {
                                None
                            };
                            if let Some((var_v, sh)) = pow2_pair {
                                let sh_vreg = alloc_fresh_vreg(func)?;
                                emitted_replacement = Some((
                                    vec![
                                        MirInst::Const {
                                            dst: sh_vreg,
                                            imm: u64::from(sh),
                                        },
                                        MirInst::BinOp {
                                            op: MirBinOp::Shl,
                                            dst,
                                            lhs: var_v,
                                            rhs: sh_vreg,
                                        },
                                    ],
                                    SuperoptRewriteRule::StrengthReduceMulPow2 { shift: sh },
                                    Some(ec.0),
                                ));
                            }
                        } else if op == MirBinOp::Udiv {
                            if let Some(v) = c_r.filter(|&c| c >= 2 && c.is_power_of_two()) {
                                let sh = v.trailing_zeros() as u8;
                                let sh_vreg = alloc_fresh_vreg(func)?;
                                emitted_replacement = Some((
                                    vec![
                                        MirInst::Const {
                                            dst: sh_vreg,
                                            imm: u64::from(sh),
                                        },
                                        MirInst::BinOp {
                                            op: MirBinOp::Shr,
                                            dst,
                                            lhs: lhs_p,
                                            rhs: sh_vreg,
                                        },
                                    ],
                                    SuperoptRewriteRule::StrengthReduceUdivPow2 { shift: sh },
                                    Some(ec.0),
                                ));
                            }
                        } else if op == MirBinOp::Urem {
                            if let Some(v) = c_r.filter(|&c| c >= 2 && c.is_power_of_two()) {
                                let mask = v - 1;
                                let mask_vreg = alloc_fresh_vreg(func)?;
                                emitted_replacement = Some((
                                    vec![
                                        MirInst::Const {
                                            dst: mask_vreg,
                                            imm: mask,
                                        },
                                        MirInst::BinOp {
                                            op: MirBinOp::Band,
                                            dst,
                                            lhs: lhs_p,
                                            rhs: mask_vreg,
                                        },
                                    ],
                                    SuperoptRewriteRule::StrengthReduceUremPow2 { mask },
                                    Some(ec.0),
                                ));
                            }
                        }
                    }
                    MirInst::UnaryOp { op, dst, src } => {
                        let src_p = resolve_copy(src, &copy_alias);
                        if let Some(val) = eg.const_of(ec) {
                            emitted_replacement = Some((
                                vec![MirInst::Const { dst, imm: val }],
                                SuperoptRewriteRule::AlgConstFold { value: val },
                                Some(ec.0),
                            ));
                        } else if let Some(live_src) =
                            find_live_vreg_for(ec, &mut eg, &live_ec, Some(src_p))
                        {
                            let rule = match op {
                                MirUnaryOp::Neg => SuperoptRewriteRule::AlgDoubleNeg,
                                MirUnaryOp::BitNot => SuperoptRewriteRule::AlgDoubleBitNot,
                                MirUnaryOp::Bswap64 => SuperoptRewriteRule::AlgDoubleBswap64,
                                MirUnaryOp::Bswap32 => SuperoptRewriteRule::CopyPropagation,
                            };
                            let rep_inst = if live_src == dst {
                                MirInst::Nop
                            } else {
                                MirInst::Copy { dst, src: live_src }
                            };
                            emitted_replacement = Some((vec![rep_inst], rule, Some(ec.0)));
                        }
                    }
                    MirInst::Copy { dst, src } => {
                        let root_src = resolve_copy(src, &copy_alias);
                        if let Some(val) = eg.const_of(ec) {
                            emitted_replacement = Some((
                                vec![MirInst::Const { dst, imm: val }],
                                SuperoptRewriteRule::AlgConstFold { value: val },
                                Some(ec.0),
                            ));
                        } else if root_src == dst {
                            emitted_replacement = Some((
                                vec![MirInst::Nop],
                                SuperoptRewriteRule::CopyPropagation,
                                Some(ec.0),
                            ));
                        } else if root_src != src {
                            emitted_replacement = Some((
                                vec![MirInst::Copy { dst, src: root_src }],
                                SuperoptRewriteRule::CopyPropagation,
                                Some(ec.0),
                            ));
                        }
                    }
                    MirInst::Nop
                    | MirInst::Const { .. }
                    | MirInst::Load { .. }
                    | MirInst::Store { .. }
                    | MirInst::BoundsCheck { .. }
                    | MirInst::Call { .. } => {}
                }
            }

            // Emit either the rewritten sequence or the copy-propagated original instruction.
            let final_seq: Vec<MirInst> = if let Some((rep_seq, rule, ec_id)) = emitted_replacement {
                let after_summary = rep_seq
                    .iter()
                    .map(summarize_inst)
                    .collect::<Vec<_>>()
                    .join("; ");
                push_step(
                    steps,
                    SuperoptRewriteStep {
                        block: bid,
                        inst_index: idx as u32,
                        rule,
                        dst_vreg: inst.def(),
                        eclass_id: ec_id,
                        before_summary,
                        after_summary,
                    },
                );
                rep_seq
            } else {
                // Propagate copy aliases into uses of unmodified instructions.
                let propagated = match inst.clone() {
                    MirInst::BinOp { op, dst, lhs, rhs } => {
                        let l2 = resolve_copy(lhs, &copy_alias);
                        let r2 = resolve_copy(rhs, &copy_alias);
                        MirInst::BinOp {
                            op,
                            dst,
                            lhs: l2,
                            rhs: r2,
                        }
                    }
                    MirInst::UnaryOp { op, dst, src } => MirInst::UnaryOp {
                        op,
                        dst,
                        src: resolve_copy(src, &copy_alias),
                    },
                    MirInst::Load {
                        region,
                        width,
                        endian,
                        dst,
                        base,
                        idx,
                    } => MirInst::Load {
                        region,
                        width,
                        endian,
                        dst,
                        base: resolve_copy(base, &copy_alias),
                        idx: resolve_copy(idx, &copy_alias),
                    },
                    MirInst::Store {
                        region,
                        width,
                        endian,
                        base,
                        idx,
                        val,
                    } => MirInst::Store {
                        region,
                        width,
                        endian,
                        base: resolve_copy(base, &copy_alias),
                        idx: resolve_copy(idx, &copy_alias),
                        val: resolve_copy(val, &copy_alias),
                    },
                    MirInst::BoundsCheck {
                        value,
                        limit,
                        inclusive,
                        site_id,
                    } => MirInst::BoundsCheck {
                        value: resolve_copy(value, &copy_alias),
                        limit: resolve_copy(limit, &copy_alias),
                        inclusive,
                        site_id,
                    },
                    MirInst::Call {
                        dst,
                        callee_idx,
                        callee_hash,
                        is_store_world,
                        args,
                    } => MirInst::Call {
                        dst,
                        callee_idx,
                        callee_hash,
                        is_store_world,
                        args: args
                            .into_iter()
                            .map(|a| resolve_copy(a, &copy_alias))
                            .collect(),
                    },
                    other => other,
                };
                if propagated != *inst {
                    push_step(
                        steps,
                        SuperoptRewriteStep {
                            block: bid,
                            inst_index: idx as u32,
                            rule: SuperoptRewriteRule::CopyPropagation,
                            dst_vreg: inst.def(),
                            eclass_id: inst_eclass[idx].map(|e| eg.find(e).0),
                            before_summary,
                            after_summary: summarize_inst(&propagated),
                        },
                    );
                }
                vec![propagated]
            };

            // Update live eclass and copy-alias state for every written dst.
            if let Some(d) = inst.def() {
                // Invalidate any alias pointing to or from `d`.
                copy_alias.remove(&d);
                let stale_keys: Vec<VReg> = copy_alias
                    .iter()
                    .filter_map(|(&k, &v)| if v == d { Some(k) } else { None })
                    .collect();
                for k in stale_keys {
                    copy_alias.remove(&k);
                }
                if let Some(ec_raw) = inst_eclass[idx] {
                    live_ec.insert(d, eg.find(ec_raw));
                } else {
                    live_ec.remove(&d);
                }
                if let [MirInst::Copy { dst, src }] = final_seq.as_slice() {
                    if dst != src {
                        copy_alias.insert(*dst, *src);
                    }
                }
            }
            new_insts.extend(final_seq);
        }

        // Propagate block-end copy aliases into the block's terminator uses.
        let resolve_term = |v: VReg| -> VReg {
            let mut cur = v;
            let mut guard = 0usize;
            while let Some(&next) = copy_alias.get(&cur) {
                if next == cur || guard > 32 {
                    break;
                }
                cur = next;
                guard += 1;
            }
            cur
        };
        match &mut func.blocks[bid.index()].terminator {
            MirTerminator::Jump(edge) => {
                for a in &mut edge.args {
                    *a = resolve_term(*a);
                }
            }
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => {
                *cond = resolve_term(*cond);
                for a in &mut then_edge.args {
                    *a = resolve_term(*a);
                }
                for a in &mut else_edge.args {
                    *a = resolve_term(*a);
                }
            }
            MirTerminator::Return { value } => {
                let v2 = resolve_term(*value);
                if v2 != *value {
                    *value = v2;
                    // Keep `ret_vreg` synchronized when there is a single return site.
                    if func
                        .blocks
                        .iter()
                        .filter(|b| matches!(b.terminator, MirTerminator::Return { .. }))
                        .count()
                        == 1
                    {
                        func.ret_vreg = v2;
                    }
                }
            }
            MirTerminator::Trap { code: _ } => {}
        }

        func.blocks[bid.index()].insts = new_insts;
    }

    Ok((total_iters, peak_nodes, peak_classes))
}

/// Eliminate pure side-effect-free instructions whose destination is provably dead immediately
/// after the instruction (verified by exact backward liveness analysis).
fn run_dead_pure_elim(func: &mut MirFunc, steps: &mut Vec<SuperoptRewriteStep>) {
    let mut changed = true;
    let mut rounds = 0usize;
    while changed && rounds < 4 {
        changed = false;
        rounds += 1;
        let liveness = analyze_liveness(func);
        for blk_idx in 0..func.blocks.len() {
            let bid = func.blocks[blk_idx].id;
            let Some(mut live) = liveness.live_out.get(&bid).cloned() else {
                continue;
            };
            let mut term_uses = Vec::new();
            func.blocks[blk_idx].terminator.uses(&mut term_uses);
            for u in term_uses {
                live.insert(u);
            }
            let inst_len = func.blocks[blk_idx].insts.len();
            for inst_idx in (0..inst_len).rev() {
                let inst = func.blocks[blk_idx].insts[inst_idx].clone();
                let is_pure_eliminable = match &inst {
                    MirInst::Const { .. }
                    | MirInst::Copy { .. }
                    | MirInst::UnaryOp { .. } => true,
                    MirInst::BinOp { op, .. } => op.is_total_pure(),
                    MirInst::Nop
                    | MirInst::Load { .. }
                    | MirInst::Store { .. }
                    | MirInst::BoundsCheck { .. }
                    | MirInst::Call { .. } => false,
                };
                if is_pure_eliminable {
                    if let Some(d) = inst.def() {
                        if !live.contains(&d) {
                            let before_summary = summarize_inst(&inst);
                            func.blocks[blk_idx].insts[inst_idx] = MirInst::Nop;
                            changed = true;
                            push_step(
                                steps,
                                SuperoptRewriteStep {
                                    block: bid,
                                    inst_index: inst_idx as u32,
                                    rule: SuperoptRewriteRule::DeadPureInstElim,
                                    dst_vreg: Some(d),
                                    eclass_id: None,
                                    before_summary,
                                    after_summary: "nop".to_string(),
                                },
                            );
                            continue;
                        }
                    }
                }
                if let Some(d) = inst.def() {
                    live.remove(&d);
                }
                let mut uses = Vec::new();
                inst.uses(&mut uses);
                for u in uses {
                    live.insert(u);
                }
            }
        }
    }
}

/// Run the full deterministic MIR superoptimizer (`facts` -> `LICM` -> bounded `MirEGraph`
/// equality saturation + strength reduction + copy propagation -> `DCE`) and emit a self-checked
/// data-only [`SuperoptRewriteWitness`].
pub fn superoptimize_mir(
    func: &MirFunc,
    facts_env: Option<&FactEnvironment>,
) -> Result<(MirFunc, SuperoptRewriteWitness), SharedRaError> {
    func.validate()?;
    let pre_mir_blake3 = compute_mir_blake3(func);
    let pre_active_insts = func.active_inst_count();

    let mut mir = func.clone();
    let mut steps: Vec<SuperoptRewriteStep> = Vec::new();

    // Stage 1: Guard-dominated fact elision (dead branches & redundant bounds checks).
    let elision_report = match facts_env {
        Some(env) => {
            let rep = apply_fact_elisions(&mut mir, env)?;
            for w in &rep.witnesses {
                let rule = match w.kind {
                    ElisionKind::RedundantBoundsCheck => {
                        SuperoptRewriteRule::FactBoundsCheckElision {
                            site_id: w.inst_index,
                            justifying_guard_block: w.justifying_guard_block,
                        }
                    }
                    ElisionKind::DeadBranchAlwaysTrue => {
                        SuperoptRewriteRule::FactDeadBranchElision {
                            taken_branch: true,
                            justifying_guard_block: w.justifying_guard_block,
                        }
                    }
                    ElisionKind::DeadBranchAlwaysFalse => {
                        SuperoptRewriteRule::FactDeadBranchElision {
                            taken_branch: false,
                            justifying_guard_block: w.justifying_guard_block,
                        }
                    }
                };
                push_step(
                    &mut steps,
                    SuperoptRewriteStep {
                        block: w.block,
                        inst_index: w.inst_index,
                        rule,
                        dst_vreg: Some(w.subject_vreg),
                        eclass_id: None,
                        before_summary: format!("fact_site({:?})", w.kind),
                        after_summary: "elided".to_string(),
                    },
                );
            }
            rep
        }
        None => ElisionReport::empty(),
    };

    // Stage 2: Pure Loop-Invariant Code Motion (LICM).
    run_licm(&mut mir, &mut steps);

    // Stage 3: Bounded deterministic E-Graph equality saturation + strength reduction + copy prop.
    let (egraph_iterations, egraph_nodes_peak, egraph_classes_peak) =
        run_egraph_block_superopt(&mut mir, &mut steps)?;

    // Stage 4: Liveness-verified dead pure instruction elimination.
    run_dead_pure_elim(&mut mir, &mut steps);

    mir.validate()?;
    let post_mir_blake3 = compute_mir_blake3(&mir);
    let post_active_insts = mir.active_inst_count();

    let mut witness = SuperoptRewriteWitness {
        schema: SUPEROPT_WITNESS_SCHEMA,
        trust_role: "untrusted_compiler_data_only",
        execution_admitted: false,
        pre_mir_blake3,
        post_mir_blake3,
        egraph_iterations,
        egraph_nodes_peak,
        egraph_classes_peak,
        pre_active_insts,
        post_active_insts,
        steps,
        elision_report,
        witness_blake3: String::new(),
    };
    witness.witness_blake3 = compute_superopt_witness_blake3(&witness);
    verify_superopt_witness_integrity(func, &mir, &witness)?;

    Ok((mir, witness))
}
