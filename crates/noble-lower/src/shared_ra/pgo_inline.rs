//! Deterministic Wave-Ordered PGO-Guided Inlining (`D8`).
//!
//! Adapted from Rattle's `passes/optimize/src/heuristics/{plan,readings,advisor,frame}.rt`
//! strictly inside untrusted `crates/noble-lower/src/shared_ra/`:
//! - Explicit [`InlineProfile`] with mandatory canonical BLAKE3-256 digest (`profile_blake3`)
//!   pinned into untrusted [`PgoInlineBuildMetadata`].
//! - Default unprofiled builds (`profile: None`) are **100% byte-for-byte deterministic**
//!   (using `BTreeMap`/`BTreeSet` exclusively — ZERO `HashMap`, ZERO `Deserialize`, ZERO `#[allow]`).
//! - Deterministic bottom-up wave ordering via Tarjan SCC condensation (refusing recursive cycles).
//! - Bounded argument-specialized cost trials ([`MOST_TRIALS`] = `8` per callee) that partially
//!   evaluate known constant arguments & fold dead branches before spending inlining budget.
//! - Strict `<= 32 KiB` frame cap ([`MAX_INLINE_FRAME_BYTES`]) and `<= 32 KiB` size cap
//!   ([`MAX_INLINE_SIZE_BYTES`]); consumer verifies final bytes against the original uninlined
//!   `.nssa` (`original_uninlined_ssa_blake3`, Inv #1).

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;

use super::facts::ElisionReport;
use super::kit::{LoweredMachineCode, TargetBackendKit};
use super::liveness::analyze_liveness;
use super::mir::{
    BlockArgEdge, BlockId, MirBlock, MirFunc, MirInst, MirLoopMeta, MirTerminator, VReg,
    MAX_MIR_BLOCKS, MAX_MIR_VREGS,
};
use super::regalloc::{allocate_registers, RegAllocPolicy};
use super::spill::{MAX_SHARED_RA_FRAME_BYTES, SPILL_SLOT_BYTES};
use super::superopt::compute_mir_blake3;
use super::SharedRaError;

/// Maximum argument-specialized cost trials cached per callee (matches Rattle `readings.rt`).
pub const MOST_TRIALS: usize = 8;

/// Strict maximum stack frame footprint permitted after inlining (`32 KiB`, matches Inv #17).
pub const MAX_INLINE_FRAME_BYTES: usize = MAX_SHARED_RA_FRAME_BYTES;

/// Strict maximum estimated code/MIR size permitted after inlining (`32 KiB`).
pub const MAX_INLINE_SIZE_BYTES: usize = 32_768;

/// Maximum bottom-up inlining wave depth.
pub const MAX_INLINING_WAVES: u32 = 16;

/// Conservative estimated machine bytes per active MIR instruction for size-cap gating.
pub const BYTES_PER_MIR_INST: usize = 16;

/// Canonical BLAKE3 domain separator for [`InlineProfile`] digests.
pub const INLINE_PROFILE_DOMAIN: &str = "noble-pgo-inline-profile/v1";

/// Stable error code for a tampered or mismatched [`InlineProfile`] BLAKE3-256 digest.
pub const E_LOWRA_PGO_PROFILE_DIGEST_MISMATCH: &str = "E_LOWRA_PGO_PROFILE_DIGEST_MISMATCH";

/// Stable error code for an invalid [`InlineBudget`] exceeding the `32 KiB` hard cap.
pub const E_LOWRA_PGO_BUDGET_CAP_EXCEEDED: &str = "E_LOWRA_PGO_BUDGET_CAP_EXCEEDED";

/// One observed profile reading for a specific call site `(caller, callee, site_ordinal)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CallSiteProfile {
    pub caller: String,
    pub callee: String,
    pub site_ordinal: u32,
    pub call_count: u64,
    pub is_in_loop: bool,
}

/// Explicit, canonical, BLAKE3-256-pinned PGO profile for wave-ordered inlining (`D8`).
///
/// Strictly untrusted input metadata (`ZERO Deserialize` derive; constructed & validated explicitly).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InlineProfile {
    pub profile_version: u32,
    pub hot_call_threshold: u64,
    pub cold_call_threshold: u64,
    /// Canonical sorted map `(caller, callee, site_ordinal) -> (call_count, is_in_loop)`.
    pub site_counts: BTreeMap<(String, String, u32), (u64, bool)>,
    /// Mandatory canonical 64-hex BLAKE3-256 digest over all profile fields.
    pub profile_blake3: String,
}

impl InlineProfile {
    /// Construct a validated, canonical [`InlineProfile`] and compute its pinned BLAKE3-256 digest.
    pub fn new(
        hot_call_threshold: u64,
        cold_call_threshold: u64,
        entries: &[CallSiteProfile],
    ) -> Result<Self, SharedRaError> {
        if cold_call_threshold > hot_call_threshold {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "InlineProfile cold_call_threshold ({cold_call_threshold}) > hot_call_threshold ({hot_call_threshold})"
                ),
            });
        }
        let mut site_counts: BTreeMap<(String, String, u32), (u64, bool)> = BTreeMap::new();
        for e in entries {
            let key = (e.caller.clone(), e.callee.clone(), e.site_ordinal);
            site_counts
                .entry(key)
                .and_modify(|(cnt, in_loop)| {
                    *cnt = cnt.saturating_add(e.call_count);
                    *in_loop |= e.is_in_loop;
                })
                .or_insert((e.call_count, e.is_in_loop));
        }
        let profile_version = 1u32;
        let profile_blake3 = compute_inline_profile_blake3(
            profile_version,
            hot_call_threshold,
            cold_call_threshold,
            &site_counts,
        );
        Ok(Self {
            profile_version,
            hot_call_threshold,
            cold_call_threshold,
            site_counts,
            profile_blake3,
        })
    }

    /// Recompute the canonical BLAKE3-256 digest and fail closed on any mismatch or tampering.
    pub fn verify_digest(&self) -> Result<(), SharedRaError> {
        if self.cold_call_threshold > self.hot_call_threshold {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "{E_LOWRA_PGO_PROFILE_DIGEST_MISMATCH}: cold_call_threshold > hot_call_threshold"
                ),
            });
        }
        let expected = compute_inline_profile_blake3(
            self.profile_version,
            self.hot_call_threshold,
            self.cold_call_threshold,
            &self.site_counts,
        );
        if self.profile_blake3 != expected {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "{E_LOWRA_PGO_PROFILE_DIGEST_MISMATCH}: profile_blake3 `{}` != expected `{expected}`",
                    self.profile_blake3
                ),
            });
        }
        Ok(())
    }

    /// Look up the profiled call count for `(caller, callee, site_ordinal)`.
    pub fn site_count(&self, caller: &str, callee: &str, site_ordinal: u32) -> Option<(u64, bool)> {
        self.site_counts
            .get(&(caller.to_string(), callee.to_string(), site_ordinal))
            .copied()
    }
}

/// Compute the deterministic domain-separated BLAKE3-256 digest of an [`InlineProfile`].
pub fn compute_inline_profile_blake3(
    profile_version: u32,
    hot_call_threshold: u64,
    cold_call_threshold: u64,
    site_counts: &BTreeMap<(String, String, u32), (u64, bool)>,
) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(INLINE_PROFILE_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(&profile_version.to_le_bytes());
    hasher.update(&hot_call_threshold.to_le_bytes());
    hasher.update(&cold_call_threshold.to_le_bytes());
    hasher.update(&(site_counts.len() as u64).to_le_bytes());
    for ((caller, callee, site_ord), &(count, in_loop)) in site_counts {
        hasher.update(&(caller.len() as u64).to_le_bytes());
        hasher.update(caller.as_bytes());
        hasher.update(&(callee.len() as u64).to_le_bytes());
        hasher.update(callee.as_bytes());
        hasher.update(&site_ord.to_le_bytes());
        hasher.update(&count.to_le_bytes());
        hasher.update(&[u8::from(in_loop)]);
    }
    hasher.finalize().to_hex().to_string()
}

/// Strict inlining budget & size/frame caps (`<= 32 KiB`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct InlineBudget {
    /// Strict maximum stack frame footprint (`<= MAX_INLINE_FRAME_BYTES = 32_768`).
    pub max_frame_bytes: usize,
    /// Strict maximum estimated caller code size (`<= MAX_INLINE_SIZE_BYTES = 32_768`).
    pub max_size_bytes: usize,
    /// Default specialized instruction-cost ceiling for unprofiled or neutral call sites.
    pub default_cost_limit: u32,
    /// Elevated specialized instruction-cost ceiling for PGO-hot or loop-nested call sites.
    pub hot_cost_limit: u32,
    /// Maximum number of call sites inlined into a single caller function.
    pub max_inlines_per_caller: usize,
}

impl InlineBudget {
    /// Conservative deterministic default budget respecting the `32 KiB` caps.
    pub const fn default_capped() -> Self {
        Self {
            max_frame_bytes: MAX_INLINE_FRAME_BYTES,
            max_size_bytes: MAX_INLINE_SIZE_BYTES,
            default_cost_limit: 48,
            hot_cost_limit: 192,
            max_inlines_per_caller: 32,
        }
    }

    /// Validate that budget ceilings strictly obey the `32 KiB` hard frame and size limits.
    pub fn validate(&self) -> Result<(), SharedRaError> {
        if self.max_frame_bytes > MAX_INLINE_FRAME_BYTES {
            return Err(SharedRaError::FrameTooLarge {
                frame_bytes: self.max_frame_bytes,
                max_bytes: MAX_INLINE_FRAME_BYTES,
            });
        }
        if self.max_size_bytes > MAX_INLINE_SIZE_BYTES {
            return Err(SharedRaError::InvalidMir {
                detail: format!(
                    "{E_LOWRA_PGO_BUDGET_CAP_EXCEEDED}: max_size_bytes ({}) > {MAX_INLINE_SIZE_BYTES}",
                    self.max_size_bytes
                ),
            });
        }
        Ok(())
    }
}

/// Abstract knowledge about one call-site argument used for argument-specialized cost trials
/// (adapted from Rattle `heuristics/told.rt`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ArgKnowledge {
    Unknown,
    KnownConst { value: u64 },
    KnownNonZero,
}

/// Result of one bounded argument-specialized cost trial on a callee [`MirFunc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SpecializedTrialResult {
    pub raw_inst_count: u32,
    pub specialized_inst_count: u32,
    pub folded_ops: u32,
    pub eliminated_branches: u32,
    pub estimated_size_bytes: usize,
    pub estimated_frame_bytes: usize,
}

/// Evaluate a callee's specialized instruction cost, code size, and stack-frame estimate given
/// caller-known argument values (`ArgKnowledge`), propagating constants through straight-line
/// ops and pruning constant-folded branches.
pub fn evaluate_specialized_callee_trial(
    callee: &MirFunc,
    args: &[ArgKnowledge],
) -> SpecializedTrialResult {
    let mut env: BTreeMap<VReg, ArgKnowledge> = BTreeMap::new();
    for (idx, &v) in callee.entry_vregs.iter().enumerate() {
        let k = args.get(idx).copied().unwrap_or(ArgKnowledge::Unknown);
        env.insert(v, k);
    }

    let rpo = callee.reachable_rpo();
    let mut reachable_specialized: BTreeSet<BlockId> = BTreeSet::new();
    let mut worklist: Vec<BlockId> = vec![BlockId::ENTRY];
    reachable_specialized.insert(BlockId::ENTRY);

    // Track per-block known constants along a single deterministic RPO pass (safe over-approx:
    // kill any vreg redefined inside a loop or join block).
    let mut def_counts: BTreeMap<VReg, usize> = BTreeMap::new();
    for &bid in &rpo {
        let blk = &callee.blocks[bid.index()];
        for &p in &blk.params {
            *def_counts.entry(p).or_insert(0) += 1;
        }
        for inst in &blk.insts {
            if let Some(d) = inst.def() {
                *def_counts.entry(d).or_insert(0) += 1;
            }
        }
    }

    let mut raw_inst_count = 0u32;
    let mut specialized_inst_count = 0u32;
    let mut folded_ops = 0u32;
    let mut eliminated_branches = 0u32;

    for &bid in &rpo {
        let blk = &callee.blocks[bid.index()];
        for inst in &blk.insts {
            if !matches!(inst, MirInst::Nop) {
                raw_inst_count = raw_inst_count.saturating_add(1);
            }
        }
    }

    // BFS/RPO reachability using constant-folded branch conditions.
    let mut visited: BTreeSet<BlockId> = BTreeSet::new();
    while let Some(bid) = worklist.pop() {
        if !visited.insert(bid) {
            continue;
        }
        let blk = &callee.blocks[bid.index()];
        let in_loop = blk.loop_depth > 0;
        for inst in &blk.insts {
            match *inst {
                MirInst::Nop => {}
                MirInst::Const { dst, imm } => {
                    if !in_loop && def_counts.get(&dst).copied().unwrap_or(0) == 1 {
                        env.insert(dst, ArgKnowledge::KnownConst { value: imm });
                        folded_ops = folded_ops.saturating_add(1);
                    } else {
                        env.insert(dst, ArgKnowledge::Unknown);
                        specialized_inst_count = specialized_inst_count.saturating_add(1);
                    }
                }
                MirInst::Copy { dst, src } => {
                    let k = env.get(&src).copied().unwrap_or(ArgKnowledge::Unknown);
                    if !in_loop && def_counts.get(&dst).copied().unwrap_or(0) == 1 {
                        env.insert(dst, k);
                        if !matches!(k, ArgKnowledge::Unknown) {
                            folded_ops = folded_ops.saturating_add(1);
                        } else {
                            specialized_inst_count = specialized_inst_count.saturating_add(1);
                        }
                    } else {
                        env.insert(dst, ArgKnowledge::Unknown);
                        specialized_inst_count = specialized_inst_count.saturating_add(1);
                    }
                }
                MirInst::UnaryOp { op, dst, src } => {
                    if !in_loop
                        && def_counts.get(&dst).copied().unwrap_or(0) == 1
                        && matches!(env.get(&src), Some(ArgKnowledge::KnownConst { .. }))
                    {
                        if let Some(ArgKnowledge::KnownConst { value }) = env.get(&src).copied() {
                            env.insert(
                                dst,
                                ArgKnowledge::KnownConst {
                                    value: op.eval(value),
                                },
                            );
                            folded_ops = folded_ops.saturating_add(1);
                            continue;
                        }
                    }
                    env.insert(dst, ArgKnowledge::Unknown);
                    specialized_inst_count = specialized_inst_count.saturating_add(1);
                }
                MirInst::BinOp { op, dst, lhs, rhs } => {
                    if !in_loop && def_counts.get(&dst).copied().unwrap_or(0) == 1 {
                        if let (
                            Some(ArgKnowledge::KnownConst { value: lv }),
                            Some(ArgKnowledge::KnownConst { value: rv }),
                        ) = (env.get(&lhs).copied(), env.get(&rhs).copied())
                        {
                            if op.is_total_pure() || rv != 0 {
                                env.insert(
                                    dst,
                                    ArgKnowledge::KnownConst {
                                        value: op.eval(lv, rv),
                                    },
                                );
                                folded_ops = folded_ops.saturating_add(1);
                                continue;
                            }
                        }
                    }
                    env.insert(dst, ArgKnowledge::Unknown);
                    specialized_inst_count = specialized_inst_count.saturating_add(1);
                }
                MirInst::Load { dst, .. } => {
                    env.insert(dst, ArgKnowledge::Unknown);
                    // Memory ops count slightly heavier than scalar ALU.
                    specialized_inst_count = specialized_inst_count.saturating_add(2);
                }
                MirInst::Store { .. } => {
                    specialized_inst_count = specialized_inst_count.saturating_add(2);
                }
                MirInst::BoundsCheck { .. } => {
                    specialized_inst_count = specialized_inst_count.saturating_add(2);
                }
                MirInst::Call { dst, .. } => {
                    env.insert(dst, ArgKnowledge::Unknown);
                    specialized_inst_count = specialized_inst_count.saturating_add(4);
                }
            }
        }

        match &blk.terminator {
            MirTerminator::Jump(edge) => {
                if reachable_specialized.insert(edge.target) {
                    worklist.push(edge.target);
                }
            }
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => match env.get(cond).copied() {
                Some(ArgKnowledge::KnownConst { value: 0 }) => {
                    eliminated_branches = eliminated_branches.saturating_add(1);
                    if reachable_specialized.insert(else_edge.target) {
                        worklist.push(else_edge.target);
                    }
                }
                Some(ArgKnowledge::KnownConst { value: _ }) | Some(ArgKnowledge::KnownNonZero) => {
                    eliminated_branches = eliminated_branches.saturating_add(1);
                    if reachable_specialized.insert(then_edge.target) {
                        worklist.push(then_edge.target);
                    }
                }
                _ => {
                    specialized_inst_count = specialized_inst_count.saturating_add(1);
                    if reachable_specialized.insert(else_edge.target) {
                        worklist.push(else_edge.target);
                    }
                    if reachable_specialized.insert(then_edge.target) {
                        worklist.push(then_edge.target);
                    }
                }
            },
            MirTerminator::Return { .. } | MirTerminator::Trap { .. } => {}
        }
    }

    let estimated_size_bytes = (specialized_inst_count as usize)
        .saturating_mul(BYTES_PER_MIR_INST)
        .max(BYTES_PER_MIR_INST);
    // Conservative spill-frame estimate from vreg count beyond 9 architectural scalar GPRs.
    let excess_vregs = (callee.num_vregs as usize).saturating_sub(9);
    let estimated_frame_bytes = excess_vregs
        .saturating_mul(SPILL_SLOT_BYTES)
        .div_ceil(16)
        .saturating_mul(16);

    SpecializedTrialResult {
        raw_inst_count,
        specialized_inst_count,
        folded_ops,
        eliminated_branches,
        estimated_size_bytes,
        estimated_frame_bytes,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CachedTrial {
    arguments: Vec<ArgKnowledge>,
    result: SpecializedTrialResult,
}

/// Deterministic bounded cache of argument-specialized cost trials per callee
/// (adapted from Rattle `heuristics/readings.rt`, strictly capped at [`MOST_TRIALS`] = `8`).
#[derive(Clone, Debug, Default)]
pub struct ReadingsCache {
    trials: BTreeMap<String, Vec<CachedTrial>>,
    pub total_evaluations: usize,
    pub cache_hits: usize,
    pub evictions: usize,
}

impl ReadingsCache {
    pub fn new() -> Self {
        Self::default()
    }

    /// Evaluate or fetch the cached argument-specialized cost trial for `callee`, enforcing
    /// a strict cap of [`MOST_TRIALS`] (`8`) cached trials per callee (FIFO eviction).
    pub fn trial_for(
        &mut self,
        callee_name: &str,
        callee: &MirFunc,
        arguments: &[ArgKnowledge],
    ) -> SpecializedTrialResult {
        let entry = self.trials.entry(callee_name.to_string()).or_default();
        if let Some(hit) = entry.iter().find(|t| t.arguments.as_slice() == arguments) {
            self.cache_hits = self.cache_hits.saturating_add(1);
            return hit.result;
        }
        let result = evaluate_specialized_callee_trial(callee, arguments);
        self.total_evaluations = self.total_evaluations.saturating_add(1);
        if entry.len() >= MOST_TRIALS {
            entry.remove(0);
            self.evictions = self.evictions.saturating_add(1);
        }
        entry.push(CachedTrial {
            arguments: arguments.to_vec(),
            result,
        });
        result
    }

    /// Return the number of cached trials currently stored for `callee_name` (always `<= MOST_TRIALS`).
    pub fn cached_count(&self, callee_name: &str) -> usize {
        self.trials.get(callee_name).map_or(0, Vec::len)
    }
}

/// One node in the deterministic bottom-up inlining wave schedule (adapted from Rattle `plan.rt`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InlineWaveEntry {
    pub fn_name: String,
    pub wave: u32,
    pub is_on_cycle: bool,
    pub callees: Vec<String>,
}

/// Compute a deterministic bottom-up wave ordering over `module_funcs` using Tarjan SCC
/// detection over sorted `BTreeMap` indices:
/// - Leaf functions have `wave = 0`.
/// - Every non-recursive caller has `wave = 1 + max(callee.wave)` (clamped to `MAX_INLINING_WAVES`).
/// - Recursive SCC members are flagged `is_on_cycle = true` and NEVER inlined into each other.
pub fn plan_inline_waves(
    module_funcs: &BTreeMap<String, MirFunc>,
    callee_hash_to_name: &BTreeMap<String, String>,
) -> Vec<InlineWaveEntry> {
    let names: Vec<String> = module_funcs.keys().cloned().collect();
    let name_to_idx: BTreeMap<String, usize> = names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.clone(), i))
        .collect();
    let n = names.len();

    // Build sorted adjacency list of internal module calls.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut callee_names_map: Vec<Vec<String>> = vec![Vec::new(); n];
    for (idx, name) in names.iter().enumerate() {
        let func = &module_funcs[name];
        let mut seen = BTreeSet::new();
        for blk in &func.blocks {
            for inst in &blk.insts {
                if let MirInst::Call { callee_hash, .. } = inst {
                    let resolved = callee_hash_to_name
                        .get(callee_hash)
                        .cloned()
                        .or_else(|| {
                            if module_funcs.contains_key(callee_hash) {
                                Some(callee_hash.clone())
                            } else {
                                None
                            }
                        });
                    if let Some(cname) = resolved {
                        if seen.insert(cname.clone()) {
                            callee_names_map[idx].push(cname.clone());
                            if let Some(&cidx) = name_to_idx.get(&cname) {
                                adj[idx].push(cidx);
                            }
                        }
                    }
                }
            }
        }
        adj[idx].sort();
        adj[idx].dedup();
    }

    // Iterative Tarjan SCC algorithm (deterministic, zero call-stack recursion overflow).
    let mut index_counter = 0u32;
    let mut indices: Vec<Option<u32>> = vec![None; n];
    let mut lowlink: Vec<u32> = vec![0; n];
    let mut on_stack: Vec<bool> = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut scc_id: Vec<usize> = vec![0; n];
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    for start in 0..n {
        if indices[start].is_some() {
            continue;
        }
        let mut dfs: Vec<(usize, usize)> = vec![(start, 0)];
        indices[start] = Some(index_counter);
        lowlink[start] = index_counter;
        index_counter = index_counter.saturating_add(1);
        tarjan_stack.push(start);
        on_stack[start] = true;

        while let Some((v, next_e)) = dfs.last_mut() {
            let v_node = *v;
            if *next_e < adj[v_node].len() {
                let w = adj[v_node][*next_e];
                *next_e += 1;
                if indices[w].is_none() {
                    indices[w] = Some(index_counter);
                    lowlink[w] = index_counter;
                    index_counter = index_counter.saturating_add(1);
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    dfs.push((w, 0));
                } else if on_stack[w] {
                    if let Some(wi) = indices[w] {
                        lowlink[v_node] = lowlink[v_node].min(wi);
                    }
                }
            } else {
                dfs.pop();
                if let Some((parent, _)) = dfs.last() {
                    lowlink[*parent] = lowlink[*parent].min(lowlink[v_node]);
                }
                if Some(lowlink[v_node]) == indices[v_node] {
                    let cid = sccs.len();
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc_id[w] = cid;
                        comp.push(w);
                        if w == v_node {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }

    // Mark recursive SCCs (size > 1 or self-loop).
    let mut is_on_cycle = vec![false; n];
    for comp in &sccs {
        let cyclic = comp.len() > 1
            || comp
                .first()
                .is_some_and(|&v| adj[v].contains(&v));
        if cyclic {
            for &v in comp {
                is_on_cycle[v] = true;
            }
        }
    }

    // Note: Tarjan emits SCCs in reverse topological order (callees before callers!).
    let mut scc_wave = vec![0u32; sccs.len()];
    for (cid, comp) in sccs.iter().enumerate() {
        let mut max_child_wave: Option<u32> = None;
        for &u in comp {
            for &v in &adj[u] {
                let target_cid = scc_id[v];
                if target_cid != cid {
                    let w = scc_wave[target_cid];
                    max_child_wave = Some(match max_child_wave {
                        Some(cur) => cur.max(w),
                        None => w,
                    });
                }
            }
        }
        scc_wave[cid] = match max_child_wave {
            Some(w) => w.saturating_add(1).min(MAX_INLINING_WAVES),
            None => 0,
        };
    }

    let mut out: Vec<InlineWaveEntry> = (0..n)
        .map(|i| InlineWaveEntry {
            fn_name: names[i].clone(),
            wave: scc_wave[scc_id[i]],
            is_on_cycle: is_on_cycle[i],
            callees: callee_names_map[i].clone(),
        })
        .collect();
    out.sort_by(|a, b| a.wave.cmp(&b.wave).then_with(|| a.fn_name.cmp(&b.fn_name)));
    out
}

/// Reason a candidate call site was refused for inlining.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum InlineRefusalReason {
    ExternalCallee,
    RecursiveCycle,
    ColdCallSite,
    CostExceedsBudget,
    FrameCapExceeded,
    SizeCapExceeded,
    CallerInlineLimitReached,
    MirLimitExceeded,
}

/// Decision audit record for one call site inspected during wave-ordered inlining.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InlineDecisionRecord {
    pub caller: String,
    pub callee: String,
    pub site_ordinal: u32,
    pub inlined: bool,
    pub refusal: Option<InlineRefusalReason>,
    pub profiled_count: Option<u64>,
    pub is_hot: bool,
    pub specialized_cost: Option<u32>,
    pub folded_ops: u32,
    pub eliminated_branches: u32,
}

/// Untrusted build metadata recording wave-ordered PGO inlining decisions, mandatory pinned
/// `profile_blake3`, and the original uninlined `.nssa` hash (`execution_admitted: false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PgoInlineBuildMetadata {
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    /// Original uninlined `.nssa` / root MIR hash against which consumer PCC verifies final bytes (Inv #1).
    pub original_uninlined_ssa_blake3: String,
    /// BLAKE3-256 hash of the post-inline root MIR.
    pub post_inline_mir_blake3: String,
    /// Mandatory pinned BLAKE3-256 digest of the opt-in [`InlineProfile`] (`None` on unprofiled builds).
    pub profile_blake3: Option<String>,
    pub waves: Vec<InlineWaveEntry>,
    pub decisions: Vec<InlineDecisionRecord>,
    pub max_trials_per_callee: usize,
    pub trial_evaluations: usize,
    pub trial_cache_hits: usize,
    pub trial_evictions: usize,
    pub max_frame_bytes_cap: usize,
    pub max_size_bytes_cap: usize,
    pub total_sites_inlined: usize,
    pub total_sites_refused: usize,
}

/// Complete untrusted output of PGO-guided wave-ordered inlining + backend lowering (`D8`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PgoInlinedCompilation {
    pub lowered: LoweredMachineCode,
    pub metadata: PgoInlineBuildMetadata,
}

fn infer_caller_arg_knowledge(
    caller: &MirFunc,
    call_block: BlockId,
    call_inst_idx: usize,
    args: &[VReg],
) -> Vec<ArgKnowledge> {
    // Track single-def constants visible before `call_inst_idx` in `bb0` and `call_block`.
    let mut def_counts: BTreeMap<VReg, usize> = BTreeMap::new();
    for blk in &caller.blocks {
        for &p in &blk.params {
            *def_counts.entry(p).or_insert(0) += 1;
        }
        for inst in &blk.insts {
            if let Some(d) = inst.def() {
                *def_counts.entry(d).or_insert(0) += 1;
            }
        }
    }
    let mut consts: BTreeMap<VReg, u64> = BTreeMap::new();
    for (idx, inst) in caller.blocks[BlockId::ENTRY.index()].insts.iter().enumerate() {
        if call_block == BlockId::ENTRY && idx >= call_inst_idx {
            break;
        }
        if let MirInst::Const { dst, imm } = *inst {
            if def_counts.get(&dst).copied().unwrap_or(0) == 1 {
                consts.insert(dst, imm);
            }
        }
    }
    if call_block != BlockId::ENTRY {
        for inst in caller.blocks[call_block.index()]
            .insts
            .iter()
            .take(call_inst_idx)
        {
            if let MirInst::Const { dst, imm } = *inst {
                if def_counts.get(&dst).copied().unwrap_or(0) == 1 {
                    consts.insert(dst, imm);
                }
            }
        }
    }
    args.iter()
        .map(|a| match consts.get(a).copied() {
            Some(value) => ArgKnowledge::KnownConst { value },
            None => ArgKnowledge::Unknown,
        })
        .collect()
}

fn remap_inst_vregs(inst: &MirInst, v_base: u32) -> MirInst {
    let r = |v: VReg| VReg(v.0.saturating_add(v_base));
    match inst {
        MirInst::Nop => MirInst::Nop,
        MirInst::Const { dst, imm } => MirInst::Const {
            dst: r(*dst),
            imm: *imm,
        },
        MirInst::Copy { dst, src } => MirInst::Copy {
            dst: r(*dst),
            src: r(*src),
        },
        MirInst::UnaryOp { op, dst, src } => MirInst::UnaryOp {
            op: *op,
            dst: r(*dst),
            src: r(*src),
        },
        MirInst::BinOp { op, dst, lhs, rhs } => MirInst::BinOp {
            op: *op,
            dst: r(*dst),
            lhs: r(*lhs),
            rhs: r(*rhs),
        },
        MirInst::Load {
            region,
            width,
            endian,
            dst,
            base,
            idx,
        } => MirInst::Load {
            region: *region,
            width: *width,
            endian: *endian,
            dst: r(*dst),
            base: r(*base),
            idx: r(*idx),
        },
        MirInst::Store {
            region,
            width,
            endian,
            base,
            idx,
            val,
        } => MirInst::Store {
            region: *region,
            width: *width,
            endian: *endian,
            base: r(*base),
            idx: r(*idx),
            val: r(*val),
        },
        MirInst::BoundsCheck {
            value,
            limit,
            inclusive,
            site_id,
        } => MirInst::BoundsCheck {
            value: r(*value),
            limit: r(*limit),
            inclusive: *inclusive,
            site_id: *site_id,
        },
        MirInst::Call {
            dst,
            callee_idx,
            callee_hash,
            is_store_world,
            args,
        } => MirInst::Call {
            dst: r(*dst),
            callee_idx: *callee_idx,
            callee_hash: callee_hash.clone(),
            is_store_world: *is_store_world,
            args: args.iter().map(|&a| r(a)).collect(),
        },
    }
}

fn remap_edge(edge: &BlockArgEdge, v_base: u32, b_base: u32) -> BlockArgEdge {
    BlockArgEdge {
        target: BlockId(edge.target.0.saturating_add(b_base)),
        args: edge
            .args
            .iter()
            .map(|&a| VReg(a.0.saturating_add(v_base)))
            .collect(),
    }
}

/// Inline a single `MirInst::Call` at `(call_block, call_inst_idx)` in `caller` by splicing a
/// freshly remapped copy of `callee` directly into `caller`'s CFG.
fn inline_call_site_into_caller(
    caller: &MirFunc,
    call_block: BlockId,
    call_inst_idx: usize,
    callee: &MirFunc,
) -> Result<MirFunc, SharedRaError> {
    let (call_dst, call_args) = match &caller.blocks[call_block.index()].insts[call_inst_idx] {
        MirInst::Call { dst, args, .. } => (*dst, args.clone()),
        _ => {
            return Err(SharedRaError::InvalidMir {
                detail: "inline target instruction is not MirInst::Call".to_string(),
            })
        }
    };
    if call_args.len() != callee.entry_vregs.len() {
        return Err(SharedRaError::InvalidMir {
            detail: format!(
                "call arity mismatch: call passes {} args, callee {} expects {}",
                call_args.len(),
                callee.name,
                callee.entry_vregs.len()
            ),
        });
    }
    let new_vregs = caller.num_vregs.saturating_add(callee.num_vregs);
    let new_blocks = caller
        .blocks
        .len()
        .saturating_add(callee.blocks.len())
        .saturating_add(1);
    if new_vregs > MAX_MIR_VREGS || new_blocks > MAX_MIR_BLOCKS as usize {
        return Err(SharedRaError::InvalidMir {
            detail: "inlining exceeds MAX_MIR_VREGS or MAX_MIR_BLOCKS".to_string(),
        });
    }

    let mut out = caller.clone();
    let v_base = out.num_vregs;
    out.vreg_classes.extend(callee.vreg_classes.iter().copied());
    out.num_vregs = new_vregs;

    let call_depth = out.blocks[call_block.index()].loop_depth;
    let post_block_id = BlockId(out.blocks.len() as u32);
    let trailing_insts = out.blocks[call_block.index()]
        .insts
        .split_off(call_inst_idx + 1);
    // Pop the `Call` instruction itself from `call_block`.
    out.blocks[call_block.index()].insts.pop();
    let orig_term = std::mem::replace(
        &mut out.blocks[call_block.index()].terminator,
        MirTerminator::Trap { code: 0 },
    );

    // Emit argument binding copies at end of `call_block`.
    for (&arg_v, &callee_param) in call_args.iter().zip(callee.entry_vregs.iter()) {
        out.blocks[call_block.index()].insts.push(MirInst::Copy {
            dst: VReg(callee_param.0.saturating_add(v_base)),
            src: arg_v,
        });
    }

    // Create continuation block `post_block_id` holding trailing instructions & original terminator.
    out.blocks.push(MirBlock {
        id: post_block_id,
        params: Vec::new(),
        insts: trailing_insts,
        terminator: orig_term,
        loop_depth: call_depth,
    });

    // Update any enclosing loop metadata whose `body_blocks` or `latch_block` included `call_block`.
    for lp in &mut out.loops {
        if lp.body_blocks.contains(&call_block) {
            lp.body_blocks.insert(post_block_id);
        }
        if lp.latch_block == call_block {
            lp.latch_block = post_block_id;
        }
    }

    // Splice all callee blocks starting at `b_base`.
    let b_base = out.blocks.len() as u32;
    let callee_entry_id = BlockId(b_base);
    out.blocks[call_block.index()].terminator =
        MirTerminator::Jump(BlockArgEdge::plain(callee_entry_id));

    for cblk in &callee.blocks {
        let new_bid = BlockId(cblk.id.0.saturating_add(b_base));
        let mut new_insts: Vec<MirInst> = cblk
            .insts
            .iter()
            .map(|i| remap_inst_vregs(i, v_base))
            .collect();
        let new_term = match &cblk.terminator {
            MirTerminator::Jump(edge) => MirTerminator::Jump(remap_edge(edge, v_base, b_base)),
            MirTerminator::CondBranch {
                cond,
                then_edge,
                else_edge,
            } => MirTerminator::CondBranch {
                cond: VReg(cond.0.saturating_add(v_base)),
                then_edge: remap_edge(then_edge, v_base, b_base),
                else_edge: remap_edge(else_edge, v_base, b_base),
            },
            MirTerminator::Return { value } => {
                new_insts.push(MirInst::Copy {
                    dst: call_dst,
                    src: VReg(value.0.saturating_add(v_base)),
                });
                MirTerminator::Jump(BlockArgEdge::plain(post_block_id))
            }
            MirTerminator::Trap { code } => MirTerminator::Trap { code: *code },
        };
        let new_params: Vec<VReg> = cblk
            .params
            .iter()
            .map(|&p| VReg(p.0.saturating_add(v_base)))
            .collect();
        out.blocks.push(MirBlock {
            id: new_bid,
            params: new_params,
            insts: new_insts,
            terminator: new_term,
            loop_depth: call_depth.saturating_add(cblk.loop_depth),
        });
        for lp in &mut out.loops {
            if lp.body_blocks.contains(&call_block) {
                lp.body_blocks.insert(new_bid);
            }
        }
    }

    // Register remapped callee loops inside `out.loops`.
    for clp in &callee.loops {
        let ordinal = out.loops.len();
        let body_blocks: BTreeSet<BlockId> = clp
            .body_blocks
            .iter()
            .map(|&b| BlockId(b.0.saturating_add(b_base)))
            .collect();
        out.loops.push(MirLoopMeta {
            ordinal,
            header_block: BlockId(clp.header_block.0.saturating_add(b_base)),
            body_entry_block: BlockId(clp.body_entry_block.0.saturating_add(b_base)),
            latch_block: BlockId(clp.latch_block.0.saturating_add(b_base)),
            exit_block: BlockId(clp.exit_block.0.saturating_add(b_base)),
            iter_vreg: VReg(clp.iter_vreg.0.saturating_add(v_base)),
            count_vreg: VReg(clp.count_vreg.0.saturating_add(v_base)),
            iter_slot: clp.iter_slot,
            count_slot: clp.count_slot,
            body_blocks,
        });
    }

    out.validate()?;
    Ok(out)
}

/// Run deterministic wave-ordered PGO-guided inlining across `module_funcs`, returning the
/// inlined root function and its pinned [`PgoInlineBuildMetadata`].
///
/// - When `profile` is `None` (default unprofiled build), execution is 100% deterministic with
///   `profile_blake3: None`.
/// - When `profile` is `Some(p)`, verifies `p.verify_digest()?` fail-closed and pins
///   `p.profile_blake3` in `PgoInlineBuildMetadata`.
/// - Enforces bounded argument-specialized cost trials (`MOST_TRIALS = 8`) and strict
///   `<= 32 KiB` frame & size caps (validating actual post-inline `allocate_registers`
///   `peak_stack_bytes <= budget.max_frame_bytes` against `kit.reg_file()`).
pub fn plan_and_apply_pgo_inlining<K: TargetBackendKit>(
    module_funcs: &BTreeMap<String, MirFunc>,
    callee_hash_to_name: &BTreeMap<String, String>,
    root_fn_name: &str,
    kit: &K,
    policy: RegAllocPolicy,
    budget: InlineBudget,
    profile: Option<&InlineProfile>,
) -> Result<(MirFunc, PgoInlineBuildMetadata), SharedRaError> {
    budget.validate()?;
    let reg_file = kit.reg_file();
    reg_file.validate()?;

    let profile_blake3 = match profile {
        Some(p) => {
            p.verify_digest()?;
            Some(p.profile_blake3.clone())
        }
        None => None,
    };

    let Some(root_orig) = module_funcs.get(root_fn_name) else {
        return Err(SharedRaError::InvalidMir {
            detail: format!("root function `{root_fn_name}` not found in module_funcs"),
        });
    };
    let original_uninlined_ssa_blake3 = if !root_orig.ssa_blake3.is_empty() {
        root_orig.ssa_blake3.clone()
    } else {
        compute_mir_blake3(root_orig)
    };

    for f in module_funcs.values() {
        f.validate()?;
    }

    let waves = plan_inline_waves(module_funcs, callee_hash_to_name);
    let cycle_set: BTreeSet<String> = waves
        .iter()
        .filter(|w| w.is_on_cycle)
        .map(|w| w.fn_name.clone())
        .collect();

    let mut working_funcs: BTreeMap<String, MirFunc> = module_funcs.clone();
    let mut readings = ReadingsCache::new();
    let mut decisions: Vec<InlineDecisionRecord> = Vec::new();
    let mut total_sites_inlined = 0usize;
    let mut total_sites_refused = 0usize;

    // Process functions strictly in bottom-up wave order (callees finished before callers).
    for wave_entry in &waves {
        let caller_name = wave_entry.fn_name.as_str();
        let mut caller_inlines = 0usize;
        let mut site_ordinal = 0u32;

        loop {
            // Find the next deterministic call site in RPO order inside `caller`.
            let caller_snapshot = working_funcs[caller_name].clone();
            let rpo = caller_snapshot.reachable_rpo();
            let mut next_site: Option<(BlockId, usize, String, Vec<VReg>, u32)> = None;
            let mut seen_sites = 0u32;
            'scan: for &bid in &rpo {
                let blk = &caller_snapshot.blocks[bid.index()];
                for (inst_idx, inst) in blk.insts.iter().enumerate() {
                    if let MirInst::Call {
                        callee_hash, args, ..
                    } = inst
                    {
                        if seen_sites == site_ordinal {
                            let resolved = callee_hash_to_name
                                .get(callee_hash)
                                .cloned()
                                .unwrap_or_else(|| callee_hash.clone());
                            next_site = Some((bid, inst_idx, resolved, args.clone(), blk.loop_depth));
                            break 'scan;
                        }
                        seen_sites = seen_sites.saturating_add(1);
                    }
                }
            }

            let Some((call_bid, call_inst_idx, callee_name, call_args, call_loop_depth)) =
                next_site
            else {
                break;
            };

            let (profiled_count, prof_in_loop) = match profile.and_then(|p| {
                p.site_count(caller_name, &callee_name, site_ordinal)
            }) {
                Some((cnt, in_lp)) => (Some(cnt), in_lp),
                None => (None, false),
            };
            let is_hot = call_loop_depth > 0
                || prof_in_loop
                || profile.is_some_and(|p| {
                    profiled_count.is_some_and(|cnt| cnt >= p.hot_call_threshold)
                });
            let is_cold = profile.is_some_and(|p| {
                profiled_count.is_some_and(|cnt| cnt <= p.cold_call_threshold && !is_hot)
            });

            if caller_inlines >= budget.max_inlines_per_caller {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::CallerInlineLimitReached),
                    profiled_count,
                    is_hot,
                    specialized_cost: None,
                    folded_ops: 0,
                    eliminated_branches: 0,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            }

            let Some(callee_mir) = working_funcs.get(&callee_name).cloned() else {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::ExternalCallee),
                    profiled_count,
                    is_hot,
                    specialized_cost: None,
                    folded_ops: 0,
                    eliminated_branches: 0,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            };

            if caller_name == callee_name
                || (cycle_set.contains(caller_name) && cycle_set.contains(&callee_name))
            {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::RecursiveCycle),
                    profiled_count,
                    is_hot,
                    specialized_cost: None,
                    folded_ops: 0,
                    eliminated_branches: 0,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            }

            if is_cold {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::ColdCallSite),
                    profiled_count,
                    is_hot,
                    specialized_cost: None,
                    folded_ops: 0,
                    eliminated_branches: 0,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            }

            // Run bounded argument-specialized cost trial (`MOST_TRIALS = 8`).
            let arg_k = infer_caller_arg_knowledge(
                &caller_snapshot,
                call_bid,
                call_inst_idx,
                &call_args,
            );
            let trial = readings.trial_for(&callee_name, &callee_mir, &arg_k);

            let caller_est_size = caller_snapshot
                .active_inst_count()
                .saturating_mul(BYTES_PER_MIR_INST);
            let projected_size = caller_est_size.saturating_add(trial.estimated_size_bytes);
            if projected_size > budget.max_size_bytes {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::SizeCapExceeded),
                    profiled_count,
                    is_hot,
                    specialized_cost: Some(trial.specialized_inst_count),
                    folded_ops: trial.folded_ops,
                    eliminated_branches: trial.eliminated_branches,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            }

            let cost_limit = if is_hot {
                budget.hot_cost_limit
            } else {
                budget.default_cost_limit
            };
            if trial.specialized_inst_count > cost_limit {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::CostExceedsBudget),
                    profiled_count,
                    is_hot,
                    specialized_cost: Some(trial.specialized_inst_count),
                    folded_ops: trial.folded_ops,
                    eliminated_branches: trial.eliminated_branches,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            }

            // Attempt MIR splice and verify actual post-inline stack frame (`<= 32 KiB`).
            let candidate_mir = match inline_call_site_into_caller(
                &caller_snapshot,
                call_bid,
                call_inst_idx,
                &callee_mir,
            ) {
                Ok(m) => m,
                Err(_) => {
                    decisions.push(InlineDecisionRecord {
                        caller: caller_name.to_string(),
                        callee: callee_name,
                        site_ordinal,
                        inlined: false,
                        refusal: Some(InlineRefusalReason::MirLimitExceeded),
                        profiled_count,
                        is_hot,
                        specialized_cost: Some(trial.specialized_inst_count),
                        folded_ops: trial.folded_ops,
                        eliminated_branches: trial.eliminated_branches,
                    });
                    total_sites_refused = total_sites_refused.saturating_add(1);
                    site_ordinal = site_ordinal.saturating_add(1);
                    continue;
                }
            };

            let post_size = candidate_mir
                .active_inst_count()
                .saturating_mul(BYTES_PER_MIR_INST);
            if post_size > budget.max_size_bytes {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::SizeCapExceeded),
                    profiled_count,
                    is_hot,
                    specialized_cost: Some(trial.specialized_inst_count),
                    folded_ops: trial.folded_ops,
                    eliminated_branches: trial.eliminated_branches,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            }

            // Verify actual concrete `peak_stack_bytes` against `budget.max_frame_bytes` (`<= 32 KiB`).
            let post_liveness = analyze_liveness(&candidate_mir);
            let frame_ok = match allocate_registers(&candidate_mir, &post_liveness, &reg_file, policy)
            {
                Ok(alloc) => {
                    alloc.frame.frame_bytes <= budget.max_frame_bytes
                        && alloc.frame.peak_stack_bytes <= budget.max_frame_bytes
                }
                Err(SharedRaError::FrameTooLarge { .. }) => false,
                Err(e) => return Err(e),
            };
            if !frame_ok {
                decisions.push(InlineDecisionRecord {
                    caller: caller_name.to_string(),
                    callee: callee_name,
                    site_ordinal,
                    inlined: false,
                    refusal: Some(InlineRefusalReason::FrameCapExceeded),
                    profiled_count,
                    is_hot,
                    specialized_cost: Some(trial.specialized_inst_count),
                    folded_ops: trial.folded_ops,
                    eliminated_branches: trial.eliminated_branches,
                });
                total_sites_refused = total_sites_refused.saturating_add(1);
                site_ordinal = site_ordinal.saturating_add(1);
                continue;
            }

            // Accept! Replace working caller MIR (do NOT increment `site_ordinal` because this
            // Call instruction was removed; the next remaining Call now sits at `site_ordinal`).
            working_funcs.insert(caller_name.to_string(), candidate_mir);
            caller_inlines = caller_inlines.saturating_add(1);
            total_sites_inlined = total_sites_inlined.saturating_add(1);
            decisions.push(InlineDecisionRecord {
                caller: caller_name.to_string(),
                callee: callee_name,
                site_ordinal,
                inlined: true,
                refusal: None,
                profiled_count,
                is_hot,
                specialized_cost: Some(trial.specialized_inst_count),
                folded_ops: trial.folded_ops,
                eliminated_branches: trial.eliminated_branches,
            });
        }
    }

    let final_root = working_funcs
        .remove(root_fn_name)
        .ok_or_else(|| SharedRaError::InvalidMir {
            detail: format!("root function `{root_fn_name}` vanished during inlining"),
        })?;
    let post_inline_mir_blake3 = compute_mir_blake3(&final_root);

    let metadata = PgoInlineBuildMetadata {
        trust_role: "untrusted_compiler_zero_lean_emission",
        execution_admitted: false,
        original_uninlined_ssa_blake3,
        post_inline_mir_blake3,
        profile_blake3,
        waves,
        decisions,
        max_trials_per_callee: MOST_TRIALS,
        trial_evaluations: readings.total_evaluations,
        trial_cache_hits: readings.cache_hits,
        trial_evictions: readings.evictions,
        max_frame_bytes_cap: budget.max_frame_bytes,
        max_size_bytes_cap: budget.max_size_bytes,
        total_sites_inlined,
        total_sites_refused,
    };

    Ok((final_root, metadata))
}

/// Run deterministic wave-ordered PGO-guided inlining and compile `root_fn_name` through `kit`,
/// verifying the final lowered stack footprint strictly satisfies `<= budget.max_frame_bytes`
/// (`<= 32 KiB`).
pub fn compile_mir_pgo_inlined_with_kit<K: TargetBackendKit>(
    module_funcs: &BTreeMap<String, MirFunc>,
    callee_hash_to_name: &BTreeMap<String, String>,
    root_fn_name: &str,
    kit: &K,
    policy: RegAllocPolicy,
    budget: InlineBudget,
    profile: Option<&InlineProfile>,
) -> Result<PgoInlinedCompilation, SharedRaError> {
    let (inlined_mir, metadata) = plan_and_apply_pgo_inlining(
        module_funcs,
        callee_hash_to_name,
        root_fn_name,
        kit,
        policy,
        budget,
        profile,
    )?;
    let liveness = analyze_liveness(&inlined_mir);
    let reg_file = kit.reg_file();
    let alloc = allocate_registers(&inlined_mir, &liveness, &reg_file, policy)?;
    if alloc.frame.peak_stack_bytes > budget.max_frame_bytes {
        return Err(SharedRaError::FrameTooLarge {
            frame_bytes: alloc.frame.peak_stack_bytes,
            max_bytes: budget.max_frame_bytes,
        });
    }
    let lowered = kit.emit_lowered(&inlined_mir, &alloc, ElisionReport::empty())?;
    Ok(PgoInlinedCompilation { lowered, metadata })
}
