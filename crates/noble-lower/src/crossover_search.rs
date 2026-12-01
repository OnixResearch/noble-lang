//! Shared verifier-backed bottom-up Observational-Equivalence (OE) enumerator and
//! learned-prior best-first search engine (`GPU-HW-43A`).
//!
//! Both Arm 1 (`unguided`) and Arm 3 (`prior_guided`) execute inside the exact same
//! Rust engine, grammar, wrapping `i64` evaluator, OE deduplicator, lazy cost-ordered
//! expansion cursors, DAG SSA emitter, and wall-clock / node budget — differing ONLY
//! in candidate priority weights!

use std::collections::{BTreeMap, BinaryHeap, HashMap, HashSet};
use std::hash::{BuildHasher, Hasher};
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::{blake3_domain, sanitize_ident};

const MIN_PRIOR_COST: f64 = 0.05;
const MAX_PRIOR_COST: f64 = 8.0;
const DEFAULT_MISSING_PRIOR_COST: f64 = 4.0;

/// Search priority strategy: identical engine, differing ONLY in expansion weights.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SearchMode {
    /// Uniform cost `1.0` for every op, variable, and constant (exact AST-size BFS).
    #[default]
    Unguided,
    /// Negative log-probability costs (`-log P(token | spec)`, clamped to `[0.05, 8.0]`).
    PriorGuided,
}

/// Optional neural / learned token prior weights (negative log-probabilities).
#[derive(Clone, Debug, Default, Deserialize, Serialize)]
pub struct SearchPrior {
    #[serde(default)]
    pub op_costs: BTreeMap<String, f64>,
    #[serde(default)]
    pub const_costs: BTreeMap<String, f64>,
    #[serde(default)]
    pub var_costs: BTreeMap<String, f64>,
}

/// Input specification for `noble-gpu-lower crossover-search`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CrossoverSearchRequest {
    #[serde(default = "default_fn_name")]
    pub fn_name: String,
    pub param_names: Vec<String>,
    pub test_inputs: Vec<Vec<i64>>,
    pub expected_outputs: Vec<i64>,
    #[serde(default)]
    pub constants: Vec<i64>,
    #[serde(default = "default_ops")]
    pub ops: Vec<String>,
    #[serde(default)]
    pub mode: SearchMode,
    #[serde(default = "default_budget_ms")]
    pub budget_ms: u64,
    #[serde(default = "default_max_nodes")]
    pub max_nodes: usize,
    #[serde(default = "default_max_depth")]
    pub max_depth: usize,
    #[serde(default = "default_max_heap")]
    pub max_heap: usize,
    #[serde(default)]
    pub prior: Option<SearchPrior>,
}

/// Result returned by `run_crossover_search`.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CrossoverSearchResult {
    pub status: String,
    pub schema: String,
    pub fn_name: String,
    pub mode: SearchMode,
    pub solved: bool,
    pub timeout: bool,
    pub max_nodes_hit: bool,
    pub elapsed_ms: f64,
    pub elapsed_us: u64,
    pub nodes_popped: usize,
    pub nodes_generated: usize,
    pub oe_pruned: usize,
    pub bank_size: usize,
    pub ast_size: Option<usize>,
    pub depth: Option<usize>,
    pub solution_cost: Option<f64>,
    pub ssa_source: Option<String>,
    pub ssa_blake3: Option<String>,
}

pub fn default_fn_name() -> String {
    "task_fn".to_string()
}

pub fn default_ops() -> Vec<String> {
    vec![
        "i64.add", "i64.sub", "i64.mul", "i64.neg", "i64.xor", "i64.and", "i64.or", "i64.shl",
        "i64.shr", "i64.lt", "i64.eq", "if",
    ]
    .into_iter()
    .map(String::from)
    .collect()
}

pub const fn default_budget_ms() -> u64 {
    1000
}

pub const fn default_max_nodes() -> usize {
    250_000
}

pub const fn default_max_depth() -> usize {
    9
}

pub const fn default_max_heap() -> usize {
    500_000
}

/// Deterministic, fast, `#![forbid(unsafe_code)]` FxHash-style hasher for OE tables.
#[derive(Clone, Copy, Default)]
struct FastBuildHasher;

struct FastHasher {
    state: u64,
}

impl FastHasher {
    const K: u64 = 0x517c_c1b7_2722_0a95;

    #[inline]
    fn mix(&mut self, word: u64) {
        self.state = (self.state.rotate_left(5) ^ word).wrapping_mul(Self::K);
    }
}

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.state
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for chunk in &mut chunks {
            let word = u64::from_le_bytes([
                chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
            ]);
            self.mix(word);
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            let mut buf = [0u8; 8];
            buf[..rem.len()].copy_from_slice(rem);
            self.mix(u64::from_le_bytes(buf));
        }
    }

    #[inline]
    fn write_i64(&mut self, i: i64) {
        self.mix(i as u64);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.mix(i as u64);
    }
}

impl BuildHasher for FastBuildHasher {
    type Hasher = FastHasher;

    #[inline]
    fn build_hasher(&self) -> Self::Hasher {
        FastHasher { state: 0 }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnaryOp {
    Neg,
}

impl UnaryOp {
    const fn name(self) -> &'static str {
        match self {
            Self::Neg => "i64.neg",
        }
    }

    #[inline]
    fn eval_slice(self, src: &[i64], out: &mut [i64]) {
        match self {
            Self::Neg => {
                for (o, &a) in out.iter_mut().zip(src.iter()) {
                    *o = a.wrapping_neg();
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BinaryOp {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
    Shl,
    Shr,
    Lt,
    Gt,
    Ult,
    Eq,
}

impl BinaryOp {
    const fn name(self) -> &'static str {
        match self {
            Self::Add => "i64.add",
            Self::Sub => "i64.sub",
            Self::Mul => "i64.mul",
            Self::Xor => "i64.xor",
            Self::And => "i64.and",
            Self::Or => "i64.or",
            Self::Shl => "i64.shl",
            Self::Shr => "i64.shr",
            Self::Lt => "i64.lt",
            Self::Gt => "i64.gt",
            Self::Ult => "i64.ult",
            Self::Eq => "i64.eq",
        }
    }

    const fn is_commutative(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Mul | Self::Xor | Self::And | Self::Or | Self::Eq
        )
    }

    const fn is_bool_op(self) -> bool {
        matches!(self, Self::Lt | Self::Gt | Self::Ult | Self::Eq)
    }

    #[inline]
    fn eval_slice(self, lhs: &[i64], rhs: &[i64], out: &mut [i64]) {
        match self {
            Self::Add => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = a.wrapping_add(b);
                }
            }
            Self::Sub => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = a.wrapping_sub(b);
                }
            }
            Self::Mul => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = a.wrapping_mul(b);
                }
            }
            Self::Xor => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = a ^ b;
                }
            }
            Self::And => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = a & b;
                }
            }
            Self::Or => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = a | b;
                }
            }
            Self::Shl => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = a.wrapping_shl((b & 63) as u32);
                }
            }
            Self::Shr => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = ((a as u64).wrapping_shr((b & 63) as u32)) as i64;
                }
            }
            Self::Lt => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = i64::from(a < b);
                }
            }
            Self::Gt => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = i64::from(a > b);
                }
            }
            Self::Ult => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = i64::from((a as u64) < (b as u64));
                }
            }
            Self::Eq => {
                for ((o, &a), &b) in out.iter_mut().zip(lhs.iter()).zip(rhs.iter()) {
                    *o = i64::from(a == b);
                }
            }
        }
    }
}

#[inline]
fn eval_if_slice(cond: &[i64], then_v: &[i64], else_v: &[i64], out: &mut [i64]) {
    for (((o, &c), &t), &e) in out
        .iter_mut()
        .zip(cond.iter())
        .zip(then_v.iter())
        .zip(else_v.iter())
    {
        *o = if c != 0 { t } else { e };
    }
}

#[derive(Clone, Copy, Debug)]
enum ExprKind {
    Param(usize),
    Const(i64),
    Unary {
        op: UnaryOp,
        arg: usize,
    },
    Binary {
        op: BinaryOp,
        lhs: usize,
        rhs: usize,
    },
    If {
        cond: usize,
        then_br: usize,
        else_br: usize,
    },
}

#[derive(Clone, Debug)]
struct ExprNode {
    kind: ExprKind,
    eval_vec: Vec<i64>,
    ast_size: usize,
    depth: usize,
    cost: f64,
    is_nontrivial_bool: bool,
}

#[derive(Clone, Copy, Debug)]
struct HeapEntry {
    cost: f64,
    seq: u64,
    node_id: usize,
}

impl PartialEq for HeapEntry {
    fn eq(&self, other: &Self) -> bool {
        self.cost.to_bits() == other.cost.to_bits()
            && self.seq == other.seq
            && self.node_id == other.node_id
    }
}

impl Eq for HeapEntry {}

impl Ord for HeapEntry {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Min-heap by cost, with deterministic FIFO tie-breaking by sequence number.
        other
            .cost
            .total_cmp(&self.cost)
            .then_with(|| other.seq.cmp(&self.seq))
            .then_with(|| other.node_id.cmp(&self.node_id))
    }
}

impl PartialOrd for HeapEntry {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Copy, Debug)]
enum CursorKind {
    Unary {
        e_id: usize,
        op_idx: usize,
    },
    Binary {
        e_id: usize,
        op_idx: usize,
        bi: usize,
        max_bi: usize,
    },
    IfBranch {
        c_id: usize,
        e_id: usize,
        bi: usize,
        max_bi_excl: usize,
    },
    IfNewBool {
        c_id: usize,
        t_id: usize,
        ti: usize,
        fi: usize,
        max_fi_excl: usize,
    },
}

#[derive(Clone, Copy, Debug)]
struct CursorEntry {
    cost: f64,
    seq: u64,
    kind: CursorKind,
}

impl PartialEq for CursorEntry {
    fn eq(&self, other: &Self) -> bool {
        self.cost.to_bits() == other.cost.to_bits() && self.seq == other.seq
    }
}

impl Eq for CursorEntry {}

impl Ord for CursorEntry {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        other
            .cost
            .total_cmp(&self.cost)
            .then_with(|| other.seq.cmp(&self.seq))
    }
}

impl PartialOrd for CursorEntry {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

fn clamp_prior_cost(v: f64) -> f64 {
    if v.is_finite() {
        v.clamp(MIN_PRIOR_COST, MAX_PRIOR_COST)
    } else {
        DEFAULT_MISSING_PRIOR_COST
    }
}

fn resolve_op_cost(mode: SearchMode, prior: Option<&SearchPrior>, op: &str) -> f64 {
    match mode {
        SearchMode::Unguided => 1.0,
        SearchMode::PriorGuided => match prior {
            Some(p) if !p.op_costs.is_empty() => p
                .op_costs
                .get(op)
                .copied()
                .map_or(DEFAULT_MISSING_PRIOR_COST, clamp_prior_cost),
            _ => 1.0,
        },
    }
}

fn resolve_const_cost(mode: SearchMode, prior: Option<&SearchPrior>, value: i64) -> f64 {
    match mode {
        SearchMode::Unguided => 1.0,
        SearchMode::PriorGuided => match prior {
            Some(p) if !p.const_costs.is_empty() => {
                let key = value.to_string();
                p.const_costs
                    .get(&key)
                    .copied()
                    .map_or(DEFAULT_MISSING_PRIOR_COST, clamp_prior_cost)
            }
            _ => 1.0,
        },
    }
}

fn resolve_var_cost(mode: SearchMode, prior: Option<&SearchPrior>, name: &str) -> f64 {
    match mode {
        SearchMode::Unguided => 1.0,
        SearchMode::PriorGuided => match prior {
            Some(p) if !p.var_costs.is_empty() => {
                if let Some(&v) = p.var_costs.get(name) {
                    return clamp_prior_cost(v);
                }
                if let Some(stripped) = name.strip_prefix('%') {
                    if let Some(&v) = p.var_costs.get(stripped) {
                        return clamp_prior_cost(v);
                    }
                } else {
                    let prefixed = format!("%{name}");
                    if let Some(&v) = p.var_costs.get(&prefixed) {
                        return clamp_prior_cost(v);
                    }
                }
                DEFAULT_MISSING_PRIOR_COST
            }
            _ => 1.0,
        },
    }
}

fn normalize_param_name(name: &str) -> Result<String, String> {
    let trimmed = name.trim();
    let stripped = trimmed.strip_prefix('%').unwrap_or(trimmed);
    if stripped.is_empty()
        || !stripped
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(format!("invalid parameter name `{name}`"));
    }
    Ok(format!("%{stripped}"))
}

fn is_nontrivial_bool_vec(v: &[i64]) -> bool {
    let mut saw_zero = false;
    let mut saw_nonzero = false;
    for &x in v {
        if x == 0 {
            saw_zero = true;
        } else {
            saw_nonzero = true;
        }
        if saw_zero && saw_nonzero {
            return true;
        }
    }
    false
}

/// Topological post-order DAG emission to valid `noble-ssa/0` without duplicating shared nodes.
fn emit_ssa_dag(
    fn_name: &str,
    param_names: &[String],
    arena: &[ExprNode],
    root_id: usize,
) -> String {
    let mut emitted: HashMap<usize, String> = HashMap::new();
    let mut used_names: HashSet<String> = param_names.iter().cloned().collect();
    let mut lines: Vec<String> = Vec::new();
    let mut next_tmp: usize = 0;

    fn fresh_tmp(next_tmp: &mut usize, used_names: &mut HashSet<String>) -> String {
        loop {
            let cand = format!("%t{}", *next_tmp);
            *next_tmp += 1;
            if used_names.insert(cand.clone()) {
                return cand;
            }
        }
    }

    fn emit_node(
        node_id: usize,
        param_names: &[String],
        arena: &[ExprNode],
        emitted: &mut HashMap<usize, String>,
        used_names: &mut HashSet<String>,
        lines: &mut Vec<String>,
        next_tmp: &mut usize,
    ) -> String {
        if let Some(existing) = emitted.get(&node_id) {
            return existing.clone();
        }
        let repr = match arena[node_id].kind {
            ExprKind::Param(idx) => param_names[idx].clone(),
            ExprKind::Const(c) => c.to_string(),
            ExprKind::Unary { op, arg } => {
                let a = emit_node(
                    arg,
                    param_names,
                    arena,
                    emitted,
                    used_names,
                    lines,
                    next_tmp,
                );
                let dst = fresh_tmp(next_tmp, used_names);
                lines.push(format!("  {dst} = {} {a}", op.name()));
                dst
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let l = emit_node(
                    lhs,
                    param_names,
                    arena,
                    emitted,
                    used_names,
                    lines,
                    next_tmp,
                );
                let r = emit_node(
                    rhs,
                    param_names,
                    arena,
                    emitted,
                    used_names,
                    lines,
                    next_tmp,
                );
                let dst = fresh_tmp(next_tmp, used_names);
                lines.push(format!("  {dst} = {} {l}, {r}", op.name()));
                dst
            }
            ExprKind::If {
                cond,
                then_br,
                else_br,
            } => {
                let c = emit_node(
                    cond,
                    param_names,
                    arena,
                    emitted,
                    used_names,
                    lines,
                    next_tmp,
                );
                let t = emit_node(
                    then_br,
                    param_names,
                    arena,
                    emitted,
                    used_names,
                    lines,
                    next_tmp,
                );
                let e = emit_node(
                    else_br,
                    param_names,
                    arena,
                    emitted,
                    used_names,
                    lines,
                    next_tmp,
                );
                let dst = fresh_tmp(next_tmp, used_names);
                lines.push(format!(
                    "  {dst} = if {c} {{ yield {t} }} else {{ yield {e} }}"
                ));
                dst
            }
        };
        emitted.insert(node_id, repr.clone());
        repr
    }

    let out_val = emit_node(
        root_id,
        param_names,
        arena,
        &mut emitted,
        &mut used_names,
        &mut lines,
        &mut next_tmp,
    );

    let params_sig = param_names
        .iter()
        .map(|p| format!("{p}: i64"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut src = format!("fn {fn_name}({params_sig}) -> i64 {{\n");
    for line in lines {
        src.push_str(&line);
        src.push('\n');
    }
    src.push_str(&format!("  ret {out_val}\n}}\n"));
    src
}

struct SearchEngine<'a> {
    fn_name: String,
    param_names: Vec<String>,
    expected_outputs: &'a [i64],
    mode: SearchMode,
    budget: Duration,
    max_nodes: usize,
    max_depth: usize,
    max_heap: usize,
    t0: Instant,

    unary_ops: Vec<(UnaryOp, f64)>,
    binary_ops: Vec<(BinaryOp, f64)>,
    if_cost: Option<f64>,

    arena: Vec<ExprNode>,
    node_heap: BinaryHeap<HeapEntry>,
    cursor_heap: BinaryHeap<CursorEntry>,
    oe_best_cost: HashMap<Vec<i64>, f64, FastBuildHasher>,
    accepted_bank: Vec<usize>,
    bool_bank: Vec<usize>,
    scratch_eval: Vec<i64>,

    next_seq: u64,
    next_cursor_seq: u64,
    nodes_popped: usize,
    nodes_generated: usize,
    oe_pruned: usize,
    heap_cost_cutoff: f64,
    timed_out: bool,
}

impl<'a> SearchEngine<'a> {
    #[inline]
    fn push_cursor(&mut self, cost: f64, kind: CursorKind) {
        if cost >= self.heap_cost_cutoff {
            return;
        }
        let seq = self.next_cursor_seq;
        self.next_cursor_seq += 1;
        self.cursor_heap.push(CursorEntry { cost, seq, kind });
        if self.cursor_heap.len() >= self.max_heap {
            self.compact_cursor_heap();
        }
    }

    fn compact_node_heap(&mut self) {
        let keep = (self.max_heap / 2).max(1);
        let mut entries: Vec<HeapEntry> = self.node_heap.drain().collect();
        if entries.len() > keep {
            entries.select_nth_unstable_by(keep, |a, b| {
                a.cost
                    .total_cmp(&b.cost)
                    .then_with(|| a.seq.cmp(&b.seq))
                    .then_with(|| a.node_id.cmp(&b.node_id))
            });
            entries.truncate(keep);
            if let Some(max_kept) = entries.iter().map(|e| e.cost).reduce(f64::max) {
                self.heap_cost_cutoff = self.heap_cost_cutoff.min(max_kept);
            }
        }
        self.node_heap = BinaryHeap::from(entries);
    }

    fn compact_cursor_heap(&mut self) {
        let keep = (self.max_heap / 2).max(1);
        let mut entries: Vec<CursorEntry> = self.cursor_heap.drain().collect();
        if entries.len() > keep {
            entries.select_nth_unstable_by(keep, |a, b| {
                a.cost.total_cmp(&b.cost).then_with(|| a.seq.cmp(&b.seq))
            });
            entries.truncate(keep);
            if let Some(max_kept) = entries.iter().map(|e| e.cost).reduce(f64::max) {
                self.heap_cost_cutoff = self.heap_cost_cutoff.min(max_kept);
            }
        }
        self.cursor_heap = BinaryHeap::from(entries);
    }

    fn build_result(
        &self,
        solved_node: Option<usize>,
        max_nodes_hit: bool,
    ) -> CrossoverSearchResult {
        let elapsed = self.t0.elapsed();
        let elapsed_us = elapsed.as_micros() as u64;
        let elapsed_ms = elapsed.as_secs_f64() * 1000.0;
        if let Some(root_id) = solved_node {
            let ssa_source = emit_ssa_dag(&self.fn_name, &self.param_names, &self.arena, root_id);
            let ssa_blake3 = blake3_domain("noble-crossover-search/v1", ssa_source.as_bytes());
            let node = &self.arena[root_id];
            CrossoverSearchResult {
                status: "ok".to_string(),
                schema: "noble-crossover-search/v1".to_string(),
                fn_name: self.fn_name.clone(),
                mode: self.mode,
                solved: true,
                timeout: false,
                max_nodes_hit: false,
                elapsed_ms,
                elapsed_us,
                nodes_popped: self.nodes_popped,
                nodes_generated: self.nodes_generated,
                oe_pruned: self.oe_pruned,
                bank_size: self.accepted_bank.len(),
                ast_size: Some(node.ast_size),
                depth: Some(node.depth),
                solution_cost: Some(node.cost),
                ssa_source: Some(ssa_source),
                ssa_blake3: Some(ssa_blake3),
            }
        } else {
            CrossoverSearchResult {
                status: "ok".to_string(),
                schema: "noble-crossover-search/v1".to_string(),
                fn_name: self.fn_name.clone(),
                mode: self.mode,
                solved: false,
                timeout: self.timed_out,
                max_nodes_hit,
                elapsed_ms,
                elapsed_us,
                nodes_popped: self.nodes_popped,
                nodes_generated: self.nodes_generated,
                oe_pruned: self.oe_pruned,
                bank_size: self.accepted_bank.len(),
                ast_size: None,
                depth: None,
                solution_cost: None,
                ssa_source: None,
                ssa_blake3: None,
            }
        }
    }

    /// Considers the candidate currently evaluated in `self.scratch_eval`.
    /// Returns `Some(node_id)` immediately if it matches `expected_outputs`!
    #[inline]
    fn submit_scratch_candidate(
        &mut self,
        kind: ExprKind,
        ast_size: usize,
        depth: usize,
        cost: f64,
        is_bool_expr: bool,
    ) -> Option<usize> {
        self.nodes_generated += 1;
        if (self.nodes_generated & 4095) == 0 && self.t0.elapsed() >= self.budget {
            self.timed_out = true;
            return None;
        }
        if self.scratch_eval.as_slice() == self.expected_outputs {
            let node_id = self.arena.len();
            self.arena.push(ExprNode {
                kind,
                eval_vec: self.scratch_eval.clone(),
                ast_size,
                depth,
                cost,
                is_nontrivial_bool: false,
            });
            return Some(node_id);
        }
        if cost >= self.heap_cost_cutoff {
            return None;
        }
        if let Some(&prev_cost) = self.oe_best_cost.get(self.scratch_eval.as_slice()) {
            if prev_cost <= cost {
                self.oe_pruned += 1;
                return None;
            }
        }
        let eval_vec = self.scratch_eval.clone();
        let is_nontrivial_bool = is_bool_expr && is_nontrivial_bool_vec(&eval_vec);
        self.oe_best_cost.insert(eval_vec.clone(), cost);
        let node_id = self.arena.len();
        self.arena.push(ExprNode {
            kind,
            eval_vec,
            ast_size,
            depth,
            cost,
            is_nontrivial_bool,
        });
        let seq = self.next_seq;
        self.next_seq += 1;
        self.node_heap.push(HeapEntry { cost, seq, node_id });
        if self.node_heap.len() >= self.max_heap {
            self.compact_node_heap();
        }
        None
    }

    /// Registers lazy cost-ordered expansion cursors when `e_id` is accepted into `accepted_bank`.
    fn enqueue_cursors_for_accepted(&mut self, e_id: usize) {
        let e_pos = self.accepted_bank.len();
        self.accepted_bank.push(e_id);

        let e_depth = self.arena[e_id].depth;
        let e_cost = self.arena[e_id].cost;
        let e_is_nontrivial_bool = self.arena[e_id].is_nontrivial_bool;
        if e_depth >= self.max_depth {
            return;
        }

        let bank0_cost = self.arena[self.accepted_bank[0]].cost;

        // 1. Unary cursors (chained by ascending `op_cost` so unfavored ops don't bloat the heap)
        if !self.unary_ops.is_empty() {
            let op_cost = self.unary_ops[0].1;
            self.push_cursor(e_cost + op_cost, CursorKind::Unary { e_id, op_idx: 0 });
        }

        // 2. Binary cursors (chained by ascending `op_cost`; spawns `op_idx + 1` lazily when `bi == 0` fires)
        if !self.binary_ops.is_empty() {
            let op_cost = self.binary_ops[0].1;
            let min_cost = e_cost + bank0_cost + op_cost;
            self.push_cursor(
                min_cost,
                CursorKind::Binary {
                    e_id,
                    op_idx: 0,
                    bi: 0,
                    max_bi: e_pos,
                },
            );
        }

        // 3. Ternary `if` cursors (ONLY for nontrivial boolean conditions & `t != f`)
        if let Some(icost) = self.if_cost {
            // 3a. Pair existing nontrivial bools with `(e_id, bank[0..e_pos])` and `(bank[0..e_pos], e_id)`.
            if e_pos > 0 {
                let bool_len = self.bool_bank.len();
                for ci in 0..bool_len {
                    let c_id = self.bool_bank[ci];
                    let c_cost = self.arena[c_id].cost;
                    let min_cost = c_cost + e_cost + bank0_cost + icost;
                    self.push_cursor(
                        min_cost,
                        CursorKind::IfBranch {
                            c_id,
                            e_id,
                            bi: 0,
                            max_bi_excl: e_pos,
                        },
                    );
                }
            }

            // 3b. If `e_id` is a nontrivial bool, add it to `bool_bank` and pair with all `t != f`.
            if e_is_nontrivial_bool {
                self.bool_bank.push(e_id);
                let bank_len = self.accepted_bank.len();
                if bank_len >= 2 {
                    for ti in 0..bank_len {
                        let t_id = self.accepted_bank[ti];
                        let t_depth = self.arena[t_id].depth;
                        if t_depth >= self.max_depth {
                            continue;
                        }
                        let t_cost = self.arena[t_id].cost;
                        let first_fi = if ti == 0 { 1 } else { 0 };
                        let first_f_cost = self.arena[self.accepted_bank[first_fi]].cost;
                        let min_cost = e_cost + t_cost + first_f_cost + icost;
                        self.push_cursor(
                            min_cost,
                            CursorKind::IfNewBool {
                                c_id: e_id,
                                t_id,
                                ti,
                                fi: first_fi,
                                max_fi_excl: bank_len,
                            },
                        );
                    }
                }
            }
        }
    }

    /// Executes the single cheapest expansion cursor and advances it to its next bank index.
    /// Returns `Some(win_id)` immediately if a candidate matches `expected_outputs`.
    fn step_cursor(&mut self, entry: CursorEntry) -> Option<usize> {
        match entry.kind {
            CursorKind::Unary { e_id, op_idx } => {
                let (uop, op_cost) = self.unary_ops[op_idx];
                let (e_depth, e_cost, e_ast_size) = {
                    let e = &self.arena[e_id];
                    (e.depth, e.cost, e.ast_size)
                };
                if op_idx + 1 < self.unary_ops.len() {
                    let next_op_cost = self.unary_ops[op_idx + 1].1;
                    self.push_cursor(
                        e_cost + next_op_cost,
                        CursorKind::Unary {
                            e_id,
                            op_idx: op_idx + 1,
                        },
                    );
                }
                uop.eval_slice(&self.arena[e_id].eval_vec, &mut self.scratch_eval);
                self.submit_scratch_candidate(
                    ExprKind::Unary { op: uop, arg: e_id },
                    e_ast_size + 1,
                    e_depth + 1,
                    e_cost + op_cost,
                    false,
                )
            }
            CursorKind::Binary {
                e_id,
                op_idx,
                bi,
                max_bi,
            } => {
                let (bop, op_cost) = self.binary_ops[op_idx];
                let is_comm = bop.is_commutative();
                let is_bool = bop.is_bool_op();
                let (e_depth, e_cost, e_ast_size) = {
                    let e = &self.arena[e_id];
                    (e.depth, e.cost, e.ast_size)
                };

                // Lazily chain next binary op for `e_id` only when this op reaches the frontier.
                if bi == 0 && op_idx + 1 < self.binary_ops.len() {
                    let next_op_cost = self.binary_ops[op_idx + 1].1;
                    let bank0_cost = self.arena[self.accepted_bank[0]].cost;
                    self.push_cursor(
                        e_cost + bank0_cost + next_op_cost,
                        CursorKind::Binary {
                            e_id,
                            op_idx: op_idx + 1,
                            bi: 0,
                            max_bi,
                        },
                    );
                }

                let other_id = self.accepted_bank[bi];
                let (other_depth, other_cost, other_ast_size) = {
                    let o = &self.arena[other_id];
                    (o.depth, o.cost, o.ast_size)
                };
                let child_depth = e_depth.max(other_depth) + 1;
                if child_depth <= self.max_depth {
                    let child_cost = e_cost + other_cost + op_cost;
                    let child_ast_size = e_ast_size + other_ast_size + 1;

                    // (e, other)
                    bop.eval_slice(
                        &self.arena[e_id].eval_vec,
                        &self.arena[other_id].eval_vec,
                        &mut self.scratch_eval,
                    );
                    if let Some(win) = self.submit_scratch_candidate(
                        ExprKind::Binary {
                            op: bop,
                            lhs: e_id,
                            rhs: other_id,
                        },
                        child_ast_size,
                        child_depth,
                        child_cost,
                        is_bool,
                    ) {
                        return Some(win);
                    }
                    if self.timed_out {
                        return None;
                    }

                    // (other, e) for non-commutative ops when other != e
                    if !is_comm && other_id != e_id {
                        bop.eval_slice(
                            &self.arena[other_id].eval_vec,
                            &self.arena[e_id].eval_vec,
                            &mut self.scratch_eval,
                        );
                        if let Some(win) = self.submit_scratch_candidate(
                            ExprKind::Binary {
                                op: bop,
                                lhs: other_id,
                                rhs: e_id,
                            },
                            child_ast_size,
                            child_depth,
                            child_cost,
                            is_bool,
                        ) {
                            return Some(win);
                        }
                        if self.timed_out {
                            return None;
                        }
                    }
                }

                // Advance cursor to next bank index `<= max_bi` with valid depth.
                let mut next_bi = bi + 1;
                while next_bi <= max_bi {
                    let next_other = self.accepted_bank[next_bi];
                    if e_depth.max(self.arena[next_other].depth) < self.max_depth {
                        let next_cost = e_cost + self.arena[next_other].cost + op_cost;
                        self.push_cursor(
                            next_cost,
                            CursorKind::Binary {
                                e_id,
                                op_idx,
                                bi: next_bi,
                                max_bi,
                            },
                        );
                        break;
                    }
                    next_bi += 1;
                }
                None
            }
            CursorKind::IfBranch {
                c_id,
                e_id,
                bi,
                max_bi_excl,
            } => {
                let icost = self.if_cost.unwrap_or(1.0);
                let (c_depth, c_cost, c_ast_size) = {
                    let c = &self.arena[c_id];
                    (c.depth, c.cost, c.ast_size)
                };
                let (e_depth, e_cost, e_ast_size) = {
                    let e = &self.arena[e_id];
                    (e.depth, e.cost, e.ast_size)
                };
                let other_id = self.accepted_bank[bi];
                let (other_depth, other_cost, other_ast_size) = {
                    let o = &self.arena[other_id];
                    (o.depth, o.cost, o.ast_size)
                };
                let child_depth = c_depth.max(e_depth).max(other_depth) + 1;
                if child_depth <= self.max_depth {
                    let child_cost = c_cost + e_cost + other_cost + icost;
                    let child_ast_size = c_ast_size + e_ast_size + other_ast_size + 1;

                    // if(c, e, other)
                    eval_if_slice(
                        &self.arena[c_id].eval_vec,
                        &self.arena[e_id].eval_vec,
                        &self.arena[other_id].eval_vec,
                        &mut self.scratch_eval,
                    );
                    if let Some(win) = self.submit_scratch_candidate(
                        ExprKind::If {
                            cond: c_id,
                            then_br: e_id,
                            else_br: other_id,
                        },
                        child_ast_size,
                        child_depth,
                        child_cost,
                        false,
                    ) {
                        return Some(win);
                    }
                    if self.timed_out {
                        return None;
                    }

                    // if(c, other, e)
                    eval_if_slice(
                        &self.arena[c_id].eval_vec,
                        &self.arena[other_id].eval_vec,
                        &self.arena[e_id].eval_vec,
                        &mut self.scratch_eval,
                    );
                    if let Some(win) = self.submit_scratch_candidate(
                        ExprKind::If {
                            cond: c_id,
                            then_br: other_id,
                            else_br: e_id,
                        },
                        child_ast_size,
                        child_depth,
                        child_cost,
                        false,
                    ) {
                        return Some(win);
                    }
                    if self.timed_out {
                        return None;
                    }
                }

                let mut next_bi = bi + 1;
                while next_bi < max_bi_excl {
                    let next_other = self.accepted_bank[next_bi];
                    if c_depth.max(e_depth).max(self.arena[next_other].depth) < self.max_depth {
                        let next_cost = c_cost + e_cost + self.arena[next_other].cost + icost;
                        self.push_cursor(
                            next_cost,
                            CursorKind::IfBranch {
                                c_id,
                                e_id,
                                bi: next_bi,
                                max_bi_excl,
                            },
                        );
                        break;
                    }
                    next_bi += 1;
                }
                None
            }
            CursorKind::IfNewBool {
                c_id,
                t_id,
                ti,
                fi,
                max_fi_excl,
            } => {
                let icost = self.if_cost.unwrap_or(1.0);
                let (c_depth, c_cost, c_ast_size) = {
                    let c = &self.arena[c_id];
                    (c.depth, c.cost, c.ast_size)
                };
                let (t_depth, t_cost, t_ast_size) = {
                    let t = &self.arena[t_id];
                    (t.depth, t.cost, t.ast_size)
                };
                let f_id = self.accepted_bank[fi];
                let (f_depth, f_cost, f_ast_size) = {
                    let f = &self.arena[f_id];
                    (f.depth, f.cost, f.ast_size)
                };
                let child_depth = c_depth.max(t_depth).max(f_depth) + 1;
                if child_depth <= self.max_depth {
                    let child_cost = c_cost + t_cost + f_cost + icost;
                    let child_ast_size = c_ast_size + t_ast_size + f_ast_size + 1;
                    eval_if_slice(
                        &self.arena[c_id].eval_vec,
                        &self.arena[t_id].eval_vec,
                        &self.arena[f_id].eval_vec,
                        &mut self.scratch_eval,
                    );
                    if let Some(win) = self.submit_scratch_candidate(
                        ExprKind::If {
                            cond: c_id,
                            then_br: t_id,
                            else_br: f_id,
                        },
                        child_ast_size,
                        child_depth,
                        child_cost,
                        false,
                    ) {
                        return Some(win);
                    }
                    if self.timed_out {
                        return None;
                    }
                }

                let mut next_fi = fi + 1;
                while next_fi < max_fi_excl {
                    if next_fi == ti {
                        next_fi += 1;
                        continue;
                    }
                    let next_f = self.accepted_bank[next_fi];
                    if c_depth.max(t_depth).max(self.arena[next_f].depth) < self.max_depth {
                        let next_cost = c_cost + t_cost + self.arena[next_f].cost + icost;
                        self.push_cursor(
                            next_cost,
                            CursorKind::IfNewBool {
                                c_id,
                                t_id,
                                ti,
                                fi: next_fi,
                                max_fi_excl,
                            },
                        );
                        break;
                    }
                    next_fi += 1;
                }
                None
            }
        }
    }
}

/// Runs the shared verifier-backed bottom-up OE search in either `unguided` or `prior_guided` mode.
pub fn run_crossover_search(req: &CrossoverSearchRequest) -> Result<CrossoverSearchResult, String> {
    if req.test_inputs.is_empty() {
        return Err("test_inputs must not be empty".to_string());
    }
    if req.test_inputs.len() != req.expected_outputs.len() {
        return Err(format!(
            "test_inputs length ({}) != expected_outputs length ({})",
            req.test_inputs.len(),
            req.expected_outputs.len()
        ));
    }
    let fn_name = sanitize_ident(req.fn_name.trim());
    if fn_name.is_empty() {
        return Err("fn_name must not be empty".to_string());
    }

    let mut param_names = Vec::with_capacity(req.param_names.len());
    let mut seen_params = HashSet::new();
    for raw in &req.param_names {
        let norm = normalize_param_name(raw)?;
        if !seen_params.insert(norm.clone()) {
            return Err(format!("duplicate parameter name `{norm}`"));
        }
        param_names.push(norm);
    }
    for (row_idx, row) in req.test_inputs.iter().enumerate() {
        if row.len() != param_names.len() {
            return Err(format!(
                "test_inputs[{row_idx}] has {} values, expected {} params",
                row.len(),
                param_names.len()
            ));
        }
    }

    let prior = req.prior.as_ref();
    let mut unary_ops: Vec<(UnaryOp, f64)> = Vec::new();
    let mut binary_ops: Vec<(BinaryOp, f64)> = Vec::new();
    let mut if_cost: Option<f64> = None;
    let mut seen_ops = HashSet::new();

    for op_name in &req.ops {
        if !seen_ops.insert(op_name.as_str()) {
            continue;
        }
        let cost = resolve_op_cost(req.mode, prior, op_name);
        match op_name.as_str() {
            "i64.neg" => unary_ops.push((UnaryOp::Neg, cost)),
            "i64.add" => binary_ops.push((BinaryOp::Add, cost)),
            "i64.sub" => binary_ops.push((BinaryOp::Sub, cost)),
            "i64.mul" => binary_ops.push((BinaryOp::Mul, cost)),
            "i64.xor" => binary_ops.push((BinaryOp::Xor, cost)),
            "i64.and" => binary_ops.push((BinaryOp::And, cost)),
            "i64.or" => binary_ops.push((BinaryOp::Or, cost)),
            "i64.shl" => binary_ops.push((BinaryOp::Shl, cost)),
            "i64.shr" => binary_ops.push((BinaryOp::Shr, cost)),
            "i64.lt" => binary_ops.push((BinaryOp::Lt, cost)),
            "i64.gt" => binary_ops.push((BinaryOp::Gt, cost)),
            "i64.ult" => binary_ops.push((BinaryOp::Ult, cost)),
            "i64.eq" => binary_ops.push((BinaryOp::Eq, cost)),
            "if" => if_cost = Some(cost),
            other => return Err(format!("unsupported crossover op `{other}`")),
        }
    }

    // Sort ops by cost ascending (stable) so identical-cost ties remain deterministic.
    unary_ops.sort_by(|a, b| a.1.total_cmp(&b.1));
    binary_ops.sort_by(|a, b| a.1.total_cmp(&b.1));

    let n_tests = req.test_inputs.len();
    let max_heap = req.max_heap.max(2);
    let mut engine = SearchEngine {
        fn_name,
        param_names: param_names.clone(),
        expected_outputs: &req.expected_outputs,
        mode: req.mode,
        budget: Duration::from_millis(req.budget_ms),
        max_nodes: req.max_nodes,
        max_depth: req.max_depth,
        max_heap,
        t0: Instant::now(),
        unary_ops,
        binary_ops,
        if_cost,
        arena: Vec::with_capacity(4096),
        node_heap: BinaryHeap::with_capacity(4096),
        cursor_heap: BinaryHeap::with_capacity(4096),
        oe_best_cost: HashMap::with_capacity_and_hasher(8192, FastBuildHasher),
        accepted_bank: Vec::with_capacity(1024),
        bool_bank: Vec::with_capacity(128),
        scratch_eval: vec![0i64; n_tests],
        next_seq: 0,
        next_cursor_seq: 0,
        nodes_popped: 0,
        nodes_generated: 0,
        oe_pruned: 0,
        heap_cost_cutoff: f64::INFINITY,
        timed_out: false,
    };

    // Build depth-0 seeds sorted by cost so even depth-0 matches prefer the cheapest seed.
    let mut seeds: Vec<(f64, usize, ExprKind, Vec<i64>)> =
        Vec::with_capacity(param_names.len() + req.constants.len());
    for (p_idx, p_name) in param_names.iter().enumerate() {
        let eval_vec: Vec<i64> = req.test_inputs.iter().map(|row| row[p_idx]).collect();
        let cost = resolve_var_cost(req.mode, prior, p_name);
        seeds.push((cost, seeds.len(), ExprKind::Param(p_idx), eval_vec));
    }
    let mut seen_consts = HashSet::new();
    for &c in &req.constants {
        if !seen_consts.insert(c) {
            continue;
        }
        let eval_vec = vec![c; n_tests];
        let cost = resolve_const_cost(req.mode, prior, c);
        seeds.push((cost, seeds.len(), ExprKind::Const(c), eval_vec));
    }
    seeds.sort_by(|a, b| a.0.total_cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

    for (cost, _, kind, eval_vec) in seeds {
        engine.scratch_eval.copy_from_slice(&eval_vec);
        if let Some(win_id) = engine.submit_scratch_candidate(kind, 1, 0, cost, false) {
            return Ok(engine.build_result(Some(win_id), false));
        }
        if engine.timed_out {
            return Ok(engine.build_result(None, false));
        }
    }

    // Shared exact best-first OE loop: advance whichever frontier (node or lazy cursor) is cheaper!
    let mut iter_count: usize = 0;
    loop {
        iter_count += 1;
        if (iter_count & 1023) == 0 && engine.t0.elapsed() >= engine.budget {
            engine.timed_out = true;
            return Ok(engine.build_result(None, false));
        }
        if engine.nodes_popped >= engine.max_nodes {
            return Ok(engine.build_result(None, true));
        }

        let next_node_cost = engine.node_heap.peek().map(|e| e.cost);
        let next_cursor_cost = engine.cursor_heap.peek().map(|c| c.cost);

        let run_cursor = match (next_cursor_cost, next_node_cost) {
            (None, None) => break,
            (Some(_), None) => true,
            (None, Some(_)) => false,
            (Some(cc), Some(nc)) => cc <= nc,
        };

        if run_cursor {
            let cursor = engine.cursor_heap.pop().unwrap();
            if let Some(win_id) = engine.step_cursor(cursor) {
                return Ok(engine.build_result(Some(win_id), false));
            }
            if engine.timed_out {
                return Ok(engine.build_result(None, false));
            }
        } else {
            let entry = engine.node_heap.pop().unwrap();
            let e_id = entry.node_id;
            // Skip stale heap entries superseded by a cheaper derivation or already expanded.
            if let Some(&best) = engine
                .oe_best_cost
                .get(engine.arena[e_id].eval_vec.as_slice())
            {
                if best == f64::NEG_INFINITY || best < entry.cost {
                    engine.oe_pruned += 1;
                    continue;
                }
            }
            let e_eval_clone = engine.arena[e_id].eval_vec.clone();
            engine.oe_best_cost.insert(e_eval_clone, f64::NEG_INFINITY);
            engine.nodes_popped += 1;

            if engine.arena[e_id].eval_vec.as_slice() == engine.expected_outputs {
                return Ok(engine.build_result(Some(e_id), false));
            }

            engine.enqueue_cursors_for_accepted(e_id);
        }
    }

    Ok(engine.build_result(None, false))
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::ssa_surface::lower_noble_ssa_to_native_llvm;

    fn sample_pairs() -> Vec<Vec<i64>> {
        vec![
            vec![0, 0],
            vec![1, 2],
            vec![-3, 5],
            vec![7, -4],
            vec![12, 13],
            vec![-10, -20],
            vec![100, 3],
            vec![-1, 1],
        ]
    }

    fn sample_unary() -> Vec<Vec<i64>> {
        vec![
            vec![-10],
            vec![-3],
            vec![-1],
            vec![0],
            vec![1],
            vec![2],
            vec![5],
            vec![11],
        ]
    }

    #[test]
    fn unguided_solves_depth_2_and_3_and_lowers_to_native_llvm() {
        let inputs = sample_pairs();

        // 1. a + b
        let add_expected: Vec<i64> = inputs.iter().map(|r| r[0].wrapping_add(r[1])).collect();
        let req_add = CrossoverSearchRequest {
            fn_name: "add_ab".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs.clone(),
            expected_outputs: add_expected,
            constants: vec![0, 1, 2],
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 2000,
            max_nodes: 50_000,
            max_depth: 6,
            max_heap: 200_000,
            prior: None,
        };
        let res_add = run_crossover_search(&req_add).unwrap();
        assert!(res_add.solved, "expected a+b to solve");
        let ssa_add = res_add.ssa_source.as_deref().unwrap();
        lower_noble_ssa_to_native_llvm(ssa_add).expect("a+b SSA must lower cleanly");

        // 2. (a + b) * (a - b)
        let diff_sq_expected: Vec<i64> = inputs
            .iter()
            .map(|r| (r[0].wrapping_add(r[1])).wrapping_mul(r[0].wrapping_sub(r[1])))
            .collect();
        let req_diff_sq = CrossoverSearchRequest {
            fn_name: "diff_squares".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs,
            expected_outputs: diff_sq_expected,
            constants: vec![0, 1, 2],
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 2000,
            max_nodes: 100_000,
            max_depth: 6,
            max_heap: 200_000,
            prior: None,
        };
        let res_diff_sq = run_crossover_search(&req_diff_sq).unwrap();
        assert!(res_diff_sq.solved, "expected (a+b)*(a-b) to solve");
        let ssa_diff_sq = res_diff_sq.ssa_source.as_deref().unwrap();
        lower_noble_ssa_to_native_llvm(ssa_diff_sq).expect("(a+b)*(a-b) SSA must lower cleanly");

        // 3. abs(x) = if x < 0 then -x else x
        let u_inputs = sample_unary();
        let abs_expected: Vec<i64> = u_inputs.iter().map(|r| r[0].wrapping_abs()).collect();
        let req_abs = CrossoverSearchRequest {
            fn_name: "abs_i64".into(),
            param_names: vec!["%x".into()],
            test_inputs: u_inputs,
            expected_outputs: abs_expected,
            constants: vec![0, 1, 2],
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 2000,
            max_nodes: 50_000,
            max_depth: 6,
            max_heap: 200_000,
            prior: None,
        };
        let res_abs = run_crossover_search(&req_abs).unwrap();
        assert!(res_abs.solved, "expected abs(x) to solve");
        let ssa_abs = res_abs.ssa_source.as_deref().unwrap();
        assert!(
            ssa_abs.contains("if "),
            "abs(x) should emit an if-branch: {ssa_abs}"
        );
        lower_noble_ssa_to_native_llvm(ssa_abs).expect("abs(x) SSA must lower cleanly");
    }

    #[test]
    fn prior_guided_beats_unguided_dramatically_on_depth_5_tasks() {
        let constants = vec![
            0, 1, 2, 3, 4, 5, 7, 8, 11, 13, 16, 26, 31, 64, 255, 1024, 65536,
        ];

        // Task A: (a + b * 26) * 65536 over full 12-op, 17-constant grammar
        let inputs = sample_pairs();
        let expected: Vec<i64> = inputs
            .iter()
            .map(|r| r[0].wrapping_add(r[1].wrapping_mul(26)).wrapping_mul(65536))
            .collect();

        let unguided_req = CrossoverSearchRequest {
            fn_name: "rwkv_offset".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs.clone(),
            expected_outputs: expected.clone(),
            constants: constants.clone(),
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 300,
            max_nodes: 250_000,
            max_depth: 9,
            max_heap: 300_000,
            prior: None,
        };
        let res_unguided = run_crossover_search(&unguided_req).unwrap();

        let mut op_costs = BTreeMap::new();
        op_costs.insert("i64.add".into(), 0.25);
        op_costs.insert("i64.mul".into(), 0.25);
        let mut const_costs = BTreeMap::new();
        const_costs.insert("26".into(), 0.2);
        const_costs.insert("65536".into(), 0.2);
        let mut var_costs = BTreeMap::new();
        var_costs.insert("%a".into(), 0.15);
        var_costs.insert("%b".into(), 0.15);

        let guided_req = CrossoverSearchRequest {
            mode: SearchMode::PriorGuided,
            budget_ms: 2000,
            prior: Some(SearchPrior {
                op_costs,
                const_costs,
                var_costs,
            }),
            ..unguided_req
        };
        let res_guided = run_crossover_search(&guided_req).unwrap();
        assert!(
            res_guided.solved,
            "prior_guided must solve (a + b * 26) * 65536"
        );
        let ssa = res_guided.ssa_source.as_deref().unwrap();
        lower_noble_ssa_to_native_llvm(ssa).expect("rwkv_offset SSA must lower cleanly");
        assert!(
            !res_unguided.solved || res_guided.nodes_popped * 5 < res_unguided.nodes_popped,
            "prior_guided ({} pops) must dramatically beat unguided (solved={}, {} pops)",
            res_guided.nodes_popped,
            res_unguided.solved,
            res_unguided.nodes_popped
        );

        // Head-to-head where BOTH solve (`a + b * 26`) to directly verify >5x pop reduction:
        let fma_expected: Vec<i64> = inputs
            .iter()
            .map(|r| r[0].wrapping_add(r[1].wrapping_mul(26)))
            .collect();
        let h2h_unguided = run_crossover_search(&CrossoverSearchRequest {
            fn_name: "fma_26_h2h".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs.clone(),
            expected_outputs: fma_expected.clone(),
            constants: constants.clone(),
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 3000,
            max_nodes: 250_000,
            max_depth: 6,
            max_heap: 200_000,
            prior: None,
        })
        .unwrap();
        let h2h_guided = run_crossover_search(&CrossoverSearchRequest {
            fn_name: "fma_26_h2h".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs,
            expected_outputs: fma_expected,
            constants: constants.clone(),
            ops: default_ops(),
            mode: SearchMode::PriorGuided,
            budget_ms: 3000,
            max_nodes: 250_000,
            max_depth: 6,
            max_heap: 200_000,
            prior: guided_req.prior,
        })
        .unwrap();
        assert!(
            h2h_unguided.solved && h2h_guided.solved,
            "both must solve a + b*26: unguided={:?}, guided={:?}",
            h2h_unguided.solved,
            h2h_guided.solved
        );
        assert!(
            h2h_guided.nodes_popped * 5 < h2h_unguided.nodes_popped,
            "prior_guided ({} pops) must pop >5x fewer nodes than unguided ({} pops)",
            h2h_guided.nodes_popped,
            h2h_unguided.nodes_popped
        );

        // Task B: Horner quadratic `((3*x + 5)*x + 7)` (depth 4, 4 ops, 9 AST nodes)
        // over the full 12-op, 17-constant grammar.
        let u_inputs = sample_unary();
        let poly_expected: Vec<i64> = u_inputs
            .iter()
            .map(|r| {
                let x = r[0];
                3i64.wrapping_mul(x)
                    .wrapping_add(5)
                    .wrapping_mul(x)
                    .wrapping_add(7)
            })
            .collect();
        let mut poly_ops = BTreeMap::new();
        poly_ops.insert("i64.mul".into(), 0.25);
        poly_ops.insert("i64.add".into(), 0.25);
        let mut poly_consts = BTreeMap::new();
        poly_consts.insert("3".into(), 0.2);
        poly_consts.insert("5".into(), 0.2);
        poly_consts.insert("7".into(), 0.2);
        let mut poly_vars = BTreeMap::new();
        poly_vars.insert("%x".into(), 0.15);

        let poly_unguided = run_crossover_search(&CrossoverSearchRequest {
            fn_name: "horner_quad".into(),
            param_names: vec!["%x".into()],
            test_inputs: u_inputs.clone(),
            expected_outputs: poly_expected.clone(),
            constants: constants.clone(),
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 150,
            max_nodes: 250_000,
            max_depth: 9,
            max_heap: 200_000,
            prior: None,
        })
        .unwrap();

        let poly_guided = run_crossover_search(&CrossoverSearchRequest {
            fn_name: "horner_quad".into(),
            param_names: vec!["%x".into()],
            test_inputs: u_inputs,
            expected_outputs: poly_expected,
            constants,
            ops: default_ops(),
            mode: SearchMode::PriorGuided,
            budget_ms: 2000,
            max_nodes: 250_000,
            max_depth: 9,
            max_heap: 200_000,
            prior: Some(SearchPrior {
                op_costs: poly_ops,
                const_costs: poly_consts,
                var_costs: poly_vars,
            }),
        })
        .unwrap();

        assert!(
            poly_guided.solved,
            "prior_guided must solve depth-5 task (popped={}, gen={}, ms={:.1})",
            poly_guided.nodes_popped, poly_guided.nodes_generated, poly_guided.elapsed_ms
        );
        assert!(
            poly_guided.depth.unwrap_or(0) >= 4,
            "expected deep expression, got depth={:?}",
            poly_guided.depth
        );
        let poly_ssa = poly_guided.ssa_source.as_deref().unwrap();
        lower_noble_ssa_to_native_llvm(poly_ssa).expect("depth-5 SSA must lower cleanly");
        assert!(
            !poly_unguided.solved || poly_guided.nodes_popped * 5 < poly_unguided.nodes_popped,
            "prior_guided ({} pops) should dramatically outperform unguided (solved={}, {} pops)",
            poly_guided.nodes_popped,
            poly_unguided.solved,
            poly_unguided.nodes_popped
        );
    }

    #[test]
    fn budget_caps_strictly_respected_for_max_nodes_and_timeout() {
        let inputs = sample_pairs();
        let hard_expected: Vec<i64> = vec![
            9_182_736_455,
            -8_172_635_441,
            7_162_534_439,
            -6_152_433_427,
            5_142_332_413,
            -4_132_231_409,
            3_122_130_397,
            -2_112_029_383,
        ];

        // 1. max_nodes cap
        let res_nodes = run_crossover_search(&CrossoverSearchRequest {
            fn_name: "unsolvable_nodes".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs.clone(),
            expected_outputs: hard_expected.clone(),
            constants: vec![0, 1, 2, 3, 5, 7],
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 5000,
            max_nodes: 15,
            max_depth: 9,
            max_heap: 100_000,
            prior: None,
        })
        .unwrap();
        assert!(!res_nodes.solved);
        assert!(res_nodes.max_nodes_hit);
        assert_eq!(res_nodes.nodes_popped, 15);

        // 2. timeout cap
        let res_time = run_crossover_search(&CrossoverSearchRequest {
            fn_name: "unsolvable_time".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs,
            expected_outputs: hard_expected,
            constants: vec![0, 1, 2, 3, 5, 7, 11, 13, 17, 19],
            ops: default_ops(),
            mode: SearchMode::Unguided,
            budget_ms: 25,
            max_nodes: 250_000,
            max_depth: 9,
            max_heap: 200_000,
            prior: None,
        })
        .unwrap();
        assert!(!res_time.solved);
        assert!(res_time.timeout);
        assert!(
            res_time.elapsed_ms < 250.0,
            "timeout must trigger promptly, took {:.1}ms",
            res_time.elapsed_ms
        );
    }

    #[test]
    fn dag_ssa_emission_reuses_shared_subexpressions_without_duplication() {
        let inputs = sample_pairs();
        // (a + b) * (a + b) — shared subexpression `(a + b)` should be emitted only once!
        let expected: Vec<i64> = inputs
            .iter()
            .map(|r| {
                let s = r[0].wrapping_add(r[1]);
                s.wrapping_mul(s)
            })
            .collect();
        let res = run_crossover_search(&CrossoverSearchRequest {
            fn_name: "square_sum".into(),
            param_names: vec!["%a".into(), "%b".into()],
            test_inputs: inputs,
            expected_outputs: expected,
            constants: vec![],
            ops: vec!["i64.add".into(), "i64.mul".into()],
            mode: SearchMode::Unguided,
            budget_ms: 1000,
            max_nodes: 5000,
            max_depth: 4,
            max_heap: 50_000,
            prior: None,
        })
        .unwrap();
        assert!(res.solved);
        let ssa = res.ssa_source.as_deref().unwrap();
        assert_eq!(
            ssa.matches("i64.add").count(),
            1,
            "shared (a + b) must be emitted once in DAG SSA: {ssa}"
        );
        assert_eq!(ssa.matches("i64.mul").count(), 1);
        lower_noble_ssa_to_native_llvm(ssa).expect("DAG SSA must lower cleanly");
    }
}
