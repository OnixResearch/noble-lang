#![forbid(unsafe_code)]
//! Host-Wrapper DAG-Parallel `NoStdLeanKernel` Execution & `Schedule::Chaos` Determinism Parity
//! (`D7` — `noble-witness-check`).
//!
//! Architecture & TCB Invariants:
//! - Keeps `noble-verify-core` strictly single-threaded `#![no_std]` with ZERO edits and ZERO
//!   additional Cargo dependencies (`std::thread::scope` + `std::sync::{Condvar, Mutex}` only).
//! - Borrows `&BaseEnvCheckpoint` (which owns the frozen `FrozenExprArena`, `FrozenLevelArena`,
//!   `ExportDag`, and pre-verified caches) immutably across scoped worker threads with ZERO cloning.
//! - Instantiates a fresh per-task/per-declaration `NoStdLeanKernel::new()` with a strictly
//!   per-declaration `KernelCheckLimits` budget (ZERO shared step counters across threads, so
//!   `jobs = 1`, `jobs = N`, and `Schedule::Chaos` produce bit-for-bit identical verdicts, limits,
//!   error codes, and digests).
//! - Explicitly enforces `independent_kernel_verified: false` (`SCOPE_CARD.md:38`) via the
//!   zero-sized marker type [`NotIndependentKernelVerified`] (compile-time unrepresentable to set
//!   `true` — Inv #15, #16).
//! - Sequential-order error determinism: once any item at canonical index `f` fails, no item
//!   `>= f` is started while items `< f` still complete so the lowest-index failure ALWAYS decides
//!   the batch outcome regardless of thread scheduling or `Schedule::Chaos` seed.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::sync::{Condvar, Mutex};
use std::time::Duration;

use noble_pcc::pqc_lms::encode_hex;
use noble_verify_core::binary_delta_export::{
    MAX_DELTA_WIRE_BYTES,
};
use noble_verify_ext::encode_delta_from_dag;
use noble_verify_core::lean_kernel_nostd::{
    check_export_dag_kernel, BaseEnvCheckpoint, DeltaVerifyPolicy, KernelCheckLimits,
    NoStdKernelError, E_KERNEL_CYCLIC_DECL, E_KERNEL_DECL_LIMIT_EXCEEDED, E_KERNEL_FUEL_EXHAUSTED,
    E_KERNEL_UNKNOWN_CONST,
};
use noble_verify_core::option_b_dag::{
    ExportDag, ExportDecl, ExportDeclDetail, ExportExpr, ExportRecRule, OptionBNoStdExprAst,
    NOSTD_PERMITTED_AXIOMS,
};
use noble_verify_core::ports::{NoStdLeanKernel, NOSTD_LEAN_KERNEL_ID};
use serde::Serialize;

/// Schema identifier for host-wrapped DAG-parallel `NoStdLeanKernel` verdicts.
pub const PARALLEL_KERNEL_VERDICT_SCHEMA: &str = "noble-witness-check-parallel-kernel/v1";

/// Domain separation tag for per-item deterministic digest inside [`ParallelKernelVerdict`].
pub const PARALLEL_ITEM_DIGEST_DOMAIN: &str = "noble-witness-parallel-item/v1";

/// Domain separation tag for overall deterministic verdict digest inside [`ParallelKernelVerdict`].
pub const PARALLEL_VERDICT_DIGEST_DOMAIN: &str = "noble-witness-parallel-verdict/v1";

/// Hard upper bound on scoped host worker threads for a single parallel check.
pub const MAX_PARALLEL_JOBS: usize = 64;

/// Hard upper bound on per-item artificial pause under [`Schedule::Chaos`] (50 ms).
pub const MAX_CHAOS_PAUSE_MICROS: u64 = 50_000;

/// Denial code: invalid parallel checker configuration (`jobs == 0`, `jobs > MAX_PARALLEL_JOBS`,
/// excessive chaos pause, empty DAG, or invalid dependency edge).
pub const E_PARALLEL_INVALID_CONFIG: &str = "E_PARALLEL_INVALID_CONFIG";

// Compile-time proof that `BaseEnvCheckpoint` (owning `FrozenExprArena`) and `ExportDag` can be
// shared read-only across `std::thread::scope` worker threads with ZERO `unsafe` and ZERO cloning.
const fn assert_sync<T: Sync>() {}
const _: () = {
    assert_sync::<BaseEnvCheckpoint>();
    assert_sync::<ExportDag>();
};

/// Zero-sized compile-time witness making `independent_kernel_verified: true` UNREPRESENTABLE
/// (`SCOPE_CARD.md:38`, Inv #15, #16).
///
/// Always serializes as JSON boolean `false` and implements ZERO `Deserialize`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotIndependentKernelVerified;

impl NotIndependentKernelVerified {
    pub const fn as_bool(self) -> bool {
        false
    }
}

impl Serialize for NotIndependentKernelVerified {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_bool(false)
    }
}

/// Deterministic scheduling policy for the host DAG-parallel checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Schedule {
    /// Always pick the lowest ready canonical item index (strictly sequential when `jobs == 1`).
    Fifo,
    /// Deterministically shuffle ready-item selection using `seed`, optionally sleep up to
    /// `max_pause_micros` before checking each item, and wake all idle workers on every transition.
    Chaos { seed: u64, max_pause_micros: u64 },
}

/// Explicit host execution configuration for DAG-parallel `NoStdLeanKernel` checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParallelCheckConfig {
    pub jobs: usize,
    pub schedule: Schedule,
}

impl ParallelCheckConfig {
    pub const fn fifo(jobs: usize) -> Self {
        Self {
            jobs,
            schedule: Schedule::Fifo,
        }
    }

    pub const fn chaos(jobs: usize, seed: u64, max_pause_micros: u64) -> Self {
        Self {
            jobs,
            schedule: Schedule::Chaos {
                seed,
                max_pause_micros,
            },
        }
    }
}

/// Fail-closed deterministic error returned by DAG-parallel `NoStdLeanKernel` checks.
///
/// Always identifies the lowest-index failing item in canonical DAG order, independent of thread
/// count or `Schedule::Chaos` interleaving.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParallelKernelError {
    pub failing_index: usize,
    pub failing_root: String,
    pub code: &'static str,
    pub message: String,
}

impl ParallelKernelError {
    pub fn new(
        failing_index: usize,
        failing_root: impl Into<String>,
        code: &'static str,
        message: impl Into<String>,
    ) -> Self {
        Self {
            failing_index,
            failing_root: failing_root.into(),
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ParallelKernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (item #{} `{}`): {}",
            self.code, self.failing_index, self.failing_root, self.message
        )
    }
}

impl std::error::Error for ParallelKernelError {}

/// One `NLD1` binary Merkle-delta verification task scheduled against a shared `&BaseEnvCheckpoint`
/// (which owns the frozen `FrozenExprArena`).
#[derive(Clone, Debug)]
pub struct ParallelDeltaTask<'a> {
    /// Human-readable canonical task label (e.g. target root or symbol identifier).
    pub label: String,
    /// Raw `NLD1` wire payload bytes.
    pub delta_bytes: &'a [u8],
    /// Optional required monomorphic theorem root inside the post-delta environment.
    pub target_root: Option<String>,
    /// Optional consumer-owned expected theorem statement AST for `target_root`.
    pub expected_statement: Option<OptionBNoStdExprAst>,
    /// Maximum accepted `NLD1` wire length for this task.
    pub max_wire_bytes: usize,
    /// Strictly prior task indices (`dep < self_idx`) that must succeed before this task starts.
    pub deps: Vec<usize>,
}

impl<'a> ParallelDeltaTask<'a> {
    pub fn new(
        label: impl Into<String>,
        delta_bytes: &'a [u8],
        target_root: Option<String>,
        expected_statement: Option<OptionBNoStdExprAst>,
        deps: Vec<usize>,
    ) -> Self {
        Self {
            label: label.into(),
            delta_bytes,
            target_root,
            expected_statement,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            deps,
        }
    }
}

/// Sealed per-item deterministic check result inside [`ParallelKernelVerdict`] (`Serialize` ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParallelItemVerdict {
    index: usize,
    root_name: String,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    steps_used: u64,
    expr_nodes_allocated: usize,
    axioms_used: Vec<String>,
    item_digest_blake3: String,
}

impl ParallelItemVerdict {
    pub const fn index(&self) -> usize {
        self.index
    }
    pub fn root_name(&self) -> &str {
        &self.root_name
    }
    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }
    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }
    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }
    pub const fn expr_nodes_allocated(&self) -> usize {
        self.expr_nodes_allocated
    }
    pub fn axioms_used(&self) -> &[String] {
        &self.axioms_used
    }
    pub fn item_digest_blake3(&self) -> &str {
        &self.item_digest_blake3
    }
}

/// Sealed deterministic verdict minted ONLY by [`check_delta_dag_parallel`],
/// [`check_export_dag_parallel`], or [`check_ndjson_batch_against_base_parallel`]
/// (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`).
///
/// Intentionally omits `jobs`, `schedule`, and wall-clock timings so `jobs = 1`, `jobs = N`, and
/// `Schedule::Chaos` produce bit-for-bit identical [`ParallelKernelVerdict`] values and digests.
/// `independent_kernel_verified` is [`NotIndependentKernelVerified`] (always `false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParallelKernelVerdict {
    schema: &'static str,
    kernel_id: &'static str,
    independent_kernel_verified: NotIndependentKernelVerified,
    checked_items: usize,
    total_checked_decls: usize,
    total_checked_theorems: usize,
    total_checked_defs: usize,
    total_steps_used: u64,
    axioms_used: Vec<String>,
    verdict_blake3: String,
    items: Vec<ParallelItemVerdict>,
}

impl ParallelKernelVerdict {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn kernel_id(&self) -> &'static str {
        self.kernel_id
    }
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified.as_bool()
    }
    pub const fn checked_items(&self) -> usize {
        self.checked_items
    }
    pub const fn total_checked_decls(&self) -> usize {
        self.total_checked_decls
    }
    pub const fn total_checked_theorems(&self) -> usize {
        self.total_checked_theorems
    }
    pub const fn total_checked_defs(&self) -> usize {
        self.total_checked_defs
    }
    pub const fn total_steps_used(&self) -> u64 {
        self.total_steps_used
    }
    pub fn axioms_used(&self) -> &[String] {
        &self.axioms_used
    }
    pub fn verdict_blake3(&self) -> &str {
        &self.verdict_blake3
    }
    pub fn items(&self) -> &[ParallelItemVerdict] {
        &self.items
    }
}

// ============================================================================
// Deterministic PRNG & Scoped DAG Scheduler (Zero External Crates)
// ============================================================================

fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn validate_config_and_limits(
    config: ParallelCheckConfig,
    limits: KernelCheckLimits,
) -> Result<(), ParallelKernelError> {
    let ParallelCheckConfig { jobs, schedule } = config;
    if jobs == 0 || jobs > MAX_PARALLEL_JOBS {
        return Err(ParallelKernelError::new(
            0,
            "<config>",
            E_PARALLEL_INVALID_CONFIG,
            format!("jobs must be in 1..={MAX_PARALLEL_JOBS}, got {jobs}"),
        ));
    }
    match schedule {
        Schedule::Fifo => {}
        Schedule::Chaos {
            seed: _,
            max_pause_micros,
        } => {
            if max_pause_micros > MAX_CHAOS_PAUSE_MICROS {
                return Err(ParallelKernelError::new(
                    0,
                    "<config>",
                    E_PARALLEL_INVALID_CONFIG,
                    format!(
                        "chaos max_pause_micros ({max_pause_micros}) exceeds cap {MAX_CHAOS_PAUSE_MICROS}"
                    ),
                ));
            }
        }
    }
    let KernelCheckLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = limits;
    if max_steps == 0 || max_depth == 0 || max_expr_nodes == 0 || max_decls == 0 {
        return Err(ParallelKernelError::new(
            0,
            "<limits>",
            E_KERNEL_FUEL_EXHAUSTED,
            "all per-declaration KernelCheckLimits budgets must be strictly positive",
        ));
    }
    Ok(())
}

struct SchedulerState<T> {
    schedule: Schedule,
    dependents: Vec<Vec<usize>>,
    pending: Vec<usize>,
    ready: BTreeSet<usize>,
    running: usize,
    first_failed: Option<usize>,
    results: Vec<Option<Result<T, NoStdKernelError>>>,
    rng_state: u64,
}

impl<T> SchedulerState<T> {
    fn new(
        item_count: usize,
        deps: &[Vec<usize>],
        schedule: Schedule,
    ) -> Result<Self, ParallelKernelError> {
        if item_count == 0 {
            return Err(ParallelKernelError::new(
                0,
                "<dag>",
                E_PARALLEL_INVALID_CONFIG,
                "parallel DAG contains zero items",
            ));
        }
        if deps.len() != item_count {
            return Err(ParallelKernelError::new(
                0,
                "<dag>",
                E_PARALLEL_INVALID_CONFIG,
                format!(
                    "deps length ({}) disagrees with item_count ({item_count})",
                    deps.len()
                ),
            ));
        }

        let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); item_count];
        let mut pending: Vec<usize> = vec![0; item_count];
        let mut ready: BTreeSet<usize> = BTreeSet::new();

        for (idx, item_deps) in deps.iter().enumerate() {
            let mut uniq: BTreeSet<usize> = BTreeSet::new();
            for &dep in item_deps {
                if dep >= idx {
                    return Err(ParallelKernelError::new(
                        idx,
                        format!("item#{idx}"),
                        E_PARALLEL_INVALID_CONFIG,
                        format!(
                            "DAG edge {idx} -> {dep} violates strict topological order (dep must be < {idx})"
                        ),
                    ));
                }
                if uniq.insert(dep) {
                    dependents[dep].push(idx);
                }
            }
            pending[idx] = uniq.len();
            if pending[idx] == 0 {
                ready.insert(idx);
            }
        }

        let mut results: Vec<Option<Result<T, NoStdKernelError>>> = Vec::with_capacity(item_count);
        for _ in 0..item_count {
            results.push(None);
        }

        let rng_state = match schedule {
            Schedule::Fifo => 0,
            Schedule::Chaos {
                seed,
                max_pause_micros: _,
            } => seed,
        };

        Ok(Self {
            schedule,
            dependents,
            pending,
            ready,
            running: 0,
            first_failed: None,
            results,
            rng_state,
        })
    }

    fn is_over(&self) -> bool {
        self.running == 0 && self.ready.is_empty()
    }

    fn take(&mut self) -> Option<(usize, Duration)> {
        if self.ready.is_empty() {
            return None;
        }
        let (idx, pause) = match self.schedule {
            Schedule::Fifo => {
                let first = self.ready.pop_first()?;
                (first, Duration::ZERO)
            }
            Schedule::Chaos {
                seed: _,
                max_pause_micros,
            } => {
                let len = self.ready.len();
                let pick_pos = (splitmix64_next(&mut self.rng_state) as usize) % len;
                let chosen = self.ready.iter().nth(pick_pos).copied()?;
                self.ready.remove(&chosen);
                let pause = if max_pause_micros == 0 {
                    Duration::ZERO
                } else {
                    let micros =
                        splitmix64_next(&mut self.rng_state) % max_pause_micros.saturating_add(1);
                    Duration::from_micros(micros)
                };
                (chosen, pause)
            }
        };
        self.running = self.running.saturating_add(1);
        Some((idx, pause))
    }

    fn report(&mut self, idx: usize, outcome: Result<T, NoStdKernelError>) {
        self.running = self.running.saturating_sub(1);
        match &outcome {
            Ok(_) => {
                for &dep_of in &self.dependents[idx] {
                    self.pending[dep_of] = self.pending[dep_of].saturating_sub(1);
                    if self.pending[dep_of] == 0 && self.first_failed.is_none_or(|f| dep_of < f) {
                        self.ready.insert(dep_of);
                    }
                }
            }
            Err(_) => {
                let f = self.first_failed.map_or(idx, |prev| prev.min(idx));
                self.first_failed = Some(f);
                let _pruned = self.ready.split_off(&f);
            }
        }
        self.results[idx] = Some(outcome);
    }
}

struct SharedScheduler<T> {
    state: Mutex<SchedulerState<T>>,
    wake: Condvar,
}

fn run_dag_scheduler<T, F>(
    item_labels: &[String],
    deps: &[Vec<usize>],
    config: ParallelCheckConfig,
    check_item: F,
) -> Result<Vec<T>, ParallelKernelError>
where
    T: Send,
    F: Fn(usize) -> Result<T, NoStdKernelError> + Sync,
{
    let item_count = item_labels.len();
    let initial = SchedulerState::new(item_count, deps, config.schedule)?;

    let mut finished = if config.jobs == 1 {
        let mut st = initial;
        while let Some((idx, pause)) = st.take() {
            if !pause.is_zero() {
                std::thread::sleep(pause);
            }
            let outcome = check_item(idx);
            st.report(idx, outcome);
        }
        st
    } else {
        let shared = SharedScheduler {
            state: Mutex::new(initial),
            wake: Condvar::new(),
        };
        let helper_count = config.jobs.saturating_sub(1);
        let worker_loop = || loop {
            let next = {
                let mut st = match shared.state.lock() {
                    Ok(g) => g,
                    Err(p) => p.into_inner(),
                };
                loop {
                    if let Some(task) = st.take() {
                        break Some(task);
                    }
                    if st.is_over() {
                        break None;
                    }
                    st = match shared.wake.wait(st) {
                        Ok(g) => g,
                        Err(p) => p.into_inner(),
                    };
                }
            };
            let Some((idx, pause)) = next else {
                break;
            };
            if !pause.is_zero() {
                std::thread::sleep(pause);
            }
            let outcome = check_item(idx);
            let mut st = match shared.state.lock() {
                Ok(g) => g,
                Err(p) => p.into_inner(),
            };
            st.report(idx, outcome);
            if st.is_over()
                || !st.ready.is_empty()
                || matches!(
                    st.schedule,
                    Schedule::Chaos {
                        seed: _,
                        max_pause_micros: _
                    }
                )
            {
                shared.wake.notify_all();
            }
        };

        std::thread::scope(|scope| {
            for _ in 0..helper_count {
                scope.spawn(worker_loop);
            }
            worker_loop();
        });

        match shared.state.into_inner() {
            Ok(st) => st,
            Err(p) => p.into_inner(),
        }
    };

    if let Some(fail_idx) = finished.first_failed {
        let label = item_labels
            .get(fail_idx)
            .cloned()
            .unwrap_or_else(|| format!("item#{fail_idx}"));
        let err = match finished.results.get_mut(fail_idx).and_then(Option::take) {
            Some(Err(e)) => e,
            Some(Ok(_)) | None => NoStdKernelError::new(
                E_PARALLEL_INVALID_CONFIG,
                "internal scheduler error: recorded failure missing error payload",
            ),
        };
        return Err(ParallelKernelError::new(
            fail_idx,
            label,
            err.code,
            err.message,
        ));
    }

    let mut out = Vec::with_capacity(item_count);
    for (idx, slot) in finished.results.into_iter().enumerate() {
        match slot {
            Some(Ok(val)) => out.push(val),
            Some(Err(err)) => {
                let label = item_labels
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| format!("item#{idx}"));
                return Err(ParallelKernelError::new(idx, label, err.code, err.message));
            }
            None => {
                let label = item_labels
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| format!("item#{idx}"));
                return Err(ParallelKernelError::new(
                    idx,
                    label,
                    E_PARALLEL_INVALID_CONFIG,
                    "internal scheduler error: item was never executed",
                ));
            }
        }
    }
    Ok(out)
}

// ============================================================================
// Deterministic Verdict Digest Assembly
// ============================================================================

struct RawItemMetrics {
    root_name: String,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    steps_used: u64,
    expr_nodes_allocated: usize,
    axioms_used: Vec<String>,
    payload_commitment: [u8; 32],
}

fn hash_item_metrics(idx: usize, m: &RawItemMetrics) -> [u8; 32] {
    let RawItemMetrics {
        ref root_name,
        checked_decls,
        checked_theorems,
        checked_defs,
        steps_used,
        expr_nodes_allocated,
        ref axioms_used,
        payload_commitment,
    } = *m;
    let mut h = blake3::Hasher::new();
    h.update(PARALLEL_ITEM_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(&(idx as u64).to_le_bytes());
    h.update(&(root_name.len() as u64).to_le_bytes());
    h.update(root_name.as_bytes());
    h.update(&(checked_decls as u64).to_le_bytes());
    h.update(&(checked_theorems as u64).to_le_bytes());
    h.update(&(checked_defs as u64).to_le_bytes());
    h.update(&steps_used.to_le_bytes());
    h.update(&(expr_nodes_allocated as u64).to_le_bytes());
    h.update(&payload_commitment);
    h.update(&(axioms_used.len() as u64).to_le_bytes());
    for ax in axioms_used {
        h.update(&(ax.len() as u64).to_le_bytes());
        h.update(ax.as_bytes());
    }
    *h.finalize().as_bytes()
}

fn assemble_parallel_verdict(
    per_decl_limits: KernelCheckLimits,
    raw_items: Vec<RawItemMetrics>,
) -> ParallelKernelVerdict {
    let KernelCheckLimits {
        max_steps,
        max_depth,
        max_expr_nodes,
        max_decls,
    } = per_decl_limits;

    let mut total_checked_decls: usize = 0;
    let mut total_checked_theorems: usize = 0;
    let mut total_checked_defs: usize = 0;
    let mut total_steps_used: u64 = 0;
    let mut axioms_set: BTreeSet<String> = BTreeSet::new();
    let mut items: Vec<ParallelItemVerdict> = Vec::with_capacity(raw_items.len());

    let mut vh = blake3::Hasher::new();
    vh.update(PARALLEL_VERDICT_DIGEST_DOMAIN.as_bytes());
    vh.update(&[0u8]);
    vh.update(NOSTD_LEAN_KERNEL_ID.as_bytes());
    vh.update(&[0u8]);
    vh.update(&max_steps.to_le_bytes());
    vh.update(&(max_depth as u64).to_le_bytes());
    vh.update(&(max_expr_nodes as u64).to_le_bytes());
    vh.update(&(max_decls as u64).to_le_bytes());
    vh.update(&(raw_items.len() as u64).to_le_bytes());

    for (idx, m) in raw_items.into_iter().enumerate() {
        let item_digest = hash_item_metrics(idx, &m);
        vh.update(&item_digest);

        total_checked_decls = total_checked_decls.saturating_add(m.checked_decls);
        total_checked_theorems = total_checked_theorems.saturating_add(m.checked_theorems);
        total_checked_defs = total_checked_defs.saturating_add(m.checked_defs);
        total_steps_used = total_steps_used.saturating_add(m.steps_used);
        for ax in &m.axioms_used {
            axioms_set.insert(ax.clone());
        }

        items.push(ParallelItemVerdict {
            index: idx,
            root_name: m.root_name,
            checked_decls: m.checked_decls,
            checked_theorems: m.checked_theorems,
            checked_defs: m.checked_defs,
            steps_used: m.steps_used,
            expr_nodes_allocated: m.expr_nodes_allocated,
            axioms_used: m.axioms_used,
            item_digest_blake3: encode_hex(&item_digest),
        });
    }

    let axioms_used: Vec<String> = NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|&&a| axioms_set.contains(a))
        .map(|&a| a.to_string())
        .collect();
    vh.update(&(axioms_used.len() as u64).to_le_bytes());
    for ax in &axioms_used {
        vh.update(&(ax.len() as u64).to_le_bytes());
        vh.update(ax.as_bytes());
    }

    let verdict_blake3 = encode_hex(vh.finalize().as_bytes());

    ParallelKernelVerdict {
        schema: PARALLEL_KERNEL_VERDICT_SCHEMA,
        kernel_id: NOSTD_LEAN_KERNEL_ID,
        independent_kernel_verified: NotIndependentKernelVerified,
        checked_items: items.len(),
        total_checked_decls,
        total_checked_theorems,
        total_checked_defs,
        total_steps_used,
        axioms_used,
        verdict_blake3,
        items,
    }
}

// ============================================================================
// Mode 1: Parallel `NLD1` Delta Verification Over Shared `&BaseEnvCheckpoint`
// ============================================================================

/// Check a DAG of `NLD1` binary Merkle-delta tasks in parallel over a shared read-only
/// `&BaseEnvCheckpoint` (borrowing its frozen `FrozenExprArena` with ZERO cloning across
/// `std::thread::scope` threads).
///
/// Each task receives a fresh `NoStdLeanKernel::new()` instance and its OWN independent copy of
/// `per_decl_limits` (zero shared step counters across threads).
pub fn check_delta_dag_parallel(
    base_checkpoint: &BaseEnvCheckpoint,
    tasks: &[ParallelDeltaTask<'_>],
    per_decl_limits: KernelCheckLimits,
    config: ParallelCheckConfig,
) -> Result<ParallelKernelVerdict, ParallelKernelError> {
    validate_config_and_limits(config, per_decl_limits)?;

    let labels: Vec<String> = tasks.iter().map(|t| t.label.clone()).collect();
    let deps: Vec<Vec<usize>> = tasks.iter().map(|t| t.deps.clone()).collect();

    let raw_items = run_dag_scheduler(&labels, &deps, config, |idx| {
        let task = &tasks[idx];
        let kernel = NoStdLeanKernel::new();
        let policy = DeltaVerifyPolicy {
            target_root: task.target_root.clone(),
            expected_statement: task.expected_statement.clone(),
            max_wire_bytes: task.max_wire_bytes,
            limits: per_decl_limits,
        };
        let report = kernel.verify_binary_delta_export(base_checkpoint, task.delta_bytes, &policy)?;
        let root_name = report
            .target_root()
            .map(ToOwned::to_owned)
            .unwrap_or_else(|| task.label.clone());
        Ok(RawItemMetrics {
            root_name,
            checked_decls: report.delta_checked_decls(),
            checked_theorems: report.delta_checked_theorems(),
            checked_defs: report.delta_checked_defs(),
            steps_used: report.steps_used(),
            expr_nodes_allocated: report.delta_expr_nodes_allocated(),
            axioms_used: report.axioms_used().to_vec(),
            payload_commitment: report.delta_payload_blake3(),
        })
    })?;

    Ok(assemble_parallel_verdict(per_decl_limits, raw_items))
}

/// Encode a batch of `(target_root, full_dag, deps)` entries into `NLD1` deltas against
/// `base_checkpoint` and check them in parallel over `&BaseEnvCheckpoint` (`&FrozenExprArena`).
pub fn check_ndjson_batch_against_base_parallel(
    base_checkpoint: &BaseEnvCheckpoint,
    entries: &[(&str, &ExportDag, Vec<usize>)],
    per_decl_limits: KernelCheckLimits,
    config: ParallelCheckConfig,
) -> Result<ParallelKernelVerdict, ParallelKernelError> {
    validate_config_and_limits(config, per_decl_limits)?;

    let mut encoded_deltas: Vec<Vec<u8>> = Vec::with_capacity(entries.len());
    for (idx, (root, dag, _)) in entries.iter().enumerate() {
        let bytes = encode_delta_from_dag(
            dag,
            base_checkpoint.base_decl_names(),
            base_checkpoint.closure_blake3(),
        )
        .map_err(|e| ParallelKernelError::new(idx, *root, e.code, e.message))?;
        encoded_deltas.push(bytes);
    }

    let mut tasks: Vec<ParallelDeltaTask<'_>> = Vec::with_capacity(entries.len());
    for (idx, (root, _, deps)) in entries.iter().enumerate() {
        tasks.push(ParallelDeltaTask::new(
            *root,
            &encoded_deltas[idx],
            Some((*root).to_string()),
            None,
            deps.clone(),
        ));
    }

    check_delta_dag_parallel(base_checkpoint, &tasks, per_decl_limits, config)
}

// ============================================================================
// Mode 2: Single-`ExportDag` Declaration-DAG Parallel Execution
// ============================================================================

fn collect_decl_expr_const_ids(
    dag: &ExportDag,
    root_expr: u64,
    out: &mut BTreeSet<u32>,
) -> Result<(), NoStdKernelError> {
    let mut stack = vec![root_expr];
    let mut visited = BTreeSet::new();
    while let Some(eid) = stack.pop() {
        if !visited.insert(eid) {
            continue;
        }
        let expr = dag.get_expr(eid).ok_or_else(|| {
            NoStdKernelError::new(
                E_KERNEL_UNKNOWN_CONST,
                format!("dangling expression id {eid} while building parallel DAG"),
            )
        })?;
        match *expr {
            ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_) => {}
            ExportExpr::Const { name, us: _ } => {
                out.insert(name);
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                stack.push(fn_expr);
                stack.push(arg_expr);
            }
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            }
            | ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                stack.push(ty);
                stack.push(body);
            }
            ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExportExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                out.insert(type_name);
                stack.push(struct_expr);
            }
            ExportExpr::MData { inner } => {
                stack.push(inner);
            }
        }
    }
    Ok(())
}

fn collect_decl_direct_dep_ids(
    dag: &ExportDag,
    decl: &ExportDecl,
) -> Result<BTreeSet<u32>, NoStdKernelError> {
    let ExportDecl {
        name,
        kind: _,
        level_params: _,
        type_expr,
        value_expr,
        ref detail,
    } = *decl;
    let mut deps = BTreeSet::new();
    collect_decl_expr_const_ids(dag, type_expr, &mut deps)?;
    if let Some(v) = value_expr {
        collect_decl_expr_const_ids(dag, v, &mut deps)?;
    }
    match *detail {
        ExportDeclDetail::Axiom
        | ExportDeclDetail::Def { hints: _ }
        | ExportDeclDetail::Thm
        | ExportDeclDetail::Opaque
        | ExportDeclDetail::Quot { quot_kind: _ } => {}
        ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            ref all,
            ref ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } => {
            for &a in all {
                deps.insert(a);
            }
            for &c in ctors {
                deps.insert(c);
            }
        }
        ExportDeclDetail::Ctor {
            induct,
            cidx: _,
            num_params: _,
            num_fields: _,
        } => {
            deps.insert(induct);
        }
        ExportDeclDetail::Rec {
            ref all,
            num_params: _,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            ref rules,
            k: _,
        } => {
            for &a in all {
                deps.insert(a);
            }
            for rule in rules {
                let ExportRecRule {
                    ctor,
                    nfields: _,
                    rhs,
                } = *rule;
                deps.insert(ctor);
                collect_decl_expr_const_ids(dag, rhs, &mut deps)?;
            }
        }
    }
    deps.remove(&name);
    Ok(deps)
}

struct AtomicDeclNode {
    label: String,
    member_names: Vec<String>,
    deps: Vec<usize>,
}

/// Group mutual inductive declarations (`Ind`/`Ctor`/`Rec` sharing an inductive block) into atomic
/// DAG nodes and topologically sort all declarations reachable from `target_root`.
fn build_atomic_decl_dag(
    dag: &ExportDag,
    target_root: &str,
    max_decls: usize,
) -> Result<Vec<AtomicDeclNode>, ParallelKernelError> {
    let root_id = dag.names().lookup_dotted(target_root).ok_or_else(|| {
        ParallelKernelError::new(
            0,
            target_root,
            E_KERNEL_UNKNOWN_CONST,
            format!("target root `{target_root}` absent from export DAG"),
        )
    })?;

    // Step 1: Collect reachable declaration IDs and their direct dependency sets.
    let mut reachable_deps: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let mut work = vec![root_id];
    while let Some(cur) = work.pop() {
        if reachable_deps.contains_key(&cur) {
            continue;
        }
        if reachable_deps.len() >= max_decls {
            return Err(ParallelKernelError::new(
                0,
                dag.names().display(cur),
                E_KERNEL_DECL_LIMIT_EXCEEDED,
                format!("reachable declarations exceeded per-decl limit {max_decls}"),
            ));
        }
        let decl = dag.get_decl(cur).ok_or_else(|| {
            ParallelKernelError::new(
                0,
                dag.names().display(cur),
                E_KERNEL_UNKNOWN_CONST,
                format!("reachable declaration `{}` missing from DAG", dag.names().display(cur)),
            )
        })?;
        let deps = collect_decl_direct_dep_ids(dag, decl).map_err(|e| {
            ParallelKernelError::new(0, dag.names().display(cur), e.code, e.message)
        })?;
        for &d in &deps {
            if !reachable_deps.contains_key(&d) {
                work.push(d);
            }
        }
        if let Some(sibs) = dag.inductive_siblings(cur) {
            for &s in sibs {
                if !reachable_deps.contains_key(&s) {
                    work.push(s);
                }
            }
        }
        reachable_deps.insert(cur, deps);
    }

    // Step 2: Assign each reachable declaration to an atomic group ID (mutual inductive siblings
    // share one atomic group keyed by the minimum member ID in their connected sibling set).
    let mut group_rep: BTreeMap<u32, u32> = BTreeMap::new();
    let mut group_members: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for &id in reachable_deps.keys() {
        if group_rep.contains_key(&id) {
            continue;
        }
        let mut comp: BTreeSet<u32> = BTreeSet::new();
        let mut q = vec![id];
        while let Some(m) = q.pop() {
            if !reachable_deps.contains_key(&m) || !comp.insert(m) {
                continue;
            }
            if let Some(sibs) = dag.inductive_siblings(m) {
                for &s in sibs {
                    if !comp.contains(&s) {
                        q.push(s);
                    }
                }
            }
            if let Some(decl) = dag.get_decl(m) {
                match decl.detail {
                    ExportDeclDetail::Ind {
                        ref all,
                        ref ctors,
                        num_params: _,
                        num_indices: _,
                        is_rec: _,
                        is_reflexive: _,
                        num_nested: _,
                    } => {
                        for &a in all {
                            if !comp.contains(&a) {
                                q.push(a);
                            }
                        }
                        for &c in ctors {
                            if !comp.contains(&c) {
                                q.push(c);
                            }
                        }
                    }
                    ExportDeclDetail::Ctor {
                        induct,
                        cidx: _,
                        num_params: _,
                        num_fields: _,
                    } => {
                        if !comp.contains(&induct) {
                            q.push(induct);
                        }
                    }
                    ExportDeclDetail::Rec {
                        ref all,
                        num_params: _,
                        num_indices: _,
                        num_motives: _,
                        num_minors: _,
                        rules: _,
                        k: _,
                    } => {
                        for &a in all {
                            if !comp.contains(&a) {
                                q.push(a);
                            }
                        }
                    }
                    ExportDeclDetail::Axiom
                    | ExportDeclDetail::Def { hints: _ }
                    | ExportDeclDetail::Thm
                    | ExportDeclDetail::Opaque
                    | ExportDeclDetail::Quot { quot_kind: _ } => {}
                }
            }
        }
        let rep = comp.iter().next().copied().unwrap_or(id);
        for &m in &comp {
            group_rep.insert(m, rep);
        }
        group_members.insert(rep, comp);
    }

    // Step 3: Build inter-group dependency edges and Kahn topological sort (ties broken by
    // canonical group label for 100% determinism).
    let mut group_label: BTreeMap<u32, String> = BTreeMap::new();
    let mut group_deps: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let mut group_dependents: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let mut in_degree: BTreeMap<u32, usize> = BTreeMap::new();

    for (&rep, members) in &group_members {
        let mut names: Vec<String> = members.iter().map(|&m| dag.names().display(m)).collect();
        names.sort();
        let label = names
            .first()
            .cloned()
            .unwrap_or_else(|| dag.names().display(rep));
        group_label.insert(rep, label);
        let mut gdeps: BTreeSet<u32> = BTreeSet::new();
        for &m in members {
            if let Some(dset) = reachable_deps.get(&m) {
                for &d in dset {
                    let d_rep = group_rep.get(&d).copied().unwrap_or(d);
                    if d_rep != rep {
                        gdeps.insert(d_rep);
                    }
                }
            }
        }
        in_degree.insert(rep, gdeps.len());
        for &d_rep in &gdeps {
            group_dependents.entry(d_rep).or_default().insert(rep);
        }
        group_deps.insert(rep, gdeps);
    }

    let mut ready: BTreeSet<(String, u32)> = BTreeSet::new();
    for (&rep, &deg) in &in_degree {
        if deg == 0 {
            let lbl = group_label.get(&rep).cloned().unwrap_or_default();
            ready.insert((lbl, rep));
        }
    }

    let mut topo_reps: Vec<u32> = Vec::with_capacity(group_members.len());
    let mut rep_to_pos: BTreeMap<u32, usize> = BTreeMap::new();
    while let Some((_, rep)) = ready.pop_first() {
        let pos = topo_reps.len();
        topo_reps.push(rep);
        rep_to_pos.insert(rep, pos);
        if let Some(children) = group_dependents.get(&rep) {
            for &ch in children {
                if let Some(deg) = in_degree.get_mut(&ch) {
                    *deg = deg.saturating_sub(1);
                    if *deg == 0 {
                        let lbl = group_label.get(&ch).cloned().unwrap_or_default();
                        ready.insert((lbl, ch));
                    }
                }
            }
        }
    }

    if topo_reps.len() != group_members.len() {
        return Err(ParallelKernelError::new(
            0,
            target_root,
            E_KERNEL_CYCLIC_DECL,
            format!("cyclic non-mutual declaration dependency in cone of `{target_root}`"),
        ));
    }

    let mut nodes: Vec<AtomicDeclNode> = Vec::with_capacity(topo_reps.len());
    for rep in topo_reps {
        let members = group_members.get(&rep).cloned().unwrap_or_default();
        let mut member_names: Vec<String> =
            members.iter().map(|&m| dag.names().display(m)).collect();
        member_names.sort();
        let label = group_label
            .get(&rep)
            .cloned()
            .unwrap_or_else(|| dag.names().display(rep));
        let mut dep_indices: Vec<usize> = group_deps
            .get(&rep)
            .into_iter()
            .flatten()
            .filter_map(|d_rep| rep_to_pos.get(d_rep).copied())
            .collect();
        dep_indices.sort_unstable();
        nodes.push(AtomicDeclNode {
            label,
            member_names,
            deps: dep_indices,
        });
    }

    Ok(nodes)
}

/// Check every declaration/SCC block reachable from `target_root` in `dag` using the host
/// DAG-parallel `std::thread::scope` scheduler (`Schedule::Fifo` or `Schedule::Chaos`) with
/// strictly per-declaration `KernelCheckLimits` and independent `NoStdLeanKernel` invocations.
pub fn check_export_dag_parallel(
    dag: &ExportDag,
    target_root: &str,
    per_decl_limits: KernelCheckLimits,
    config: ParallelCheckConfig,
) -> Result<ParallelKernelVerdict, ParallelKernelError> {
    validate_config_and_limits(config, per_decl_limits)?;
    let nodes = build_atomic_decl_dag(dag, target_root, per_decl_limits.max_decls)?;
    let labels: Vec<String> = nodes.iter().map(|n| n.label.clone()).collect();
    let deps: Vec<Vec<usize>> = nodes.iter().map(|n| n.deps.clone()).collect();

    let raw_items = run_dag_scheduler(&labels, &deps, config, |idx| {
        let node = &nodes[idx];
        let mut checked_decls: usize = 0;
        let mut checked_theorems: usize = 0;
        let mut checked_defs: usize = 0;
        let mut steps_used: u64 = 0;
        let mut expr_nodes_allocated: usize = 0;
        let mut axioms_set: BTreeSet<String> = BTreeSet::new();
        let mut commit_hasher = blake3::Hasher::new();
        commit_hasher.update(b"noble-parallel-export-node/v1\0");
        commit_hasher.update(&dag.raw_blake3());

        for member in &node.member_names {
            // Strictly per-declaration `KernelCheckLimits` (zero shared mutable state across threads).
            let rep = check_export_dag_kernel(dag, member, &per_decl_limits)?;
            checked_decls = checked_decls.saturating_add(rep.checked_decls());
            checked_theorems = checked_theorems.saturating_add(rep.checked_theorems());
            checked_defs = checked_defs.saturating_add(rep.checked_defs());
            steps_used = steps_used.saturating_add(rep.steps_used());
            expr_nodes_allocated = expr_nodes_allocated.saturating_add(rep.expr_nodes_allocated());
            for ax in rep.axioms_used() {
                axioms_set.insert(ax.clone());
            }
            commit_hasher.update(&(member.len() as u64).to_le_bytes());
            commit_hasher.update(member.as_bytes());
            commit_hasher.update(&(rep.checked_decls() as u64).to_le_bytes());
            commit_hasher.update(&rep.steps_used().to_le_bytes());
        }

        let axioms_used: Vec<String> = NOSTD_PERMITTED_AXIOMS
            .iter()
            .filter(|&&a| axioms_set.contains(a))
            .map(|&a| a.to_string())
            .collect();

        Ok(RawItemMetrics {
            root_name: node.label.clone(),
            checked_decls,
            checked_theorems,
            checked_defs,
            steps_used,
            expr_nodes_allocated,
            axioms_used,
            payload_commitment: *commit_hasher.finalize().as_bytes(),
        })
    })?;

    Ok(assemble_parallel_verdict(per_decl_limits, raw_items))
}
