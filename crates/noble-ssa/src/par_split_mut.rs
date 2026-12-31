#![forbid(unsafe_code)]
//! Structured disjoint fork-join data parallelism (`par_split_mut`) built on lexical split-borrows.
//!
//! Provides Rayon-style multicore throughput over strictly disjoint `&mut [u8]` sub-slices with
//! zero `unsafe`, zero mutexes, zero atomics, zero shared mutable memory, and bit-for-bit
//! schedule-invariant determinism (proven in `verification/gpu-lower/proofs/NobleParSplitMutSound.lean`).

use std::collections::BTreeSet;
use std::thread;

use serde::Serialize;

use crate::flat_eval::{eval_store_world_ast_flat_regions, parse_store_world_ast, FlatMemRegion};
use crate::ir::blake3_domain;
use crate::nssa_call_ir::CalleeRegistry;
use crate::nssa_store_world_ir::{parse_store_world_ssa, StoreWorldEntryPre, WritableTableExtent};
use crate::structured_frontend::ParSplitNativeDispatchPlan;
use crate::sw_merkle_bridge::hash_store_world_as_merkle_v2;

/// Canonical BLAKE3 domain tag for sealed disjoint partition plans.
pub const PAR_SPLIT_PARTITION_DOMAIN: &str = "noble-par-split-partition/v1";

/// Canonical BLAKE3 domain tag for sealed fork-join execution receipts.
pub const PAR_SPLIT_RECEIPT_DOMAIN: &str = "noble-par-split-receipt/v1";

/// Canonical BLAKE3 domain tag for input buffer digests.
pub const PAR_SPLIT_INPUT_DOMAIN: &str = "noble-par-split-input/v1";

/// Canonical BLAKE3 domain tag for output buffer digests.
pub const PAR_SPLIT_OUTPUT_DOMAIN: &str = "noble-par-split-output/v1";

/// Canonical BLAKE3 domain tag for checked `par_split_mut` surface ASTs.
pub const PAR_SPLIT_AST_DOMAIN: &str = "noble-par-split-ast/v1";

/// Canonical BLAKE3 domain tag for verified multi-worker `.nssa` dispatch plans.
pub const PAR_SPLIT_NATIVE_DISPATCH_DOMAIN: &str = "noble-par-split-native-dispatch/v1";

/// Maximum permitted chunks in a single disjoint partition plan.
pub const MAX_PAR_CHUNKS: usize = 4096;

/// Maximum permitted worker threads in `ParSplitSchedule::ScopedThreads`.
pub const MAX_PAR_WORKERS: usize = 64;

/// Maximum permitted source size for `parse_and_check_par_split_mut`.
pub const MAX_PAR_SOURCE_BYTES: usize = 65_536;

/// Maximum permitted statements per parallel branch.
pub const MAX_PAR_STMTS_PER_BRANCH: usize = 1024;

/// Maximum permitted tokens in a `par_split_mut` surface expression.
const MAX_PAR_TOKENS: usize = 16_384;

/// Closed fail-closed error taxonomy for `par_split_mut` partitioning, execution, and parsing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum ParSplitErrorCode {
    EmptyPartition,
    LenMismatch,
    TooManyChunks,
    Overflow,
    InvalidWorkers,
    InvalidChunkSize,
    KernelFailed,
    TrailingSource,
    BranchEscape,
    ParentFrozen,
    Syntax,
    DuplicateBinding,
    LimitExceeded,
    AccessOob,
}

impl ParSplitErrorCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::EmptyPartition => "E_PAR_EMPTY_PARTITION",
            Self::LenMismatch => "E_PAR_LEN_MISMATCH",
            Self::TooManyChunks => "E_PAR_TOO_MANY_CHUNKS",
            Self::Overflow => "E_PAR_OVERFLOW",
            Self::InvalidWorkers => "E_PAR_INVALID_WORKERS",
            Self::InvalidChunkSize => "E_PAR_INVALID_CHUNK_SIZE",
            Self::KernelFailed => "E_PAR_KERNEL_FAILED",
            Self::TrailingSource => "E_PAR_TRAILING_SOURCE",
            Self::BranchEscape => "E_PAR_BRANCH_ESCAPE",
            Self::ParentFrozen => "E_PAR_PARENT_FROZEN",
            Self::Syntax => "E_PAR_SYNTAX",
            Self::DuplicateBinding => "E_PAR_DUPLICATE_BINDING",
            Self::LimitExceeded => "E_PAR_LIMIT_EXCEEDED",
            Self::AccessOob => "E_PAR_ACCESS_OOB",
        }
    }
}

/// Structured error returned by `par_split_mut` planning, execution, and surface checking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParSplitError {
    pub code: ParSplitErrorCode,
    pub message: String,
    pub chunk_index: Option<usize>,
}

impl ParSplitError {
    fn new(code: ParSplitErrorCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
            chunk_index: None,
        }
    }

    /// Creates a deterministic chunk-attributed kernel error.
    pub fn kernel_failed(chunk_index: usize, message: impl Into<String>) -> Self {
        Self {
            code: ParSplitErrorCode::KernelFailed,
            message: message.into(),
            chunk_index: Some(chunk_index),
        }
    }

    pub const fn code_str(&self) -> &'static str {
        self.code.as_str()
    }
}

impl std::fmt::Display for ParSplitError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.chunk_index {
            Some(idx) => write!(
                f,
                "{} (chunk {}): {}",
                self.code.as_str(),
                idx,
                self.message
            ),
            None => write!(f, "{}: {}", self.code.as_str(), self.message),
        }
    }
}

impl std::error::Error for ParSplitError {}

/// Single validated contiguous chunk `[offset, offset + len)` within a [`DisjointPartitionPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct PartitionChunk {
    index: usize,
    offset: usize,
    len: usize,
}

impl PartitionChunk {
    pub const fn index(&self) -> usize {
        self.index
    }

    pub const fn offset(&self) -> usize {
        self.offset
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// Sealed exact-cover disjoint partition plan minted ONLY after bounds & overflow validation.
///
/// External callers cannot construct or forge this type directly:
///
/// ```compile_fail,E0451
/// use noble_ssa::par_split_mut::DisjointPartitionPlan;
/// let _forged = DisjointPartitionPlan {
///     total_len: 64,
///     chunks: Vec::new(),
///     partition_blake3: String::new(),
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DisjointPartitionPlan {
    total_len: usize,
    chunks: Vec<PartitionChunk>,
    partition_blake3: String,
}

impl DisjointPartitionPlan {
    /// Builds a sealed exact-cover partition from explicit chunk byte lengths.
    ///
    /// Rejects zero-length buffers consistently with [`Self::uniform_chunks`] (`E_PAR_EMPTY_PARTITION`).
    pub fn from_chunk_lengths(total_len: usize, lengths: &[usize]) -> Result<Self, ParSplitError> {
        if total_len == 0 {
            return Err(ParSplitError::new(
                ParSplitErrorCode::EmptyPartition,
                "cannot partition a zero-length buffer",
            ));
        }
        if lengths.is_empty() {
            return Err(ParSplitError::new(
                ParSplitErrorCode::EmptyPartition,
                "partition must contain at least one chunk",
            ));
        }
        if lengths.len() > MAX_PAR_CHUNKS {
            return Err(ParSplitError::new(
                ParSplitErrorCode::TooManyChunks,
                format!(
                    "chunk count {} exceeds MAX_PAR_CHUNKS ({MAX_PAR_CHUNKS})",
                    lengths.len()
                ),
            ));
        }
        let mut chunks = Vec::with_capacity(lengths.len());
        let mut offset: usize = 0;
        for (index, &len) in lengths.iter().enumerate() {
            let next_offset = offset.checked_add(len).ok_or_else(|| {
                ParSplitError::new(
                    ParSplitErrorCode::Overflow,
                    format!("chunk {index} offset + len overflows usize"),
                )
            })?;
            chunks.push(PartitionChunk { index, offset, len });
            offset = next_offset;
        }
        if offset != total_len {
            return Err(ParSplitError::new(
                ParSplitErrorCode::LenMismatch,
                format!("chunk lengths sum to {offset}, expected total_len {total_len}"),
            ));
        }
        let partition_blake3 = compute_partition_digest(total_len, &chunks)?;
        Ok(Self {
            total_len,
            chunks,
            partition_blake3,
        })
    }

    /// Builds a sealed uniform-chunk partition covering `total_len` with chunks of `chunk_size`
    /// (the final chunk takes any non-zero remainder).
    pub fn uniform_chunks(total_len: usize, chunk_size: usize) -> Result<Self, ParSplitError> {
        if chunk_size == 0 {
            return Err(ParSplitError::new(
                ParSplitErrorCode::InvalidChunkSize,
                "chunk_size must be at least 1 byte",
            ));
        }
        if total_len == 0 {
            return Err(ParSplitError::new(
                ParSplitErrorCode::EmptyPartition,
                "cannot create uniform partition of a zero-length buffer",
            ));
        }
        let full_chunks = total_len / chunk_size;
        let rem = total_len % chunk_size;
        let extra = usize::from(rem != 0);
        let count = full_chunks.checked_add(extra).ok_or_else(|| {
            ParSplitError::new(ParSplitErrorCode::Overflow, "uniform chunk count overflow")
        })?;
        if count > MAX_PAR_CHUNKS {
            return Err(ParSplitError::new(
                ParSplitErrorCode::TooManyChunks,
                format!("uniform chunk count {count} exceeds MAX_PAR_CHUNKS ({MAX_PAR_CHUNKS})"),
            ));
        }
        let mut lengths = Vec::with_capacity(count);
        for _ in 0..full_chunks {
            lengths.push(chunk_size);
        }
        if rem != 0 {
            lengths.push(rem);
        }
        Self::from_chunk_lengths(total_len, &lengths)
    }

    pub const fn total_len(&self) -> usize {
        self.total_len
    }

    pub fn chunk_count(&self) -> usize {
        self.chunks.len()
    }

    pub fn chunks(&self) -> &[PartitionChunk] {
        &self.chunks
    }

    pub fn partition_blake3(&self) -> &str {
        &self.partition_blake3
    }
}

fn push_usize_le(out: &mut Vec<u8>, value: usize) -> Result<(), ParSplitError> {
    let v = u64::try_from(value).map_err(|_| {
        ParSplitError::new(
            ParSplitErrorCode::Overflow,
            "usize value exceeds canonical u64 width",
        )
    })?;
    out.extend_from_slice(&v.to_le_bytes());
    Ok(())
}

fn push_str_lp(out: &mut Vec<u8>, s: &str) -> Result<(), ParSplitError> {
    push_usize_le(out, s.len())?;
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

fn compute_partition_digest(
    total_len: usize,
    chunks: &[PartitionChunk],
) -> Result<String, ParSplitError> {
    let mut payload = Vec::new();
    push_usize_le(&mut payload, total_len)?;
    push_usize_le(&mut payload, chunks.len())?;
    for chunk in chunks {
        let PartitionChunk { index, offset, len } = *chunk;
        push_usize_le(&mut payload, index)?;
        push_usize_le(&mut payload, offset)?;
        push_usize_le(&mut payload, len)?;
    }
    Ok(blake3_domain(PAR_SPLIT_PARTITION_DOMAIN, &payload))
}

/// Closed execution schedule enum for [`execute_par_split_mut`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "schedule", rename_all = "snake_case")]
pub enum ParSplitSchedule {
    Sequential,
    ScopedThreads { max_workers: usize },
    ChaosReverse,
    ChaosDeterministicShuffle { seed: u64 },
}

fn validate_schedule(schedule: ParSplitSchedule) -> Result<(), ParSplitError> {
    match schedule {
        ParSplitSchedule::Sequential
        | ParSplitSchedule::ChaosReverse
        | ParSplitSchedule::ChaosDeterministicShuffle { seed: _ } => Ok(()),
        ParSplitSchedule::ScopedThreads { max_workers } => {
            if max_workers == 0 || max_workers > MAX_PAR_WORKERS {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::InvalidWorkers,
                    format!("max_workers {max_workers} outside valid range 1..={MAX_PAR_WORKERS}"),
                ));
            }
            Ok(())
        }
    }
}

/// Sealed deterministic execution receipt minted ONLY by [`execute_par_split_mut`].
///
/// Carries honest labels (`execution_admitted: false`, `admitted: false`) because runtime
/// fork-join execution does not replace triple-kernel machine-code admission.
///
/// External callers cannot construct or forge this type directly:
///
/// ```compile_fail,E0451
/// use noble_ssa::par_split_mut::ParSplitMutReceipt;
/// let _forged = ParSplitMutReceipt {
///     chunk_count: 1,
///     total_bytes: 8,
///     input_blake3: String::new(),
///     partition_blake3: String::new(),
///     output_blake3: String::new(),
///     chunk_checksums: Vec::new(),
///     receipt_blake3: String::new(),
///     execution_admitted: true,
///     admitted: true,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParSplitMutReceipt {
    chunk_count: usize,
    total_bytes: usize,
    input_blake3: String,
    partition_blake3: String,
    output_blake3: String,
    chunk_checksums: Vec<u64>,
    receipt_blake3: String,
    execution_admitted: bool,
    admitted: bool,
}

impl ParSplitMutReceipt {
    pub const fn chunk_count(&self) -> usize {
        self.chunk_count
    }

    pub const fn total_bytes(&self) -> usize {
        self.total_bytes
    }

    pub fn input_blake3(&self) -> &str {
        &self.input_blake3
    }

    pub fn partition_blake3(&self) -> &str {
        &self.partition_blake3
    }

    pub fn output_blake3(&self) -> &str {
        &self.output_blake3
    }

    pub fn chunk_checksums(&self) -> &[u64] {
        &self.chunk_checksums
    }

    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }
}

struct ReceiptDigestFields<'a> {
    chunk_count: usize,
    total_bytes: usize,
    input_blake3: &'a str,
    partition_blake3: &'a str,
    output_blake3: &'a str,
    chunk_checksums: &'a [u64],
    execution_admitted: bool,
    admitted: bool,
}

fn compute_receipt_digest(fields: ReceiptDigestFields<'_>) -> Result<String, ParSplitError> {
    let ReceiptDigestFields {
        chunk_count,
        total_bytes,
        input_blake3,
        partition_blake3,
        output_blake3,
        chunk_checksums,
        execution_admitted,
        admitted,
    } = fields;
    let mut payload = Vec::new();
    push_usize_le(&mut payload, chunk_count)?;
    push_usize_le(&mut payload, total_bytes)?;
    push_str_lp(&mut payload, input_blake3)?;
    push_str_lp(&mut payload, partition_blake3)?;
    push_str_lp(&mut payload, output_blake3)?;
    push_usize_le(&mut payload, chunk_checksums.len())?;
    for &sum in chunk_checksums {
        payload.extend_from_slice(&sum.to_le_bytes());
    }
    payload.push(u8::from(execution_admitted));
    payload.push(u8::from(admitted));
    Ok(blake3_domain(PAR_SPLIT_RECEIPT_DOMAIN, &payload))
}

fn split_buf_disjoint<'a>(
    mut rem: &'a mut [u8],
    plan: &DisjointPartitionPlan,
) -> Result<Vec<(usize, &'a mut [u8])>, ParSplitError> {
    let mut slices = Vec::with_capacity(plan.chunk_count());
    for chunk in plan.chunks() {
        let len = chunk.len();
        if len > rem.len() {
            return Err(ParSplitError::new(
                ParSplitErrorCode::LenMismatch,
                "buffer shorter than partition plan chunk",
            ));
        }
        let (head, tail) = rem.split_at_mut(len);
        slices.push((chunk.index(), head));
        rem = tail;
    }
    if !rem.is_empty() {
        return Err(ParSplitError::new(
            ParSplitErrorCode::LenMismatch,
            "buffer longer than partition plan",
        ));
    }
    Ok(slices)
}

fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn shuffle_deterministic<T>(items: &mut [T], seed: u64) {
    let mut state = seed;
    let mut i = items.len();
    while i > 1 {
        let j_bound = i;
        i -= 1;
        let bound_u64 = u64::try_from(j_bound).unwrap_or(1);
        let raw = splitmix64_next(&mut state) % bound_u64;
        let j = usize::try_from(raw).unwrap_or(0);
        items.swap(i, j);
    }
}

fn run_single_threaded_order<F>(
    slices: Vec<(usize, &mut [u8])>,
    chunk_count: usize,
    kernel: &F,
) -> Result<Vec<u64>, ParSplitError>
where
    F: Fn(usize, &mut [u8]) -> Result<u64, ParSplitError>,
{
    let mut outcomes: Vec<Option<Result<u64, ParSplitError>>> = vec![None; chunk_count];
    for (idx, slice) in slices {
        let res = kernel(idx, slice);
        if let Some(slot) = outcomes.get_mut(idx) {
            *slot = Some(res);
        }
    }
    collect_canonical_outcomes(outcomes)
}

fn distribute_worker_buckets<'a>(
    slices: Vec<(usize, &'a mut [u8])>,
    worker_count: usize,
) -> Vec<Vec<(usize, &'a mut [u8])>> {
    let mut buckets: Vec<Vec<(usize, &'a mut [u8])>> =
        (0..worker_count).map(|_| Vec::new()).collect();
    for (pos, item) in slices.into_iter().enumerate() {
        let bucket_idx = pos % worker_count;
        if let Some(bucket) = buckets.get_mut(bucket_idx) {
            bucket.push(item);
        }
    }
    buckets
}

fn run_scoped_threads<F>(
    slices: Vec<(usize, &mut [u8])>,
    chunk_count: usize,
    max_workers: usize,
    kernel: &F,
) -> Result<Vec<u64>, ParSplitError>
where
    F: Fn(usize, &mut [u8]) -> Result<u64, ParSplitError> + Sync,
{
    let worker_count = max_workers.min(slices.len()).max(1);
    let buckets = distribute_worker_buckets(slices, worker_count);
    let mut outcomes: Vec<Option<Result<u64, ParSplitError>>> = vec![None; chunk_count];
    let thread_results: Result<Vec<Vec<(usize, Result<u64, ParSplitError>)>>, ParSplitError> =
        thread::scope(|scope| {
            let mut handles = Vec::with_capacity(buckets.len());
            for bucket in buckets {
                handles.push(scope.spawn(move || {
                    let mut local = Vec::with_capacity(bucket.len());
                    for (idx, slice) in bucket {
                        local.push((idx, kernel(idx, slice)));
                    }
                    local
                }));
            }
            let mut joined = Vec::with_capacity(handles.len());
            let mut first_panic: Option<ParSplitError> = None;
            for handle in handles {
                match handle.join() {
                    Ok(worker_out) => joined.push(worker_out),
                    Err(_) => {
                        if first_panic.is_none() {
                            first_panic = Some(ParSplitError::new(
                                ParSplitErrorCode::KernelFailed,
                                "scoped worker thread panicked",
                            ));
                        }
                    }
                }
            }
            match first_panic {
                Some(err) => Err(err),
                None => Ok(joined),
            }
        });
    for batch in thread_results? {
        for (idx, res) in batch {
            if let Some(slot) = outcomes.get_mut(idx) {
                *slot = Some(res);
            }
        }
    }
    collect_canonical_outcomes(outcomes)
}

fn collect_canonical_outcomes(
    outcomes: Vec<Option<Result<u64, ParSplitError>>>,
) -> Result<Vec<u64>, ParSplitError> {
    let mut checksums = Vec::with_capacity(outcomes.len());
    for (idx, maybe_res) in outcomes.into_iter().enumerate() {
        match maybe_res {
            Some(Ok(sum)) => checksums.push(sum),
            Some(Err(err)) => return Err(err),
            None => {
                return Err(ParSplitError::kernel_failed(
                    idx,
                    "missing chunk execution outcome",
                ));
            }
        }
    }
    Ok(checksums)
}

/// Executes `kernel` across every strictly disjoint `&mut [u8]` chunk of `buf` according to
/// `plan` and `schedule` with zero `unsafe`, zero locks, and schedule-invariant determinism.
///
/// If multiple chunks fail, the error from the lowest failing chunk index always wins regardless
/// of schedule.
pub fn execute_par_split_mut<F>(
    buf: &mut [u8],
    plan: &DisjointPartitionPlan,
    schedule: ParSplitSchedule,
    kernel: F,
) -> Result<ParSplitMutReceipt, ParSplitError>
where
    F: Fn(usize, &mut [u8]) -> Result<u64, ParSplitError> + Sync,
{
    validate_schedule(schedule)?;
    if buf.len() != plan.total_len() {
        return Err(ParSplitError::new(
            ParSplitErrorCode::LenMismatch,
            format!(
                "buffer length {} does not match plan total_len {}",
                buf.len(),
                plan.total_len()
            ),
        ));
    }
    let input_blake3 = blake3_domain(PAR_SPLIT_INPUT_DOMAIN, buf);
    let chunk_count = plan.chunk_count();
    let mut slices = split_buf_disjoint(buf, plan)?;
    let chunk_checksums = match schedule {
        ParSplitSchedule::Sequential => run_single_threaded_order(slices, chunk_count, &kernel)?,
        ParSplitSchedule::ChaosReverse => {
            slices.reverse();
            run_single_threaded_order(slices, chunk_count, &kernel)?
        }
        ParSplitSchedule::ChaosDeterministicShuffle { seed } => {
            shuffle_deterministic(&mut slices, seed);
            run_single_threaded_order(slices, chunk_count, &kernel)?
        }
        ParSplitSchedule::ScopedThreads { max_workers } => {
            run_scoped_threads(slices, chunk_count, max_workers, &kernel)?
        }
    };
    let output_blake3 = blake3_domain(PAR_SPLIT_OUTPUT_DOMAIN, buf);
    let partition_blake3 = plan.partition_blake3().to_string();
    let total_bytes = plan.total_len();
    let execution_admitted = false;
    let admitted = false;
    let receipt_blake3 = compute_receipt_digest(ReceiptDigestFields {
        chunk_count,
        total_bytes,
        input_blake3: &input_blake3,
        partition_blake3: &partition_blake3,
        output_blake3: &output_blake3,
        chunk_checksums: &chunk_checksums,
        execution_admitted,
        admitted,
    })?;
    Ok(ParSplitMutReceipt {
        chunk_count,
        total_bytes,
        input_blake3,
        partition_blake3,
        output_blake3,
        chunk_checksums,
        receipt_blake3,
        execution_admitted,
        admitted,
    })
}

// ============================================================================
// Surface `par_split_mut` Syntax Parser & Static Isolation Checker
// ============================================================================

/// Scalar value expression inside a `par_split_mut` branch statement.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ParValueExpr {
    Const(u64),
    Var(String),
}

/// Pure scalar binary operation inside a `par_split_mut` branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ParScalarOp {
    Add,
    Sub,
    Xor,
    And,
    Or,
}

impl ParScalarOp {
    const fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Xor => 3,
            Self::And => 4,
            Self::Or => 5,
        }
    }
}

/// Statement allowed inside a parallel branch of `par_split_mut`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "stmt", rename_all = "snake_case")]
pub enum ParBranchStmt {
    LetLoadU8 {
        dst: String,
        slice: String,
        offset: u64,
    },
    StoreU8 {
        slice: String,
        offset: u64,
        value: ParValueExpr,
    },
    LetBinOp {
        dst: String,
        op: ParScalarOp,
        lhs: ParValueExpr,
        rhs: ParValueExpr,
    },
    LetConst {
        dst: String,
        value: u64,
    },
}

/// Sealed disjoint-slice obligation binding the two branches of `par_split_mut`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParDisjointObligation {
    parent_buf: String,
    split_mid: u64,
    total_len: Option<u64>,
    left_alias: String,
    right_alias: String,
    discharged: bool,
}

impl ParDisjointObligation {
    pub fn parent_buf(&self) -> &str {
        &self.parent_buf
    }

    pub const fn split_mid(&self) -> u64 {
        self.split_mid
    }

    pub const fn total_len(&self) -> Option<u64> {
        self.total_len
    }

    pub fn left_alias(&self) -> &str {
        &self.left_alias
    }

    pub fn right_alias(&self) -> &str {
        &self.right_alias
    }

    pub const fn is_discharged(&self) -> bool {
        self.discharged
    }
}

/// Sealed statically checked `par_split_mut` surface AST.
///
/// External callers cannot construct or forge this type directly:
///
/// ```compile_fail,E0451
/// use noble_ssa::par_split_mut::CheckedParSplitAst;
/// let _forged = CheckedParSplitAst {
///     parent_buf: String::from("buf"),
///     split_mid: 16,
///     total_len: Some(32),
///     left_alias: String::from("left"),
///     right_alias: String::from("right"),
///     left_stmts: Vec::new(),
///     right_stmts: Vec::new(),
///     obligation: todo!(),
///     ast_blake3: String::new(),
///     execution_admitted: true,
///     admitted: true,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CheckedParSplitAst {
    parent_buf: String,
    split_mid: u64,
    total_len: Option<u64>,
    left_alias: String,
    right_alias: String,
    left_stmts: Vec<ParBranchStmt>,
    right_stmts: Vec<ParBranchStmt>,
    obligation: ParDisjointObligation,
    ast_blake3: String,
    execution_admitted: bool,
    admitted: bool,
}

impl CheckedParSplitAst {
    pub fn parent_buf(&self) -> &str {
        &self.parent_buf
    }

    pub const fn split_mid(&self) -> u64 {
        self.split_mid
    }

    pub const fn total_len(&self) -> Option<u64> {
        self.total_len
    }

    pub fn left_alias(&self) -> &str {
        &self.left_alias
    }

    pub fn right_alias(&self) -> &str {
        &self.right_alias
    }

    pub fn left_stmts(&self) -> &[ParBranchStmt] {
        &self.left_stmts
    }

    pub fn right_stmts(&self) -> &[ParBranchStmt] {
        &self.right_stmts
    }

    pub const fn obligation(&self) -> &ParDisjointObligation {
        &self.obligation
    }

    pub fn ast_blake3(&self) -> &str {
        &self.ast_blake3
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Ident(String),
    Number(u64),
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Pipe,
    DoublePipe,
    Comma,
    Semi,
    Eq,
}

fn push_token(tokens: &mut Vec<Token>, tok: Token) -> Result<(), ParSplitError> {
    if tokens.len() >= MAX_PAR_TOKENS {
        return Err(ParSplitError::new(
            ParSplitErrorCode::LimitExceeded,
            format!("token count exceeds MAX_PAR_TOKENS ({MAX_PAR_TOKENS})"),
        ));
    }
    tokens.push(tok);
    Ok(())
}

fn parse_number_token(bytes: &[u8], start: usize) -> Result<(u64, usize), ParSplitError> {
    let mut end = start;
    if start + 1 < bytes.len()
        && bytes[start] == b'0'
        && (bytes[start + 1] == b'x' || bytes[start + 1] == b'X')
    {
        end += 2;
        let hex_start = end;
        while end < bytes.len() && bytes[end].is_ascii_hexdigit() {
            end += 1;
        }
        if end == hex_start {
            return Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                "empty hex literal",
            ));
        }
        let s = std::str::from_utf8(&bytes[hex_start..end])
            .map_err(|_| ParSplitError::new(ParSplitErrorCode::Syntax, "invalid utf8 hex"))?;
        let val = u64::from_str_radix(s, 16)
            .map_err(|_| ParSplitError::new(ParSplitErrorCode::Overflow, "hex literal overflow"))?;
        return Ok((val, end));
    }
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        end += 1;
    }
    let s = std::str::from_utf8(&bytes[start..end])
        .map_err(|_| ParSplitError::new(ParSplitErrorCode::Syntax, "invalid utf8 number"))?;
    let val = s
        .parse::<u64>()
        .map_err(|_| ParSplitError::new(ParSplitErrorCode::Overflow, "integer literal overflow"))?;
    Ok((val, end))
}

fn scan_ident_token(bytes: &[u8], start: usize) -> Result<(String, usize), ParSplitError> {
    let mut end = start;
    while end < bytes.len()
        && (bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_' || bytes[end] == b'.')
    {
        end += 1;
    }
    let s = std::str::from_utf8(&bytes[start..end])
        .map_err(|_| ParSplitError::new(ParSplitErrorCode::Syntax, "invalid utf8 identifier"))?;
    Ok((s.to_string(), end))
}

fn match_punct_token(bytes: &[u8], idx: usize) -> Option<(Token, usize)> {
    match bytes[idx] {
        b'(' => Some((Token::LParen, idx + 1)),
        b')' => Some((Token::RParen, idx + 1)),
        b'{' => Some((Token::LBrace, idx + 1)),
        b'}' => Some((Token::RBrace, idx + 1)),
        b'[' => Some((Token::LBracket, idx + 1)),
        b']' => Some((Token::RBracket, idx + 1)),
        b',' => Some((Token::Comma, idx + 1)),
        b';' => Some((Token::Semi, idx + 1)),
        b'=' => Some((Token::Eq, idx + 1)),
        b'|' => {
            if idx + 1 < bytes.len() && bytes[idx + 1] == b'|' {
                Some((Token::DoublePipe, idx + 2))
            } else {
                Some((Token::Pipe, idx + 1))
            }
        }
        _ => None,
    }
}

fn tokenize_par_split(source: &str) -> Result<Vec<Token>, ParSplitError> {
    if source.len() > MAX_PAR_SOURCE_BYTES {
        return Err(ParSplitError::new(
            ParSplitErrorCode::LimitExceeded,
            format!("source exceeds MAX_PAR_SOURCE_BYTES ({MAX_PAR_SOURCE_BYTES})"),
        ));
    }
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut idx = 0;
    while idx < bytes.len() {
        let ch = bytes[idx];
        if ch.is_ascii_whitespace() {
            idx += 1;
            continue;
        }
        if ch == b'/' && idx + 1 < bytes.len() && bytes[idx + 1] == b'/' {
            idx += 2;
            while idx < bytes.len() && bytes[idx] != b'\n' {
                idx += 1;
            }
            continue;
        }
        if let Some((tok, next)) = match_punct_token(bytes, idx) {
            push_token(&mut tokens, tok)?;
            idx = next;
            continue;
        }
        if ch.is_ascii_digit() {
            let (val, next) = parse_number_token(bytes, idx)?;
            push_token(&mut tokens, Token::Number(val))?;
            idx = next;
            continue;
        }
        if ch.is_ascii_alphabetic() || ch == b'_' {
            let (ident, next) = scan_ident_token(bytes, idx)?;
            push_token(&mut tokens, Token::Ident(ident))?;
            idx = next;
            continue;
        }
        return Err(ParSplitError::new(
            ParSplitErrorCode::Syntax,
            format!("unexpected byte 0x{ch:02x} at offset {idx}"),
        ));
    }
    Ok(tokens)
}

struct Parser<'a> {
    tokens: &'a [Token],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(tokens: &'a [Token]) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> Option<&'a Token> {
        self.tokens.get(self.pos)
    }

    fn bump(&mut self) -> Option<&'a Token> {
        let tok = self.tokens.get(self.pos)?;
        self.pos += 1;
        Some(tok)
    }

    fn expect_tok(&mut self, expected: &Token) -> Result<(), ParSplitError> {
        match self.bump() {
            Some(tok) if tok == expected => Ok(()),
            _ => Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                format!("expected token {expected:?}"),
            )),
        }
    }

    fn expect_keyword(&mut self, kw: &str) -> Result<(), ParSplitError> {
        match self.bump() {
            Some(Token::Ident(s)) if s == kw => Ok(()),
            _ => Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                format!("expected keyword `{kw}`"),
            )),
        }
    }

    fn expect_ident(&mut self) -> Result<String, ParSplitError> {
        match self.bump() {
            Some(Token::Ident(s)) => Ok(s.clone()),
            _ => Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                "expected identifier",
            )),
        }
    }

    fn expect_number(&mut self) -> Result<u64, ParSplitError> {
        match self.bump() {
            Some(Token::Number(n)) => Ok(*n),
            _ => Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                "expected integer literal",
            )),
        }
    }

    fn parse_value_expr(&mut self) -> Result<ParValueExpr, ParSplitError> {
        match self.bump() {
            Some(Token::Number(n)) => Ok(ParValueExpr::Const(*n)),
            Some(Token::Ident(s)) => Ok(ParValueExpr::Var(s.clone())),
            _ => Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                "expected scalar value expression",
            )),
        }
    }

    fn parse_scalar_op(name: &str) -> Option<ParScalarOp> {
        match name {
            "add" => Some(ParScalarOp::Add),
            "sub" => Some(ParScalarOp::Sub),
            "xor" => Some(ParScalarOp::Xor),
            "and" => Some(ParScalarOp::And),
            "or" => Some(ParScalarOp::Or),
            _ => None,
        }
    }

    fn parse_indexed_slice(&mut self) -> Result<(String, u64), ParSplitError> {
        let slice = self.expect_ident()?;
        self.expect_tok(&Token::LBracket)?;
        let offset = self.expect_number()?;
        self.expect_tok(&Token::RBracket)?;
        Ok((slice, offset))
    }

    fn parse_let_stmt(&mut self) -> Result<ParBranchStmt, ParSplitError> {
        let dst = self.expect_ident()?;
        self.expect_tok(&Token::Eq)?;
        match self.peek() {
            Some(Token::Number(_)) => {
                let value = self.expect_number()?;
                Ok(ParBranchStmt::LetConst { dst, value })
            }
            Some(Token::Ident(kw)) if kw == "load.u8" => {
                let _ = self.bump();
                let (slice, offset) = self.parse_indexed_slice()?;
                Ok(ParBranchStmt::LetLoadU8 { dst, slice, offset })
            }
            Some(Token::Ident(name)) => {
                if let Some(op) = Self::parse_scalar_op(name) {
                    let _ = self.bump();
                    self.expect_tok(&Token::LParen)?;
                    let lhs = self.parse_value_expr()?;
                    self.expect_tok(&Token::Comma)?;
                    let rhs = self.parse_value_expr()?;
                    self.expect_tok(&Token::RParen)?;
                    return Ok(ParBranchStmt::LetBinOp { dst, op, lhs, rhs });
                }
                let (slice, offset) = self.parse_indexed_slice()?;
                Ok(ParBranchStmt::LetLoadU8 { dst, slice, offset })
            }
            _ => Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                "invalid `let` right-hand side",
            )),
        }
    }

    fn parse_single_stmt(&mut self) -> Result<ParBranchStmt, ParSplitError> {
        match self.peek() {
            Some(Token::Ident(kw)) if kw == "let" => {
                let _ = self.bump();
                self.parse_let_stmt()
            }
            Some(Token::Ident(kw)) if kw == "store.u8" => {
                let _ = self.bump();
                let (slice, offset) = self.parse_indexed_slice()?;
                self.expect_tok(&Token::Comma)?;
                let value = self.parse_value_expr()?;
                Ok(ParBranchStmt::StoreU8 {
                    slice,
                    offset,
                    value,
                })
            }
            Some(Token::Ident(_)) => {
                let (slice, offset) = self.parse_indexed_slice()?;
                self.expect_tok(&Token::Eq)?;
                let value = self.parse_value_expr()?;
                Ok(ParBranchStmt::StoreU8 {
                    slice,
                    offset,
                    value,
                })
            }
            _ => Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                "expected branch statement (`let`, `store.u8`, or `<slice>[off] = val`)",
            )),
        }
    }

    fn parse_branch_stmts(&mut self, stop_at: &Token) -> Result<Vec<ParBranchStmt>, ParSplitError> {
        let mut stmts = Vec::new();
        while let Some(tok) = self.peek() {
            if tok == stop_at {
                break;
            }
            if stmts.len() >= MAX_PAR_STMTS_PER_BRANCH {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::LimitExceeded,
                    format!("branch exceeds MAX_PAR_STMTS_PER_BRANCH ({MAX_PAR_STMTS_PER_BRANCH})"),
                ));
            }
            stmts.push(self.parse_single_stmt()?);
            if matches!(self.peek(), Some(Token::Semi)) {
                let _ = self.bump();
            } else if self.peek() != Some(stop_at) {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::Syntax,
                    "expected `;` between branch statements",
                ));
            }
        }
        Ok(stmts)
    }
}

#[derive(Clone, Copy)]
enum BranchBounds {
    Left {
        split_mid: u64,
    },
    Right {
        split_mid: u64,
        total_len: Option<u64>,
    },
}

struct BranchCheckSpec<'a> {
    parent_buf: &'a str,
    owned_slice: &'a str,
    sibling_slice: &'a str,
    sibling_scalars: &'a BTreeSet<String>,
    bounds: BranchBounds,
}

fn check_slice_offset(offset: u64, spec: &BranchCheckSpec<'_>) -> Result<(), ParSplitError> {
    match spec.bounds {
        BranchBounds::Left { split_mid } => {
            if offset >= split_mid {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::AccessOob,
                    format!(
                        "left branch `{}` access at offset {offset} is out of bounds for split_mid {split_mid}",
                        spec.owned_slice
                    ),
                ));
            }
            Ok(())
        }
        BranchBounds::Right {
            split_mid,
            total_len,
        } => {
            let abs = split_mid.checked_add(offset).ok_or_else(|| {
                ParSplitError::new(
                    ParSplitErrorCode::Overflow,
                    format!(
                        "right branch `{}` access split_mid ({split_mid}) + offset ({offset}) overflows u64",
                        spec.owned_slice
                    ),
                )
            })?;
            let _end = abs.checked_add(1).ok_or_else(|| {
                ParSplitError::new(
                    ParSplitErrorCode::Overflow,
                    format!(
                        "right branch `{}` byte end ({abs} + 1) overflows u64",
                        spec.owned_slice
                    ),
                )
            })?;
            if let Some(total) = total_len {
                let right_len = total.checked_sub(split_mid).ok_or_else(|| {
                    ParSplitError::new(
                        ParSplitErrorCode::LenMismatch,
                        format!("split_mid ({split_mid}) exceeds total_len ({total})"),
                    )
                })?;
                if offset >= right_len || abs >= total {
                    return Err(ParSplitError::new(
                        ParSplitErrorCode::AccessOob,
                        format!(
                            "right branch `{}` access at offset {offset} (abs {abs}) is out of bounds for right_len {right_len} (total_len {total})",
                            spec.owned_slice
                        ),
                    ));
                }
            }
            Ok(())
        }
    }
}

fn check_slice_target(target: &str, spec: &BranchCheckSpec<'_>) -> Result<(), ParSplitError> {
    if target == spec.owned_slice {
        return Ok(());
    }
    if target == spec.parent_buf {
        return Err(ParSplitError::new(
            ParSplitErrorCode::ParentFrozen,
            format!(
                "branch `{}` cannot access frozen parent buffer `{}`",
                spec.owned_slice, spec.parent_buf
            ),
        ));
    }
    Err(ParSplitError::new(
        ParSplitErrorCode::BranchEscape,
        format!(
            "branch `{}` cannot access foreign slice `{target}` (sibling is `{}`)",
            spec.owned_slice, spec.sibling_slice
        ),
    ))
}

fn check_scalar_expr(
    expr: &ParValueExpr,
    spec: &BranchCheckSpec<'_>,
    local_scalars: &BTreeSet<String>,
) -> Result<(), ParSplitError> {
    let name = match expr {
        ParValueExpr::Const(_) => return Ok(()),
        ParValueExpr::Var(v) => v.as_str(),
    };
    if local_scalars.contains(name) {
        return Ok(());
    }
    if name == spec.parent_buf {
        return Err(ParSplitError::new(
            ParSplitErrorCode::ParentFrozen,
            format!(
                "branch `{}` cannot read frozen parent buffer `{}`",
                spec.owned_slice, spec.parent_buf
            ),
        ));
    }
    if name == spec.sibling_slice || spec.sibling_scalars.contains(name) {
        return Err(ParSplitError::new(
            ParSplitErrorCode::BranchEscape,
            format!(
                "branch `{}` cannot capture sibling identifier `{name}`",
                spec.owned_slice
            ),
        ));
    }
    Err(ParSplitError::new(
        ParSplitErrorCode::BranchEscape,
        format!(
            "branch `{}` references out-of-scope identifier `{name}`",
            spec.owned_slice
        ),
    ))
}

fn insert_local_scalar(
    dst: &str,
    spec: &BranchCheckSpec<'_>,
    local_scalars: &mut BTreeSet<String>,
) -> Result<(), ParSplitError> {
    if dst == spec.parent_buf || dst == spec.owned_slice || dst == spec.sibling_slice {
        return Err(ParSplitError::new(
            ParSplitErrorCode::DuplicateBinding,
            format!("local binding `{dst}` shadows region handle"),
        ));
    }
    if !local_scalars.insert(dst.to_string()) {
        return Err(ParSplitError::new(
            ParSplitErrorCode::DuplicateBinding,
            format!("duplicate local binding `{dst}` in branch"),
        ));
    }
    Ok(())
}

fn check_branch_isolation(
    stmts: &[ParBranchStmt],
    spec: &BranchCheckSpec<'_>,
) -> Result<BTreeSet<String>, ParSplitError> {
    let mut local_scalars = BTreeSet::new();
    for stmt in stmts {
        match stmt {
            ParBranchStmt::LetLoadU8 { dst, slice, offset } => {
                check_slice_target(slice, spec)?;
                check_slice_offset(*offset, spec)?;
                insert_local_scalar(dst, spec, &mut local_scalars)?;
            }
            ParBranchStmt::StoreU8 {
                slice,
                offset,
                value,
            } => {
                check_slice_target(slice, spec)?;
                check_slice_offset(*offset, spec)?;
                check_scalar_expr(value, spec, &local_scalars)?;
            }
            ParBranchStmt::LetBinOp {
                dst,
                op: _,
                lhs,
                rhs,
            } => {
                check_scalar_expr(lhs, spec, &local_scalars)?;
                check_scalar_expr(rhs, spec, &local_scalars)?;
                insert_local_scalar(dst, spec, &mut local_scalars)?;
            }
            ParBranchStmt::LetConst { dst, value: _ } => {
                insert_local_scalar(dst, spec, &mut local_scalars)?;
            }
        }
    }
    Ok(local_scalars)
}

fn encode_value_expr(out: &mut Vec<u8>, expr: &ParValueExpr) -> Result<(), ParSplitError> {
    match expr {
        ParValueExpr::Const(v) => {
            out.push(1);
            out.extend_from_slice(&v.to_le_bytes());
        }
        ParValueExpr::Var(name) => {
            out.push(2);
            push_str_lp(out, name)?;
        }
    }
    Ok(())
}

fn encode_branch_stmts(out: &mut Vec<u8>, stmts: &[ParBranchStmt]) -> Result<(), ParSplitError> {
    push_usize_le(out, stmts.len())?;
    for stmt in stmts {
        match stmt {
            ParBranchStmt::LetLoadU8 { dst, slice, offset } => {
                out.push(1);
                push_str_lp(out, dst)?;
                push_str_lp(out, slice)?;
                out.extend_from_slice(&offset.to_le_bytes());
            }
            ParBranchStmt::StoreU8 {
                slice,
                offset,
                value,
            } => {
                out.push(2);
                push_str_lp(out, slice)?;
                out.extend_from_slice(&offset.to_le_bytes());
                encode_value_expr(out, value)?;
            }
            ParBranchStmt::LetBinOp { dst, op, lhs, rhs } => {
                out.push(3);
                push_str_lp(out, dst)?;
                out.push(op.canonical_tag());
                encode_value_expr(out, lhs)?;
                encode_value_expr(out, rhs)?;
            }
            ParBranchStmt::LetConst { dst, value } => {
                out.push(4);
                push_str_lp(out, dst)?;
                out.extend_from_slice(&value.to_le_bytes());
            }
        }
    }
    Ok(())
}

fn compute_ast_digest(
    obligation: &ParDisjointObligation,
    left_stmts: &[ParBranchStmt],
    right_stmts: &[ParBranchStmt],
    execution_admitted: bool,
    admitted: bool,
) -> Result<String, ParSplitError> {
    let ParDisjointObligation {
        parent_buf,
        split_mid,
        total_len,
        left_alias,
        right_alias,
        discharged,
    } = obligation;
    let mut payload = Vec::new();
    push_str_lp(&mut payload, parent_buf)?;
    payload.extend_from_slice(&split_mid.to_le_bytes());
    match total_len {
        Some(len) => {
            payload.push(1);
            payload.extend_from_slice(&len.to_le_bytes());
        }
        None => payload.push(0),
    }
    push_str_lp(&mut payload, left_alias)?;
    push_str_lp(&mut payload, right_alias)?;
    payload.push(u8::from(*discharged));
    encode_branch_stmts(&mut payload, left_stmts)?;
    encode_branch_stmts(&mut payload, right_stmts)?;
    payload.push(u8::from(execution_admitted));
    payload.push(u8::from(admitted));
    Ok(blake3_domain(PAR_SPLIT_AST_DOMAIN, &payload))
}

struct ParsedParSplit {
    parent_buf: String,
    split_mid: u64,
    total_len: Option<u64>,
    left_alias: String,
    right_alias: String,
    left_stmts: Vec<ParBranchStmt>,
    right_stmts: Vec<ParBranchStmt>,
}

fn parse_par_split_raw(source: &str) -> Result<ParsedParSplit, ParSplitError> {
    let tokens = tokenize_par_split(source)?;
    let mut p = Parser::new(&tokens);
    p.expect_keyword("par_split_mut")?;
    p.expect_tok(&Token::LParen)?;
    let parent_buf = p.expect_ident()?;
    p.expect_tok(&Token::Comma)?;
    let split_mid = p.expect_number()?;
    let total_len = if matches!(p.peek(), Some(Token::Comma)) {
        let _ = p.bump();
        Some(p.expect_number()?)
    } else {
        None
    };
    p.expect_tok(&Token::RParen)?;
    p.expect_tok(&Token::LBrace)?;
    p.expect_tok(&Token::Pipe)?;
    let left_alias = p.expect_ident()?;
    p.expect_tok(&Token::Pipe)?;
    let left_stmts = p.parse_branch_stmts(&Token::DoublePipe)?;
    p.expect_tok(&Token::DoublePipe)?;
    p.expect_tok(&Token::Pipe)?;
    let right_alias = p.expect_ident()?;
    p.expect_tok(&Token::Pipe)?;
    let right_stmts = p.parse_branch_stmts(&Token::RBrace)?;
    p.expect_tok(&Token::RBrace)?;
    if p.peek().is_some() {
        return Err(ParSplitError::new(
            ParSplitErrorCode::TrailingSource,
            "trailing tokens after `par_split_mut` block",
        ));
    }
    Ok(ParsedParSplit {
        parent_buf,
        split_mid,
        total_len,
        left_alias,
        right_alias,
        left_stmts,
        right_stmts,
    })
}

fn check_parsed_par_split(
    parsed: ParsedParSplit,
    explicit_total_len: Option<u64>,
) -> Result<CheckedParSplitAst, ParSplitError> {
    let ParsedParSplit {
        parent_buf,
        split_mid,
        total_len: parsed_total_len,
        left_alias,
        right_alias,
        left_stmts,
        right_stmts,
    } = parsed;
    let total_len = match (parsed_total_len, explicit_total_len) {
        (Some(p), Some(e)) if p != e => {
            return Err(ParSplitError::new(
                ParSplitErrorCode::LenMismatch,
                format!("surface total_len ({p}) disagrees with explicit total_len ({e})"),
            ));
        }
        (Some(p), _) => Some(p),
        (None, e) => e,
    };
    if let Some(total) = total_len {
        if split_mid > total {
            return Err(ParSplitError::new(
                ParSplitErrorCode::LenMismatch,
                format!("split_mid ({split_mid}) exceeds total_len ({total})"),
            ));
        }
    }
    if left_alias == right_alias || left_alias == parent_buf || right_alias == parent_buf {
        return Err(ParSplitError::new(
            ParSplitErrorCode::DuplicateBinding,
            "parent buffer and branch slice aliases must be pairwise distinct",
        ));
    }
    let empty_scalars = BTreeSet::new();
    let left_spec = BranchCheckSpec {
        parent_buf: &parent_buf,
        owned_slice: &left_alias,
        sibling_slice: &right_alias,
        sibling_scalars: &empty_scalars,
        bounds: BranchBounds::Left { split_mid },
    };
    let left_scalars = check_branch_isolation(&left_stmts, &left_spec)?;
    let right_spec = BranchCheckSpec {
        parent_buf: &parent_buf,
        owned_slice: &right_alias,
        sibling_slice: &left_alias,
        sibling_scalars: &left_scalars,
        bounds: BranchBounds::Right {
            split_mid,
            total_len,
        },
    };
    let _right_scalars = check_branch_isolation(&right_stmts, &right_spec)?;
    let obligation = ParDisjointObligation {
        parent_buf: parent_buf.clone(),
        split_mid,
        total_len,
        left_alias: left_alias.clone(),
        right_alias: right_alias.clone(),
        discharged: true,
    };
    let execution_admitted = false;
    let admitted = false;
    let ast_blake3 = compute_ast_digest(
        &obligation,
        &left_stmts,
        &right_stmts,
        execution_admitted,
        admitted,
    )?;
    Ok(CheckedParSplitAst {
        parent_buf,
        split_mid,
        total_len,
        left_alias,
        right_alias,
        left_stmts,
        right_stmts,
        obligation,
        ast_blake3,
        execution_admitted,
        admitted,
    })
}

/// Parses and statically checks:
/// `par_split_mut(<buf>, <mid>[, <total_len>]) { |<left>| <stmts> || |<right>| <stmts> }`
///
/// Enforces whole-input exhaustion (`E_PAR_TRAILING_SOURCE`), strict parent freeze
/// (`E_PAR_PARENT_FROZEN`), branch isolation (`E_PAR_BRANCH_ESCAPE`), and per-branch
/// byte bounds (`E_PAR_ACCESS_OOB` / `E_PAR_OVERFLOW`).
pub fn parse_and_check_par_split_mut(source: &str) -> Result<CheckedParSplitAst, ParSplitError> {
    let parsed = parse_par_split_raw(source)?;
    check_parsed_par_split(parsed, None)
}

/// Parses and statically checks a `par_split_mut` block against an explicit buffer `total_len`,
/// enforcing both `offset < split_mid` on the left slice and `offset < total_len - split_mid`
/// (with pre-wrap checked `split_mid + offset < total_len`) on the right slice.
pub fn parse_and_check_par_split_mut_with_len(
    source: &str,
    total_len: u64,
) -> Result<CheckedParSplitAst, ParSplitError> {
    let parsed = parse_par_split_raw(source)?;
    check_parsed_par_split(parsed, Some(total_len))
}

// ============================================================================
// Multi-Worker `.nssa` Disjoint Partition Validation & Deterministic Dispatch
// ============================================================================

/// Sealed validated worker `.nssa` entrypoint bound to a strictly disjoint chunk `[offset, offset + len)`.
///
/// External callers cannot construct or forge this type directly:
///
/// ```compile_fail,E0451
/// use noble_ssa::par_split_mut::NativeWorkerDispatchEntry;
/// let _forged = NativeWorkerDispatchEntry {
///     worker_index: 0,
///     fn_name: String::from("forged"),
///     offset: 0,
///     len: 32,
///     nssa_source: String::new(),
///     ssa_blake3: String::new(),
///     merkle_blake3: String::new(),
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct NativeWorkerDispatchEntry {
    worker_index: usize,
    fn_name: String,
    offset: usize,
    len: usize,
    nssa_source: String,
    ssa_blake3: String,
    merkle_blake3: String,
}

impl NativeWorkerDispatchEntry {
    pub const fn worker_index(&self) -> usize {
        self.worker_index
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub const fn offset(&self) -> usize {
        self.offset
    }

    pub const fn len(&self) -> usize {
        self.len
    }

    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn nssa_source(&self) -> &str {
        &self.nssa_source
    }

    pub fn ssa_blake3(&self) -> &str {
        &self.ssa_blake3
    }

    pub fn merkle_blake3(&self) -> &str {
        &self.merkle_blake3
    }
}

/// Sealed multi-worker `.nssa` disjoint dispatch plan minted ONLY after validating exact-cover
/// non-overlapping partition offsets, StoreWorld `.nssa` round-trip parsing, and per-worker
/// `@pre writable_const 0 <= chunk_len` bounds.
///
/// External callers cannot construct or forge this type directly:
///
/// ```compile_fail,E0451
/// use noble_ssa::par_split_mut::{DisjointPartitionPlan, VerifiedNativeDispatchPlan};
/// let _forged = VerifiedNativeDispatchPlan {
///     total_len: 64,
///     partition: DisjointPartitionPlan::uniform_chunks(64, 32).unwrap(),
///     workers: Vec::new(),
///     dispatch_blake3: String::new(),
///     execution_admitted: true,
///     admitted: true,
/// };
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNativeDispatchPlan {
    total_len: usize,
    partition: DisjointPartitionPlan,
    workers: Vec<NativeWorkerDispatchEntry>,
    dispatch_blake3: String,
    execution_admitted: bool,
    admitted: bool,
}

impl VerifiedNativeDispatchPlan {
    /// Validate an ordered slice of `(expected_fn_name, offset, len, worker_nssa_source)` entries
    /// covering `[0, total_len)` with zero overlaps, zero gaps, and verified per-worker StoreWorld
    /// `@pre writable_const` bounds.
    pub fn from_native_workers(
        total_len: usize,
        raw_workers: &[(&str, usize, usize, &str)],
    ) -> Result<Self, ParSplitError> {
        if total_len == 0 || raw_workers.is_empty() {
            return Err(ParSplitError::new(
                ParSplitErrorCode::EmptyPartition,
                "native worker dispatch requires non-zero total_len and at least one worker",
            ));
        }
        if raw_workers.len() > MAX_PAR_CHUNKS {
            return Err(ParSplitError::new(
                ParSplitErrorCode::TooManyChunks,
                format!(
                    "worker count {} exceeds MAX_PAR_CHUNKS ({MAX_PAR_CHUNKS})",
                    raw_workers.len()
                ),
            ));
        }

        let registry = CalleeRegistry::with_builtin_proved_kernels();
        let mut cursor: usize = 0;
        let mut lengths: Vec<usize> = Vec::with_capacity(raw_workers.len());
        let mut entries: Vec<NativeWorkerDispatchEntry> = Vec::with_capacity(raw_workers.len());

        for (worker_index, &(expected_fn, offset, len, nssa_src)) in raw_workers.iter().enumerate()
        {
            if offset != cursor {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::LenMismatch,
                    format!(
                        "worker {worker_index} (`{expected_fn}`) starts at offset {offset}, expected contiguous non-overlapping offset {cursor}"
                    ),
                ));
            }
            let next_cursor = cursor.checked_add(len).ok_or_else(|| {
                ParSplitError::new(
                    ParSplitErrorCode::Overflow,
                    format!("worker {worker_index} (`{expected_fn}`) offset + len overflows usize"),
                )
            })?;
            let parsed = parse_store_world_ssa(nssa_src, &registry).map_err(|e| {
                ParSplitError::new(
                    ParSplitErrorCode::Syntax,
                    format!(
                        "worker {worker_index} (`{expected_fn}`) .nssa parse failed ({}): {}",
                        e.code, e.message
                    ),
                )
            })?;
            if parsed.fn_name() != expected_fn {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::Syntax,
                    format!(
                        "worker {worker_index} expected fn `{expected_fn}`, parsed `{}`",
                        parsed.fn_name()
                    ),
                ));
            }
            if parsed.arity() == 0 {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::Syntax,
                    format!("worker {worker_index} (`{expected_fn}`) must take buffer param 0"),
                ));
            }
            let len_u64 = u64::try_from(len).map_err(|_| {
                ParSplitError::new(ParSplitErrorCode::Overflow, "worker len exceeds u64")
            })?;
            let StoreWorldEntryPre {
                readable_const,
                writable_const,
                readable_slices,
                writable_tables,
                arg_bounds: _,
                has_world_token: _,
            } = parsed.entry_pre();
            if writable_const.len() != 1 {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::AccessOob,
                    format!(
                        "worker {worker_index} (`{expected_fn}`) must declare exactly one `@pre writable_const 0 {len_u64}`, found {} entries",
                        writable_const.len()
                    ),
                ));
            }
            let (wc_arg, wc_len) = writable_const[0];
            if wc_arg != 0 || wc_len != len_u64 {
                return Err(ParSplitError::new(
                    ParSplitErrorCode::AccessOob,
                    format!(
                        "worker {worker_index} (`{expected_fn}`) declares \
                         `@pre writable_const {wc_arg} {wc_len}`, expected exact \
                         `@pre writable_const 0 {len_u64}`"
                    ),
                ));
            }
            for &(rc_arg, rc_len) in readable_const {
                if rc_arg != 0 || rc_len > len_u64 {
                    return Err(ParSplitError::new(
                        ParSplitErrorCode::AccessOob,
                        format!(
                            "worker {worker_index} (`{expected_fn}`) `@pre readable_const \
                             {rc_arg} {rc_len}` widens access beyond arg 0 chunk len {len_u64}"
                        ),
                    ));
                }
            }
            for &(rs_ptr, _rs_len, rs_max) in readable_slices {
                if rs_ptr != 0 || rs_max > len_u64 {
                    return Err(ParSplitError::new(
                        ParSplitErrorCode::AccessOob,
                        format!(
                            "worker {worker_index} (`{expected_fn}`) `@pre readable_slice \
                             {rs_ptr} _ {rs_max}` widens access beyond arg 0 chunk len {len_u64}"
                        ),
                    ));
                }
            }
            for wt in writable_tables {
                let WritableTableExtent {
                    ptr_arg,
                    cap_arg: _,
                    elem_stride,
                    max_cap,
                } = *wt;
                let span_exceeds = elem_stride
                    .checked_mul(max_cap)
                    .is_none_or(|span| span > len_u64);
                if ptr_arg != 0 || span_exceeds {
                    return Err(ParSplitError::new(
                        ParSplitErrorCode::AccessOob,
                        format!(
                            "worker {worker_index} (`{expected_fn}`) `@pre writable_table \
                             {ptr_arg} _ {elem_stride} {max_cap}` widens access beyond \
                             arg 0 chunk len {len_u64}"
                        ),
                    ));
                }
            }
            let merkle = hash_store_world_as_merkle_v2(&parsed).map_err(|e| {
                ParSplitError::new(
                    ParSplitErrorCode::Syntax,
                    format!(
                        "worker {worker_index} (`{expected_fn}`) Merkle hash failed ({}): {}",
                        e.code, e.message
                    ),
                )
            })?;

            entries.push(NativeWorkerDispatchEntry {
                worker_index,
                fn_name: expected_fn.to_string(),
                offset,
                len,
                nssa_source: nssa_src.to_string(),
                ssa_blake3: parsed.ssa_blake3().to_string(),
                merkle_blake3: merkle.merkle_blake3.as_str().to_string(),
            });
            lengths.push(len);
            cursor = next_cursor;
        }

        if cursor != total_len {
            return Err(ParSplitError::new(
                ParSplitErrorCode::LenMismatch,
                format!("worker extents sum to {cursor}, expected total_len {total_len}"),
            ));
        }

        let partition = DisjointPartitionPlan::from_chunk_lengths(total_len, &lengths)?;
        let execution_admitted = false;
        let admitted = false;
        let dispatch_blake3 = compute_native_dispatch_digest(
            total_len,
            partition.partition_blake3(),
            &entries,
            execution_admitted,
            admitted,
        )?;
        Ok(Self {
            total_len,
            partition,
            workers: entries,
            dispatch_blake3,
            execution_admitted,
            admitted,
        })
    }

    /// Validate and lift a [`ParSplitNativeDispatchPlan`] produced by `structured_frontend` into a
    /// [`VerifiedNativeDispatchPlan`], cross-checking every worker `.nssa` digest and chunk bound.
    pub fn from_structured_plan(plan: &ParSplitNativeDispatchPlan) -> Result<Self, ParSplitError> {
        let total_len = usize::try_from(plan.total_len()).map_err(|_| {
            ParSplitError::new(
                ParSplitErrorCode::Overflow,
                "plan total_len overflows usize",
            )
        })?;
        let left_offset = usize::try_from(plan.left_offset()).map_err(|_| {
            ParSplitError::new(ParSplitErrorCode::Overflow, "left_offset overflows usize")
        })?;
        let left_len = usize::try_from(plan.left_len()).map_err(|_| {
            ParSplitError::new(ParSplitErrorCode::Overflow, "left_len overflows usize")
        })?;
        let right_offset = usize::try_from(plan.right_offset()).map_err(|_| {
            ParSplitError::new(ParSplitErrorCode::Overflow, "right_offset overflows usize")
        })?;
        let right_len = usize::try_from(plan.right_len()).map_err(|_| {
            ParSplitError::new(ParSplitErrorCode::Overflow, "right_len overflows usize")
        })?;

        let raw_workers = [
            (
                plan.left_worker_fn(),
                left_offset,
                left_len,
                plan.left_worker_nssa(),
            ),
            (
                plan.right_worker_fn(),
                right_offset,
                right_len,
                plan.right_worker_nssa(),
            ),
        ];
        let verified = Self::from_native_workers(total_len, &raw_workers)?;
        if verified.workers[0].ssa_blake3 != plan.left_ssa_blake3().as_str()
            || verified.workers[0].merkle_blake3 != plan.left_merkle_blake3().as_str()
            || verified.workers[1].ssa_blake3 != plan.right_ssa_blake3().as_str()
            || verified.workers[1].merkle_blake3 != plan.right_merkle_blake3().as_str()
        {
            return Err(ParSplitError::new(
                ParSplitErrorCode::Syntax,
                "worker .nssa BLAKE3 digest disagrees with structured ParSplitNativeDispatchPlan",
            ));
        }
        Ok(verified)
    }

    pub const fn total_len(&self) -> usize {
        self.total_len
    }

    pub const fn partition(&self) -> &DisjointPartitionPlan {
        &self.partition
    }

    pub fn workers(&self) -> &[NativeWorkerDispatchEntry] {
        &self.workers
    }

    pub fn dispatch_blake3(&self) -> &str {
        &self.dispatch_blake3
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }
}

fn compute_native_dispatch_digest(
    total_len: usize,
    partition_blake3: &str,
    workers: &[NativeWorkerDispatchEntry],
    execution_admitted: bool,
    admitted: bool,
) -> Result<String, ParSplitError> {
    let mut payload = Vec::new();
    push_usize_le(&mut payload, total_len)?;
    push_str_lp(&mut payload, partition_blake3)?;
    push_usize_le(&mut payload, workers.len())?;
    for w in workers {
        let NativeWorkerDispatchEntry {
            worker_index,
            fn_name,
            offset,
            len,
            nssa_source: _,
            ssa_blake3,
            merkle_blake3,
        } = w;
        push_usize_le(&mut payload, *worker_index)?;
        push_str_lp(&mut payload, fn_name)?;
        push_usize_le(&mut payload, *offset)?;
        push_usize_le(&mut payload, *len)?;
        push_str_lp(&mut payload, ssa_blake3)?;
        push_str_lp(&mut payload, merkle_blake3)?;
    }
    payload.push(u8::from(execution_admitted));
    payload.push(u8::from(admitted));
    Ok(blake3_domain(PAR_SPLIT_NATIVE_DISPATCH_DOMAIN, &payload))
}

fn fnv1a_slice_with_ret(ret_val: u64, slice: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ ret_val;
    for &b in slice {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Deterministically execute a [`VerifiedNativeDispatchPlan`] across strictly disjoint `&mut [u8]`
/// chunks of `buf` under any [`ParSplitSchedule`], preserving bit-for-bit 4-schedule invariance
/// (`Sequential == ChaosReverse == ChaosDeterministicShuffle == ScopedThreads`).
pub fn execute_native_worker_dispatch(
    buf: &mut [u8],
    plan: &VerifiedNativeDispatchPlan,
    extra_scalar_args: &[u64],
    schedule: ParSplitSchedule,
) -> Result<ParSplitMutReceipt, ParSplitError> {
    let mut parsed_asts = Vec::with_capacity(plan.workers().len());
    for worker in plan.workers() {
        let ast = parse_store_world_ast(worker.nssa_source()).map_err(|e| {
            ParSplitError::kernel_failed(
                worker.worker_index(),
                format!("flat_eval AST parse failed: {e}"),
            )
        })?;
        parsed_asts.push(ast);
    }

    let base_addr: u64 = 0x1_0000;
    let max_steps: u64 = 1 << 20;
    execute_par_split_mut(buf, plan.partition(), schedule, |chunk_idx, slice| {
        let ast = parsed_asts.get(chunk_idx).ok_or_else(|| {
            ParSplitError::kernel_failed(chunk_idx, "missing parsed worker AST for chunk")
        })?;
        let mut regions = [FlatMemRegion::writable(base_addr, slice.to_vec())];
        let mut args = Vec::with_capacity(1 + extra_scalar_args.len());
        args.push(base_addr);
        args.extend_from_slice(extra_scalar_args);
        let ret_val = eval_store_world_ast_flat_regions(ast, &args, &mut regions, max_steps)
            .map_err(|e| {
                ParSplitError::kernel_failed(
                    chunk_idx,
                    format!("worker `{}` flat_eval failed: {e}", ast.fn_name()),
                )
            })?;
        slice.copy_from_slice(&regions[0].bytes);
        Ok(fnv1a_slice_with_ret(ret_val, slice))
    })
}
