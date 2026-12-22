#![forbid(unsafe_code)]
//! Merkle-Sealed Base-Export Prefix Checkpoint for Option B (`delta_export.rs`).
//!
//! Authenticates a deterministic `leanexport` NDJSON base-closure prefix via streaming BLAKE3
//! against a triple-kernel-verified base export (`nanoda_bin` 8 MiB + `con-ron --verified` +
//! `leanchecker-paranoid --fresh --from-export`), forks the immutable base `OptionBExportDag`
//! without copying `expr.slab`/`expr.aux`, and parses/audits ONLY the delta slice with exact
//! bit-for-bit parity against full `verify_option_b_export_file`.
//!
//! NEVER bypasses triple-kernel replay for candidate release receipts.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{self, Read};

use super::custody::{
    PinnedToolchain, ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use super::option_b_sandbox::{
    audit_parsed_dag, encode_hex32, preverify_base_dag,
    replay_sealed_export_triple_kernel_raw, ConRonJobs, FrozenBaseExportDag, OptionBExportDag,
    OptionBExprAst, OptionBPinnedBaseClosure, OptionBReplayVerdict, Statement,
    OptionBTargetBinding, PreverifiedBaseAudit, SealedExportFile, VerifiedOptionBExport,
};

pub const E_OPTB_DELTA_PREFIX_MISMATCH: &str = "E_OPTB_DELTA_PREFIX_MISMATCH";
pub const E_OPTB_DELTA_CLOSURE_MISMATCH: &str = "E_OPTB_DELTA_CLOSURE_MISMATCH";
pub const E_OPTB_DELTA_CHECKPOINT_UNVERIFIED: &str = "E_OPTB_DELTA_CHECKPOINT_UNVERIFIED";
pub const E_OPTB_DELTA_CACHE_POLICY: &str = "E_OPTB_DELTA_CACHE_POLICY";
pub const DEFAULT_MAX_CHECKPOINT_ENTRIES: usize = 16;
pub const MAX_CHECKPOINT_ENTRIES: usize = 64;

struct HashingReader<R> { inner: R, hasher: blake3::Hasher, bytes_read: u64 }

impl<R> HashingReader<R> {
    fn new(inner: R) -> Self { Self { inner, hasher: blake3::Hasher::new(), bytes_read: 0 } }
    fn finish(self) -> ([u8; 32], u64) { (*self.hasher.finalize().as_bytes(), self.bytes_read) }
}

impl<R: Read> Read for HashingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        if n > 0 { self.hasher.update(&buf[..n]); self.bytes_read = self.bytes_read.saturating_add(n as u64); }
        Ok(n)
    }
}

/// Private-constructor, zero-`Deserialize` Merkle-sealed checkpoint of a triple-kernel-verified
/// Option B base-closure NDJSON export prefix.
pub struct VerifiedBaseExportCheckpoint {
    prefix_byte_len: u64,
    prefix_blake3: [u8; 32],
    base_closure_blake3: [u8; 32],
    base_decl_count: usize,
    base_top_level_decl_count: usize,
    frozen_dag: FrozenBaseExportDag,
    preverified: PreverifiedBaseAudit,
}

/// Private-constructor, zero-`Deserialize` delta audit witness + structured telemetry returned by
/// [`VerifiedBaseExportCheckpoint::verify_candidate_export_file`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaExportAudit {
    verified: VerifiedOptionBExport, base_decl_count: usize, delta_decl_count: usize,
    base_top_level_decl_count: usize, delta_top_level_decl_count: usize,
    prefix_byte_len: u64, delta_byte_len: u64, prefix_blake3: [u8; 32], delta_blake3: [u8; 32],
    prefix_auth_us: u64, delta_audit_us: u64,
}
impl DeltaExportAudit {
    pub fn verified(&self) -> &VerifiedOptionBExport { &self.verified }
    pub fn into_verified(self) -> VerifiedOptionBExport { self.verified }
    pub const fn base_decl_count(&self) -> usize { self.base_decl_count }
    pub const fn delta_decl_count(&self) -> usize { self.delta_decl_count }
    pub const fn base_top_level_decl_count(&self) -> usize { self.base_top_level_decl_count }
    pub const fn delta_top_level_decl_count(&self) -> usize { self.delta_top_level_decl_count }
    pub const fn prefix_byte_len(&self) -> u64 { self.prefix_byte_len }
    pub const fn delta_byte_len(&self) -> u64 { self.delta_byte_len }
    pub const fn prefix_blake3(&self) -> [u8; 32] { self.prefix_blake3 }
    pub const fn delta_blake3(&self) -> [u8; 32] { self.delta_blake3 }
    pub const fn prefix_auth_us(&self) -> u64 { self.prefix_auth_us }
    pub const fn delta_audit_us(&self) -> u64 { self.delta_audit_us }
}

fn stream_hash_exact_prefix<R: Read>(reader: &mut R, prefix_len: u64) -> Result<[u8; 32], ReleaseDenial> {
    let (mut hasher, mut remaining, mut buf) = (blake3::Hasher::new(), prefix_len, [0u8; 64 * 1024]);
    while remaining > 0 {
        let want = (buf.len() as u64).min(remaining) as usize;
        let n = reader.read(&mut buf[..want]).map_err(|e| ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("failed reading candidate export prefix: {e}")))?;
        if n == 0 { return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate export ended prematurely ({remaining} prefix bytes short)"))); }
        hasher.update(&buf[..n]);
        remaining = remaining.saturating_sub(n as u64);
    }
    Ok(*hasher.finalize().as_bytes())
}

fn ensure_trailing_newline(base_sealed: &SealedExportFile) -> Result<(), ReleaseDenial> {
    let len = base_sealed.byte_len();
    if len == 0 { return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, "base export checkpoint cannot be empty")); }
    let (mut f, mut b) = (base_sealed.open_verified()?, [0u8; 1]);
    std::io::Seek::seek(&mut f, io::SeekFrom::Start(len.saturating_sub(1))).map_err(|e| ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("failed seeking base export tail: {e}")))?;
    f.read_exact(&mut b).map_err(|e| ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("failed reading base export tail: {e}")))?;
    if b[0] != b'\n' { return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, "base export checkpoint MUST end with trailing newline")); }
    Ok(())
}

impl VerifiedBaseExportCheckpoint {
    pub const fn prefix_byte_len(&self) -> u64 { self.prefix_byte_len }
    pub const fn prefix_blake3(&self) -> [u8; 32] { self.prefix_blake3 }
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.base_closure_blake3 }
    pub const fn base_decl_count(&self) -> usize { self.base_decl_count }
    pub const fn base_top_level_decl_count(&self) -> usize { self.base_top_level_decl_count }
    pub const fn base_line_count(&self) -> usize { self.frozen_dag.line_count }

    /// Mint a checkpoint from a base `SealedExportFile` that has ALREADY passed full triple-kernel
    /// replay (`OptionBReplayVerdict`).
    pub fn from_triple_kernel_verified_base(
        base_sealed: &SealedExportFile, base_verdict: &OptionBReplayVerdict, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<Self, ReleaseDenial> {
        let (dag, line_count) = OptionBExportDag::parse_sealed_with_lines(base_sealed)?;
        let (base_decl_count, base_top_level_decl_count) = (dag.decl_count(), dag.top_level_decl_count);
        if base_verdict.export_blake3() != base_sealed.export_blake3()
            || base_verdict.trust_model() != RELEASE_TRUST_MODEL
            || !base_verdict.leanchecker_paranoid_passed()
            || base_verdict.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES
            || base_verdict.nanoda_declarations_checked() != base_decl_count
            || base_verdict.con_ron_declarations_checked() != base_top_level_decl_count
        {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CHECKPOINT_UNVERIFIED, "VerifiedBaseExportCheckpoint requires a matching triple-kernel OptionBReplayVerdict"));
        }
        Self::seal_from_parsed(base_sealed, dag, line_count, pinned_base)
    }

    /// Parse a base-closure `SealedExportFile`, pre-audit it against `pinned_base`, verify it live
    /// through ALL THREE pinned independent kernels, and seal a [`VerifiedBaseExportCheckpoint`].
    pub fn build_and_verify_base(
        base_sealed: &SealedExportFile, pinned_base: &OptionBPinnedBaseClosure,
        toolchain: &PinnedToolchain, timeout_ms: u64, con_ron_jobs: ConRonJobs,
    ) -> Result<Self, ReleaseDenial> {
        ensure_trailing_newline(base_sealed)?;
        let (dag, line_count) = OptionBExportDag::parse_sealed_with_lines(base_sealed)?;
        let preverified = preverify_base_dag(&dag, pinned_base)?;
        let (base_decl_count, base_top_level_decl_count) = (dag.decl_count(), dag.top_level_decl_count);
        let (nan_checked, cr_checked) = replay_sealed_export_triple_kernel_raw(
            base_sealed, pinned_base.closure_id(), base_decl_count, base_top_level_decl_count, toolchain, timeout_ms, con_ron_jobs,
        )?;
        if nan_checked != base_decl_count || cr_checked != base_top_level_decl_count {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CHECKPOINT_UNVERIFIED, "base export triple-kernel declaration count mismatch"));
        }
        let frozen_dag = dag.into_frozen_base(line_count)?;
        Ok(Self {
            prefix_byte_len: base_sealed.byte_len(), prefix_blake3: base_sealed.export_blake3(),
            base_closure_blake3: preverified.closure_blake3, base_decl_count, base_top_level_decl_count, frozen_dag, preverified,
        })
    }

    fn seal_from_parsed(base_sealed: &SealedExportFile, dag: OptionBExportDag, line_count: usize, pinned_base: &OptionBPinnedBaseClosure) -> Result<Self, ReleaseDenial> {
        ensure_trailing_newline(base_sealed)?;
        let preverified = preverify_base_dag(&dag, pinned_base)?;
        let (base_decl_count, base_top_level_decl_count) = (dag.decl_count(), dag.top_level_decl_count);
        let frozen_dag = dag.into_frozen_base(line_count)?;
        Ok(Self {
            prefix_byte_len: base_sealed.byte_len(), prefix_blake3: base_sealed.export_blake3(),
            base_closure_blake3: preverified.closure_blake3, base_decl_count, base_top_level_decl_count, frozen_dag, preverified,
        })
    }

    /// Authenticate the candidate export's base prefix in streaming BLAKE3, parse ONLY the delta
    /// slice onto a zero-copy fork of the base DAG, and run the complete consumer AST/C1/H1 audit
    /// using an explicitly injected monotonic microsecond clock (FCIS: zero ambient clock reads).
    fn verify_after_prefix<R: Read>(
        &self, candidate_sealed: &SealedExportFile, delta_reader: R, prefix_auth_us: u64,
        statement: Statement<'_>, pinned_base: &OptionBPinnedBaseClosure, now_us: &dyn Fn() -> u64,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        let (t_delta, mut dag, mut hashing_reader) = (now_us(), OptionBExportDag::fork_from_frozen(&self.frozen_dag), HashingReader::new(delta_reader));
        let (_, _) = dag.parse_ndjson_lines_into(&mut hashing_reader, self.frozen_dag.line_count)?;
        let (delta_blake3, delta_byte_len) = hashing_reader.finish();
        let expected_delta_len = candidate_sealed.byte_len().saturating_sub(self.prefix_byte_len);
        if delta_byte_len != expected_delta_len {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate delta byte count {delta_byte_len} != expected {expected_delta_len}")));
        }
        let verified = audit_parsed_dag(&dag, candidate_sealed, statement, pinned_base, Some(&self.preverified))?;
        let (delta_audit_us, delta_decl_count, delta_top_level_decl_count) = (
            now_us().saturating_sub(t_delta), verified.dag_decl_count().saturating_sub(self.base_decl_count),
            verified.dag_top_level_decl_count().saturating_sub(self.base_top_level_decl_count),
        );
        Ok(DeltaExportAudit {
            verified, base_decl_count: self.base_decl_count, delta_decl_count,
            base_top_level_decl_count: self.base_top_level_decl_count, delta_top_level_decl_count,
            prefix_byte_len: self.prefix_byte_len, delta_byte_len, prefix_blake3: self.prefix_blake3,
            delta_blake3, prefix_auth_us, delta_audit_us,
        })
    }
    pub fn verify_candidate_export_file_with_clock(
        &self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
        now_us: &dyn Fn() -> u64,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        let actual_closure = pinned_base.closure_blake3();
        if actual_closure != self.base_closure_blake3 {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CLOSURE_MISMATCH, format!("checkpoint base closure `{}` disagrees with requested `{}`", encode_hex32(&self.base_closure_blake3), encode_hex32(&actual_closure))));
        }
        let total_len = candidate_sealed.byte_len();
        if total_len < self.prefix_byte_len {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate export ({total_len} B) is shorter than checkpoint base prefix ({} B)", self.prefix_byte_len)));
        }
        let (t_prefix, mut file) = (now_us(), candidate_sealed.open_verified()?);
        let actual_prefix = stream_hash_exact_prefix(&mut file, self.prefix_byte_len)?;
        if actual_prefix != self.prefix_blake3 {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate export base prefix BLAKE3 `{}` disagrees with checkpoint `{}`", encode_hex32(&actual_prefix), encode_hex32(&self.prefix_blake3))));
        }
        self.verify_after_prefix(candidate_sealed, file, now_us().saturating_sub(t_prefix), Statement::External(binding, expected_prop), pinned_base, now_us)
    }

    pub fn verify_candidate_export_file(
        &self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        self.verify_candidate_export_file_with_clock(candidate_sealed, binding, expected_prop, pinned_base, &|| 0)
    }

    pub fn verify_candidate_export_bytes(
        &self, raw_ndjson: &[u8], binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        let sealed = SealedExportFile::from_reader(io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1))?;
        self.verify_candidate_export_file(&sealed, binding, expected_prop, pinned_base)
    }
}

/// Explicit base-closure profile tag (`NobleBaseDefs`, `StoreWorld`, `RegAllocLinked`, `Custom`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BaseClosureProfile { NobleBaseDefs, StoreWorld, RegAllocLinked, Custom }
impl BaseClosureProfile {
    pub fn from_closure_id(closure_id: &str) -> Self {
        match closure_id {
            "compiled-in-noble-base-defs/v1" => Self::NobleBaseDefs,
            "compiled-in-store-world/v2" => Self::StoreWorld,
            "compiled-in-regalloc-linked/v1" | "compiled-in-regalloc-linked/v2" => Self::RegAllocLinked,
            _ => Self::Custom,
        }
    }
}

/// Content-addressed key `(base_closure_blake3, prefix_blake3)` for [`BaseExportCheckpointCache`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckpointCacheKey { base_closure_blake3: [u8; 32], prefix_blake3: [u8; 32] }
impl CheckpointCacheKey {
    pub const fn new(base_closure_blake3: [u8; 32], prefix_blake3: [u8; 32]) -> Self { Self { base_closure_blake3, prefix_blake3 } }
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.base_closure_blake3 }
    pub const fn prefix_blake3(&self) -> [u8; 32] { self.prefix_blake3 }
}

/// Deterministic hit/miss/eviction telemetry snapshot for [`BaseExportCheckpointCache`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckpointCacheStats { pub entries: usize, pub capacity: usize, pub hits: u64, pub misses: u64, pub evictions: u64 }

/// Bounded multi-closure registry of Merkle-sealed [`VerifiedBaseExportCheckpoint`] instances keyed
/// strictly by `(base_closure_blake3, prefix_blake3)`. Never bypasses triple-kernel candidate replay.
pub struct BaseExportCheckpointCache {
    max_entries: usize,
    entries: BTreeMap<CheckpointCacheKey, (BaseClosureProfile, VerifiedBaseExportCheckpoint)>,
    order: VecDeque<CheckpointCacheKey>,
    hits: u64, misses: u64, evictions: u64,
}
impl BaseExportCheckpointCache {
    pub fn new(max_entries: usize) -> Result<Self, ReleaseDenial> {
        if max_entries == 0 || max_entries > MAX_CHECKPOINT_ENTRIES {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CACHE_POLICY, format!("checkpoint cache capacity {max_entries} outside 1..={MAX_CHECKPOINT_ENTRIES}")));
        }
        Ok(Self { max_entries, entries: BTreeMap::new(), order: VecDeque::with_capacity(max_entries), hits: 0, misses: 0, evictions: 0 })
    }
    pub fn insert(&mut self, profile: BaseClosureProfile, checkpoint: VerifiedBaseExportCheckpoint) -> CheckpointCacheKey {
        let key = CheckpointCacheKey::new(checkpoint.base_closure_blake3(), checkpoint.prefix_blake3());
        if let std::collections::btree_map::Entry::Occupied(mut e) = self.entries.entry(key) { e.insert((profile, checkpoint)); return key; }
        while self.entries.len() >= self.max_entries {
            let Some(oldest) = self.order.pop_front() else { break; };
            if self.entries.remove(&oldest).is_some() { self.evictions = self.evictions.saturating_add(1); }
        }
        self.entries.insert(key, (profile, checkpoint));
        self.order.push_back(key);
        key
    }
    pub fn get(&self, key: &CheckpointCacheKey) -> Option<&VerifiedBaseExportCheckpoint> { self.entries.get(key).map(|(_, ckpt)| ckpt) }
    pub fn profile_of(&self, key: &CheckpointCacheKey) -> Option<BaseClosureProfile> { self.entries.get(key).map(|(p, _)| *p) }
    pub fn stats(&self) -> CheckpointCacheStats { CheckpointCacheStats { entries: self.entries.len(), capacity: self.max_entries, hits: self.hits, misses: self.misses, evictions: self.evictions } }
    /// Authenticate a candidate export against the cached checkpoint matching
    /// `(pinned_base.closure_blake3(), streaming_prefix_blake3)` and audit only the delta slice.
    pub fn verify_candidate_export_file_with_clock(
        &mut self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
        now_us: &dyn Fn() -> u64,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        let closure_b3 = pinned_base.closure_blake3();
        let prefix_lens: BTreeSet<u64> = self.entries.iter().filter(|(k, _)| k.base_closure_blake3 == closure_b3).map(|(_, (_, ckpt))| ckpt.prefix_byte_len()).collect();
        if prefix_lens.is_empty() {
            self.misses = self.misses.saturating_add(1);
            return Err(ReleaseDenial::new(E_OPTB_DELTA_CLOSURE_MISMATCH, format!("no cached checkpoint registered for base closure `{}`", encode_hex32(&closure_b3))));
        }
        let (total_len, t_prefix, mut matched) = (candidate_sealed.byte_len(), now_us(), None);
        for prefix_len in prefix_lens.into_iter().rev() {
            if total_len < prefix_len { continue; }
            let mut file = candidate_sealed.open_verified()?;
            let key = CheckpointCacheKey::new(closure_b3, stream_hash_exact_prefix(&mut file, prefix_len)?);
            if self.entries.get(&key).is_some_and(|(_, c)| c.prefix_byte_len() == prefix_len && c.prefix_blake3() == key.prefix_blake3() && c.base_closure_blake3() == closure_b3) { matched = Some((key, file)); break; }
        }
        let prefix_auth_us = now_us().saturating_sub(t_prefix);
        let Some((hit_key, file)) = matched else {
            self.misses = self.misses.saturating_add(1);
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate export prefix matched zero cached checkpoints for closure `{}`", encode_hex32(&closure_b3))));
        };
        let Some((_, ckpt)) = self.entries.get(&hit_key) else { self.misses = self.misses.saturating_add(1); return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, "matched checkpoint absent from cache")); };
        self.hits = self.hits.saturating_add(1);
        ckpt.verify_after_prefix(candidate_sealed, file, prefix_auth_us, Statement::External(binding, expected_prop), pinned_base, now_us)
    }
    pub fn verify_candidate_export_file(&mut self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure) -> Result<DeltaExportAudit, ReleaseDenial> {
        self.verify_candidate_export_file_with_clock(candidate_sealed, binding, expected_prop, pinned_base, &|| 0)
    }
    pub fn verify_candidate_export_bytes(&mut self, raw_ndjson: &[u8], binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure) -> Result<DeltaExportAudit, ReleaseDenial> {
        let sealed = SealedExportFile::from_reader(io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1))?;
        self.verify_candidate_export_file(&sealed, binding, expected_prop, pinned_base)
    }
}

