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
    audit_parsed_dag_with_authority, encode_hex32, preverify_base_dag,
    replay_sealed_export_triple_kernel_raw, ConRonJobs, FrozenBaseExportDag, OptionBExportDag,
    OptionBExprAst, OptionBPinnedBaseClosure, OptionBReplayVerdict, OptionBStatementAuthority,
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
/// [`VerifiedBaseExportCheckpoint::verify_candidate_export_file_with_authority`].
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
        binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst,
        pinned_base: &OptionBPinnedBaseClosure, authority: OptionBStatementAuthority, now_us: &dyn Fn() -> u64,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        let (t_delta, mut dag, mut hashing_reader) = (now_us(), OptionBExportDag::fork_from_frozen(&self.frozen_dag), HashingReader::new(delta_reader));
        let (_, _) = dag.parse_ndjson_lines_into(&mut hashing_reader, self.frozen_dag.line_count)?;
        let (delta_blake3, delta_byte_len) = hashing_reader.finish();
        let expected_delta_len = candidate_sealed.byte_len().saturating_sub(self.prefix_byte_len);
        if delta_byte_len != expected_delta_len {
            return Err(ReleaseDenial::new(E_OPTB_DELTA_PREFIX_MISMATCH, format!("candidate delta byte count {delta_byte_len} != expected {expected_delta_len}")));
        }
        let verified = audit_parsed_dag_with_authority(&dag, candidate_sealed, binding, expected_prop, pinned_base, authority, Some(&self.preverified))?;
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
        authority: OptionBStatementAuthority, now_us: &dyn Fn() -> u64,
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
        self.verify_after_prefix(candidate_sealed, file, now_us().saturating_sub(t_prefix), binding, expected_prop, pinned_base, authority, now_us)
    }

    pub fn verify_candidate_export_file_with_authority(
        &self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure, authority: OptionBStatementAuthority,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        self.verify_candidate_export_file_with_clock(candidate_sealed, binding, expected_prop, pinned_base, authority, &|| 0)
    }

    pub fn verify_candidate_export_file(
        &self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding,
        expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure,
    ) -> Result<DeltaExportAudit, ReleaseDenial> {
        self.verify_candidate_export_file_with_authority(candidate_sealed, binding, expected_prop, pinned_base, OptionBStatementAuthority::LegacyCallerSupplied)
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
        if self.entries.contains_key(&key) { self.entries.insert(key, (profile, checkpoint)); return key; }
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
        authority: OptionBStatementAuthority, now_us: &dyn Fn() -> u64,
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
        ckpt.verify_after_prefix(candidate_sealed, file, prefix_auth_us, binding, expected_prop, pinned_base, authority, now_us)
    }
    pub fn verify_candidate_export_file(&mut self, candidate_sealed: &SealedExportFile, binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure) -> Result<DeltaExportAudit, ReleaseDenial> {
        self.verify_candidate_export_file_with_clock(candidate_sealed, binding, expected_prop, pinned_base, OptionBStatementAuthority::LegacyCallerSupplied, &|| 0)
    }
    pub fn verify_candidate_export_bytes(&mut self, raw_ndjson: &[u8], binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, pinned_base: &OptionBPinnedBaseClosure) -> Result<DeltaExportAudit, ReleaseDenial> {
        let sealed = SealedExportFile::from_reader(io::Cursor::new(raw_ndjson), raw_ndjson.len().max(1))?;
        self.verify_candidate_export_file(&sealed, binding, expected_prop, pinned_base)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    use super::super::option_b_sandbox::{
        compute_pinned_base_decl_digest, verify_option_b_export_file, OptionBExpectedDef,
        OptionBExpectedDefValue, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
        OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
    };
    use std::collections::BTreeMap;

    fn synthetic_base_and_delta() -> (Vec<u8>, Vec<u8>, OptionBTargetBinding, OptionBExprAst) {
        let spec_id = *blake3::hash(b"delta-unit-spec").as_bytes();
        let contract_id = *blake3::hash(b"delta-unit-contract").as_bytes();
        let abi_id = *blake3::hash(b"delta-unit-abi").as_bytes();
        let candidate_ssa_blake3 = *blake3::hash(b"delta-unit-ssa").as_bytes();
        let artifact_bytes: [u8; 1] = [0x90];
        let artifact_blake3 = *blake3::hash(&artifact_bytes).as_bytes();

        let base = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseUnit\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"List\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"nil\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":2,\"str\":\"cons\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"UInt8\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":5,\"str\":\"ofNat\"}}\n",
            "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"String\"}}\n",
            "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
            "{\"in\":9,\"str\":{\"pre\":8,\"str\":\"intro\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":1}\n",
            "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":3,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"ie\":4,\"app\":{\"fn\":2,\"arg\":3}}\n",
            "{\"ie\":5,\"const\":{\"name\":7,\"us\":[]}}\n",
            "{\"ie\":6,\"const\":{\"name\":8,\"us\":[]}}\n",
            "{\"ie\":7,\"const\":{\"name\":9,\"us\":[]}}\n",
            "{\"ie\":8,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"ie\":9,\"app\":{\"fn\":8,\"arg\":3}}\n",
            "{\"ie\":10,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":11,\"app\":{\"fn\":10,\"arg\":3}}\n",
            "{\"ie\":12,\"const\":{\"name\":6,\"us\":[]}}\n",
            "{\"ie\":13,\"natVal\":\"144\"}\n",
            "{\"ie\":14,\"app\":{\"fn\":12,\"arg\":13}}\n",
            "{\"ie\":15,\"app\":{\"fn\":11,\"arg\":14}}\n",
            "{\"ie\":16,\"app\":{\"fn\":15,\"arg\":9}}\n",
            "{\"def\":{\"name\":1,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
            "{\"inductive\":{\"types\":[{\"name\":2,\"type\":1,\"levelParams\":[]}],\"ctors\":[{\"name\":3,\"type\":2,\"levelParams\":[]},{\"name\":4,\"type\":2,\"levelParams\":[]}],\"recs\":[]}}\n",
            "{\"inductive\":{\"types\":[{\"name\":5,\"type\":1,\"levelParams\":[]}],\"ctors\":[],\"recs\":[]}}\n",
            "{\"def\":{\"name\":6,\"type\":3,\"value\":3,\"levelParams\":[],\"safety\":\"safe\"}}\n",
            "{\"inductive\":{\"types\":[{\"name\":8,\"type\":0,\"levelParams\":[]}],\"ctors\":[{\"name\":9,\"type\":6,\"levelParams\":[]}],\"recs\":[]}}\n",
        );

        let delta = format!(
            concat!(
                "{{\"in\":20,\"str\":{{\"pre\":0,\"str\":\"{spec_def}\"}}}}\n",
                "{{\"in\":21,\"str\":{{\"pre\":0,\"str\":\"{contract_def}\"}}}}\n",
                "{{\"in\":22,\"str\":{{\"pre\":0,\"str\":\"{abi_def}\"}}}}\n",
                "{{\"in\":23,\"str\":{{\"pre\":0,\"str\":\"{ssa_def}\"}}}}\n",
                "{{\"in\":24,\"str\":{{\"pre\":0,\"str\":\"{art_def}\"}}}}\n",
                "{{\"in\":25,\"str\":{{\"pre\":0,\"str\":\"candCode\"}}}}\n",
                "{{\"in\":26,\"str\":{{\"pre\":0,\"str\":\"candThm\"}}}}\n",
                "{{\"ie\":20,\"strVal\":\"{spec_hex}\"}}\n",
                "{{\"ie\":21,\"strVal\":\"{contract_hex}\"}}\n",
                "{{\"ie\":22,\"strVal\":\"{abi_hex}\"}}\n",
                "{{\"ie\":23,\"strVal\":\"{ssa_hex}\"}}\n",
                "{{\"ie\":24,\"strVal\":\"{art_hex}\"}}\n",
                "{{\"def\":{{\"name\":20,\"type\":5,\"value\":20,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":21,\"type\":5,\"value\":21,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":22,\"type\":5,\"value\":22,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":23,\"type\":5,\"value\":23,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":24,\"type\":5,\"value\":24,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"def\":{{\"name\":25,\"type\":4,\"value\":16,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
                "{{\"thm\":{{\"name\":26,\"type\":6,\"value\":7,\"levelParams\":[]}}}}\n",
            ),
            spec_def = OPTB_BINDING_DEF_SPEC_ID,
            contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
            abi_def = OPTB_BINDING_DEF_ABI_ID,
            ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
            art_def = OPTB_BINDING_DEF_ARTIFACT,
            spec_hex = encode_hex32(&spec_id),
            contract_hex = encode_hex32(&contract_id),
            abi_hex = encode_hex32(&abi_id),
            ssa_hex = encode_hex32(&candidate_ssa_blake3),
            art_hex = encode_hex32(&artifact_blake3),
        );

        let binding = OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: "candThm".to_string(),
            expected_defs: vec![OptionBExpectedDef {
                name: "candCode".to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: artifact_blake3,
                    expected_len: artifact_bytes.len(),
                },
            }],
        };
        (base.as_bytes().to_vec(), delta.into_bytes(), binding, OptionBExprAst::Const("True".to_string()))
    }

    #[test]
    fn delta_checkpoint_parity_and_tamper_negative_controls() {
        let (base_bytes, delta_bytes, binding, expected_prop) = synthetic_base_and_delta();
        let base_sealed = SealedExportFile::from_reader(Cursor::new(&base_bytes), base_bytes.len().max(1))
            .expect("seal base export");
        let (base_dag, base_lines) = OptionBExportDag::parse_sealed_with_lines(&base_sealed).expect("parse base");
        let mut allowed = BTreeMap::new();
        for name in ["List", "UInt8", "UInt8.ofNat", "True"] {
            allowed.insert(
                name.to_string(),
                compute_pinned_base_decl_digest(&base_bytes, name).expect("base decl digest"),
            );
        }
        let pinned = OptionBPinnedBaseClosure::for_test_custom(
            BTreeMap::new(),
            allowed,
            vec!["ProtectedBase".to_string()],
        );
        let checkpoint = VerifiedBaseExportCheckpoint::seal_from_parsed(&base_sealed, base_dag, base_lines, &pinned)
            .expect("seal checkpoint");
        assert_eq!(checkpoint.base_decl_count(), 8);
        assert_eq!(checkpoint.prefix_byte_len(), base_bytes.len() as u64);

        let mut cand_bytes = base_bytes.clone();
        cand_bytes.extend_from_slice(&delta_bytes);
        let cand_sealed = SealedExportFile::from_reader(Cursor::new(&cand_bytes), cand_bytes.len().max(1))
            .expect("seal candidate");

        // 1. Exact bit-for-bit parity with full audit on valid export!
        let full = verify_option_b_export_file(&cand_sealed, &binding, &expected_prop, &pinned)
            .expect("full audit passes");
        let delta = checkpoint
            .verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &pinned)
            .expect("delta audit passes");
        assert_eq!(delta.verified(), &full);
        assert_eq!(delta.base_decl_count(), 8);
        assert_eq!(delta.delta_decl_count(), 7);
        assert_eq!(delta.prefix_blake3(), base_sealed.export_blake3());
        assert_eq!(delta.delta_blake3(), *blake3::hash(&delta_bytes).as_bytes());
        assert_eq!(delta.delta_byte_len(), delta_bytes.len() as u64);

        // 2. 1-bit flip in base prefix MUST fail closed with E_OPTB_DELTA_PREFIX_MISMATCH!
        let mut tampered_prefix = cand_bytes.clone();
        tampered_prefix[12] ^= 0x01;
        let tp_sealed = SealedExportFile::from_reader(Cursor::new(&tampered_prefix), tampered_prefix.len())
            .expect("seal tampered prefix");
        let err = checkpoint
            .verify_candidate_export_file(&tp_sealed, &binding, &expected_prop, &pinned)
            .expect_err("tampered prefix MUST fail closed");
        assert_eq!(err.code, E_OPTB_DELTA_PREFIX_MISMATCH);

        // 3. Truncated prefix MUST fail closed with E_OPTB_DELTA_PREFIX_MISMATCH!
        let trunc = &cand_bytes[..base_bytes.len() - 1];
        let trunc_sealed = SealedExportFile::from_reader(Cursor::new(trunc), trunc.len()).expect("seal trunc");
        let err = checkpoint
            .verify_candidate_export_file(&trunc_sealed, &binding, &expected_prop, &pinned)
            .expect_err("truncated prefix MUST fail closed");
        assert_eq!(err.code, E_OPTB_DELTA_PREFIX_MISMATCH);

        // 4. Forbidden axiom injected in delta slice MUST fail closed identically to full audit!
        let mut evil_delta = cand_bytes.clone();
        evil_delta.extend_from_slice(
            b"{\"in\":99,\"str\":{\"pre\":0,\"str\":\"evilAx\"}}\n{\"axiom\":{\"name\":99,\"type\":0,\"levelParams\":[]}}\n",
        );
        let evil_sealed = SealedExportFile::from_reader(Cursor::new(&evil_delta), evil_delta.len()).expect("seal evil");
        let full_err = verify_option_b_export_file(&evil_sealed, &binding, &expected_prop, &pinned)
            .expect_err("full audit rejects evil axiom");
        let delta_err = checkpoint
            .verify_candidate_export_file(&evil_sealed, &binding, &expected_prop, &pinned)
            .expect_err("delta audit rejects evil axiom");
        assert_eq!(delta_err.code, "E_OPTB_FORBIDDEN_AXIOM");
        assert_eq!(delta_err.code, full_err.code);

        // 5. Mismatched OptionBPinnedBaseClosure MUST fail closed with E_OPTB_DELTA_CLOSURE_MISMATCH!
        let other_base = OptionBPinnedBaseClosure::compiled_in_store_world();
        let err = checkpoint
            .verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &other_base)
            .expect_err("mismatched base closure MUST fail closed");
        assert_eq!(err.code, E_OPTB_DELTA_CLOSURE_MISMATCH);

        // 6. Wave 22 Red-Team P1-4: base export lacking trailing '\n' MUST fail closed at seal time!
        let mut base_no_nl = base_bytes.clone();
        assert_eq!(base_no_nl.pop(), Some(b'\n'));
        let no_nl_sealed = SealedExportFile::from_reader(Cursor::new(&base_no_nl), base_no_nl.len()).expect("seal no_nl");
        let (no_nl_dag, no_nl_lines) = OptionBExportDag::parse_sealed_with_lines(&no_nl_sealed).expect("parse no_nl");
        let no_nl_err = VerifiedBaseExportCheckpoint::seal_from_parsed(&no_nl_sealed, no_nl_dag, no_nl_lines, &pinned)
            .err()
            .expect("base without trailing newline MUST be rejected");
        assert_eq!(no_nl_err.code, E_OPTB_DELTA_PREFIX_MISMATCH);
    }

    #[test]
    fn multi_closure_checkpoint_cache_reuse_eviction_and_tamper_controls() {
        assert_eq!(BaseExportCheckpointCache::new(0).err().expect("cap=0").code, E_OPTB_DELTA_CACHE_POLICY);
        assert_eq!(BaseExportCheckpointCache::new(MAX_CHECKPOINT_ENTRIES + 1).err().expect("cap>max").code, E_OPTB_DELTA_CACHE_POLICY);
        assert_eq!(BaseClosureProfile::from_closure_id("compiled-in-noble-base-defs/v1"), BaseClosureProfile::NobleBaseDefs);
        assert_eq!(BaseClosureProfile::from_closure_id("compiled-in-store-world/v2"), BaseClosureProfile::StoreWorld);
        assert_eq!(BaseClosureProfile::from_closure_id("compiled-in-regalloc-linked/v1"), BaseClosureProfile::RegAllocLinked);

        let (base_bytes, delta_bytes, binding, expected_prop) = synthetic_base_and_delta();
        let base_sealed = SealedExportFile::from_reader(Cursor::new(&base_bytes), base_bytes.len().max(1)).expect("seal base");
        let mut allowed = BTreeMap::new();
        for name in ["List", "UInt8", "UInt8.ofNat", "True"] {
            allowed.insert(name.to_string(), compute_pinned_base_decl_digest(&base_bytes, name).expect("digest"));
        }
        let pinned_a = OptionBPinnedBaseClosure::for_test_custom(BTreeMap::new(), allowed.clone(), vec!["ProtectedBaseA".to_string()]);
        let pinned_b = OptionBPinnedBaseClosure::for_test_custom(BTreeMap::new(), allowed, vec!["ProtectedBaseB".to_string()]);

        let (dag_a, lines_a) = OptionBExportDag::parse_sealed_with_lines(&base_sealed).expect("parse a");
        let ckpt_a = VerifiedBaseExportCheckpoint::seal_from_parsed(&base_sealed, dag_a, lines_a, &pinned_a).expect("seal a");
        let (dag_b, lines_b) = OptionBExportDag::parse_sealed_with_lines(&base_sealed).expect("parse b");
        let ckpt_b = VerifiedBaseExportCheckpoint::seal_from_parsed(&base_sealed, dag_b, lines_b, &pinned_b).expect("seal b");

        let mut cache = BaseExportCheckpointCache::new(2).expect("cache cap 2");
        let key_a = cache.insert(BaseClosureProfile::NobleBaseDefs, ckpt_a);
        let key_b = cache.insert(BaseClosureProfile::RegAllocLinked, ckpt_b);
        assert_ne!(key_a, key_b);
        assert_eq!(cache.profile_of(&key_a), Some(BaseClosureProfile::NobleBaseDefs));
        assert_eq!(cache.profile_of(&key_b), Some(BaseClosureProfile::RegAllocLinked));
        assert!(cache.get(&key_a).is_some());

        let mut cand_bytes = base_bytes.clone();
        cand_bytes.extend_from_slice(&delta_bytes);
        let cand_sealed = SealedExportFile::from_reader(Cursor::new(&cand_bytes), cand_bytes.len()).expect("seal cand");
        let full_a = verify_option_b_export_file(&cand_sealed, &binding, &expected_prop, &pinned_a).expect("full a");
        let audit_a1 = cache.verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &pinned_a).expect("hit a1");
        let audit_a2 = cache.verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &pinned_a).expect("hit a2");
        let audit_b1 = cache.verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &pinned_b).expect("hit b1");
        assert_eq!(audit_a1.verified(), &full_a);
        assert_eq!(audit_a2.verified(), &full_a);
        assert_eq!(audit_b1.base_decl_count(), 8);
        assert_eq!(cache.stats().hits, 3);
        assert_eq!(cache.stats().misses, 0);

        // Fail-closed on 1-bit prefix tamper -> E_OPTB_DELTA_PREFIX_MISMATCH
        let mut bad_prefix = cand_bytes.clone();
        bad_prefix[16] ^= 0x01;
        let bad_sealed = SealedExportFile::from_reader(Cursor::new(&bad_prefix), bad_prefix.len()).expect("seal bad");
        let err = cache.verify_candidate_export_file(&bad_sealed, &binding, &expected_prop, &pinned_a).expect_err("tampered prefix");
        assert_eq!(err.code, E_OPTB_DELTA_PREFIX_MISMATCH);

        // Fail-closed on unregistered closure -> E_OPTB_DELTA_CLOSURE_MISMATCH
        let sw_base = OptionBPinnedBaseClosure::compiled_in_store_world();
        let err = cache.verify_candidate_export_file(&cand_sealed, &binding, &expected_prop, &sw_base).expect_err("unregistered closure");
        assert_eq!(err.code, E_OPTB_DELTA_CLOSURE_MISMATCH);
        assert_eq!(cache.stats().misses, 2);

        // Bounded eviction when inserting a 3rd distinct closure into capacity-2 cache
        let pinned_c = OptionBPinnedBaseClosure::for_test_custom(BTreeMap::new(), BTreeMap::new(), vec!["ProtectedBaseC".to_string()]);
        let mut allowed_c = BTreeMap::new();
        for name in ["List", "UInt8", "UInt8.ofNat", "True"] {
            allowed_c.insert(name.to_string(), compute_pinned_base_decl_digest(&base_bytes, name).expect("digest"));
        }
        let _ = pinned_c;
        let pinned_c = OptionBPinnedBaseClosure::for_test_custom(BTreeMap::new(), allowed_c, vec!["ProtectedBaseC".to_string()]);
        let (dag_c, lines_c) = OptionBExportDag::parse_sealed_with_lines(&base_sealed).expect("parse c");
        let ckpt_c = VerifiedBaseExportCheckpoint::seal_from_parsed(&base_sealed, dag_c, lines_c, &pinned_c).expect("seal c");
        let key_c = cache.insert(BaseClosureProfile::StoreWorld, ckpt_c);
        assert!(cache.get(&key_a).is_none(), "oldest key_a must be evicted");
        assert!(cache.get(&key_b).is_some());
        assert!(cache.get(&key_c).is_some());
        assert_eq!(cache.stats().entries, 2);
        assert_eq!(cache.stats().evictions, 1);
    }

    #[test]
    fn f2_2_cache_prefers_longest_matching_prefix_without_double_hash() {
        let (short_base, delta_bytes, binding, expected_prop) = synthetic_base_and_delta();
        let mut long_base = short_base.clone();
        long_base.extend_from_slice(concat!(
            "{\"in\":15,\"str\":{\"pre\":0,\"str\":\"ExtraBaseHelper\"}}\n",
            "{\"def\":{\"name\":15,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
        ).as_bytes());

        let short_sealed = SealedExportFile::from_reader(Cursor::new(&short_base), short_base.len()).expect("seal short");
        let long_sealed = SealedExportFile::from_reader(Cursor::new(&long_base), long_base.len()).expect("seal long");
        let mut allowed = BTreeMap::new();
        for name in ["List", "UInt8", "UInt8.ofNat", "True"] {
            allowed.insert(name.to_string(), compute_pinned_base_decl_digest(&short_base, name).expect("digest"));
        }
        let pinned = OptionBPinnedBaseClosure::for_test_custom(BTreeMap::new(), allowed, vec!["ProtectedBase".to_string()]);
        let (short_dag, short_lines) = OptionBExportDag::parse_sealed_with_lines(&short_sealed).expect("parse short");
        let (long_dag, long_lines) = OptionBExportDag::parse_sealed_with_lines(&long_sealed).expect("parse long");
        let short_ckpt = VerifiedBaseExportCheckpoint::seal_from_parsed(&short_sealed, short_dag, short_lines, &pinned).expect("seal short ckpt");
        let long_ckpt = VerifiedBaseExportCheckpoint::seal_from_parsed(&long_sealed, long_dag, long_lines, &pinned).expect("seal long ckpt");

        let mut cache = BaseExportCheckpointCache::new(4).expect("cache cap 4");
        cache.insert(BaseClosureProfile::NobleBaseDefs, short_ckpt);
        cache.insert(BaseClosureProfile::NobleBaseDefs, long_ckpt);

        let mut cand_long = long_base.clone();
        cand_long.extend_from_slice(&delta_bytes);
        let cand_long_sealed = SealedExportFile::from_reader(Cursor::new(&cand_long), cand_long.len()).expect("seal cand long");
        let full_long = verify_option_b_export_file(&cand_long_sealed, &binding, &expected_prop, &pinned).expect("full long");
        let audit_long = cache.verify_candidate_export_file(&cand_long_sealed, &binding, &expected_prop, &pinned).expect("cache hit long");
        assert_eq!(audit_long.verified(), &full_long);
        assert_eq!(audit_long.prefix_byte_len(), long_base.len() as u64, "cache MUST prefer longest matching prefix");
        assert_eq!(audit_long.base_decl_count(), 9);
        assert_eq!(audit_long.delta_decl_count(), 7);

        let mut cand_short = short_base.clone();
        cand_short.extend_from_slice(&delta_bytes);
        let cand_short_sealed = SealedExportFile::from_reader(Cursor::new(&cand_short), cand_short.len()).expect("seal cand short");
        let full_short = verify_option_b_export_file(&cand_short_sealed, &binding, &expected_prop, &pinned).expect("full short");
        let audit_short = cache.verify_candidate_export_file(&cand_short_sealed, &binding, &expected_prop, &pinned).expect("cache hit short");
        assert_eq!(audit_short.verified(), &full_short);
        assert_eq!(audit_short.prefix_byte_len(), short_base.len() as u64);
        assert_eq!(audit_short.base_decl_count(), 8);
    }
}
