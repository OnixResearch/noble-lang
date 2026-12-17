#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Fail-Closed Proof-Carrying Commit Store,
//! Newline-Aligned `leanexport` Dedup Provenance Index, and Floating `.npkg` Tip
//! (`noble-store-core::proof_commit_store`).
//!
//! Structural Guarantees:
//! - **Unrepresentable broken commits**: [`ProofCommitStore::publish_commit`] runs
//!   [`noble_verify_core::proof_commit::verify_proof_commit_derivation_pinned`] (backed by
//!   Verus-verified `noble_pcc_elf_core::admission_core::validate_proof_commit_offline_gate`)
//!   against explicit non-zero [`PinnedKernelBinaries`] BEFORE any `tree_id`, `drv_id`, or
//!   `leanexport` chunk enters store state. Any broken / `sorry` / failing-kernel /
//!   2-of-3-kernel / unpinned-kernel / non-offline / TCB-tainted / tampered commit is
//!   rejected fail-closed with [`ProofCommitStoreError::UnrepresentableBrokenCommit`].
//! - **Exact `drv_id`-linked `leanexport` chunk deduplication**:
//!   [`split_newline_aligned_leanexport_chunks`] splits `leanexport` NDJSON blobs on
//!   newline boundaries using `mantle_compat::split_into_castore_chunks`, linking every
//!   content-addressed chunk to its `mantle/castore/<64-hex>` root and every referencing
//!   `mantle-vcs` `drv_id` while preserving exact byte-for-byte reconstruction.
//! - **Floating `.npkg` `.text` + `noble-pinned-spec-manifest/v2` early cutoff**:
//!   Proof-only refactors hit [`FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff`] and
//!   reuse the prior LMS/HSS-signed `.npkg` without a signing ceremony; any `.text` or
//!   `manifest_spec` mutation forces [`FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony`].

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use noble_verify_core::{
    evaluate_floating_npkg_cutoff, verify_proof_commit_derivation_pinned, CutoffChangeReason,
    FloatingNpkgEarlyCutoff, PinnedKernelBinaries, ProofCommitDerivationV1, ProofCommitVerdict,
    TextEarlyCutoffError, TextManifestDigestV1,
};
use serde::{Deserialize, Serialize};

use crate::core::Blake3Hex32;
use crate::mantle_compat::{
    split_into_castore_chunks, MantleCastoreNode, MantlePayloadKind, DEFAULT_CASTORE_CHUNK_BYTES,
    MAX_CASTORE_CHUNKS,
};

/// Canonical schema tag for `drv_id`-linked newline-aligned `leanexport` chunk manifests.
pub const LEANEXPORT_CHUNK_MANIFEST_SCHEMA_V1: &str = "noble-leanexport-chunk-manifest/v1";

/// Default target chunk size (64 KiB) for newline-aligned `leanexport` deduplication.
pub const DEFAULT_LEANEXPORT_CHUNK_TARGET_BYTES: usize = DEFAULT_CASTORE_CHUNK_BYTES;

/// Strict upper bound (128 MiB) on total reassembled `leanexport` byte size (anti-OOM DoS).
pub const MAX_LEANEXPORT_TOTAL_BYTES: u64 = 128 * 1024 * 1024;

/// Strict upper bound on chunks per `leanexport` manifest (`<= MAX_CASTORE_CHUNKS`).
pub const MAX_LEANEXPORT_CHUNKS: usize = 4_096;

/// Bounded capacity on total published commits tracked by [`ProofCommitStore`].
pub const MAX_PUBLISHED_PROOF_COMMITS: usize = 4_096;

/// Bounded capacity on total unique deduplicated chunks tracked by [`ProofCommitStore`].
pub const MAX_STORED_LEANEXPORT_CHUNKS: usize = 65_536;

/// Fail-closed error returned by [`ProofCommitStore`] and `leanexport` chunk operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofCommitStoreError {
    /// Fail-closed gate: broken / `sorry` / failing-kernel / 2-of-3 / non-offline / tampered
    /// commit was rejected BEFORE `tree_id` publication (zero store state mutated).
    UnrepresentableBrokenCommit { code: &'static str, detail: String },
    /// Supplied `leanexport` payload digest disagrees with the verified derivation's `leanexport_blake3`.
    LeanExportDigestMismatch { expected: String, actual: String },
    /// Supplied `candidate_text_manifest` combined cutoff digest disagrees with the verified
    /// derivation's `candidate_tree_blake3`.
    TextManifestDerivationMismatch { expected: String, actual: String },
    /// Store reached its bounded commit or chunk capacity ceiling.
    StoreCapacityExceeded { resource: &'static str, max: usize },
    /// Invalid `drv_id`, chunk target size, chunk count, or chunk integrity mismatch.
    ChunkingInvalid(String),
    /// A chunk referenced by a manifest is missing from the content-addressed chunk store.
    MissingChunk { chunk_digest: String },
    /// Attempted to publish a different commit under an already-published `tree_id` or `drv_id`.
    ConflictingPublication { key: String },
    /// Floating `.npkg` early-cutoff evaluation failed closed.
    EarlyCutoffInvalid(TextEarlyCutoffError),
    /// Floating `.npkg` tip requires a new LMS/HSS signing ceremony (`.text` or manifest changed),
    /// but no freshly signed `.npkg` digest was supplied.
    LmsCeremonyRequired {
        change_reason: CutoffChangeReason,
        candidate_cutoff_digest: [u8; 32],
    },
    /// Initial floating `.npkg` tip requires an explicit signed `.npkg` digest.
    InitialSignedNpkgRequired,
    /// Requested `tree_id` or `drv_id` does not exist in the store.
    CommitNotFound { key: String },
}

impl fmt::Display for ProofCommitStoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnrepresentableBrokenCommit { code, detail } => {
                write!(f, "unrepresentable broken commit ({code}): {detail}")
            }
            Self::LeanExportDigestMismatch { expected, actual } => write!(
                f,
                "leanexport digest mismatch: derivation declared `{expected}`, payload hashed to `{actual}`"
            ),
            Self::TextManifestDerivationMismatch { expected, actual } => write!(
                f,
                "candidate_text_manifest combined_cutoff_blake3 `{actual}` disagrees with verified derivation candidate_tree_blake3 `{expected}`"
            ),
            Self::StoreCapacityExceeded { resource, max } => write!(
                f,
                "proof commit store capacity exceeded for `{resource}` (max {max})"
            ),
            Self::ChunkingInvalid(msg) => write!(f, "leanexport chunking invalid: {msg}"),
            Self::MissingChunk { chunk_digest } => {
                write!(f, "missing content-addressed leanexport chunk `{chunk_digest}`")
            }
            Self::ConflictingPublication { key } => {
                write!(f, "conflicting proof-commit publication for `{key}`")
            }
            Self::EarlyCutoffInvalid(err) => {
                write!(f, "floating .npkg early-cutoff error: {err:?}")
            }
            Self::LmsCeremonyRequired {
                change_reason,
                candidate_cutoff_digest: _,
            } => write!(
                f,
                "floating .npkg early-cutoff missed ({change_reason:?}): explicit LMS/HSS ceremony and new signed .npkg digest required"
            ),
            Self::InitialSignedNpkgRequired => {
                write!(f, "initial floating .npkg tip requires an explicit LMS/HSS-signed .npkg digest")
            }
            Self::CommitNotFound { key } => write!(f, "proof commit `{key}` not found"),
        }
    }
}

impl core::error::Error for ProofCommitStoreError {}

/// Single content-addressed newline-aligned `leanexport` chunk entry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanExportChunkRef {
    pub chunk_index: u32,
    pub chunk_digest_hex: String,
    pub castore_root: String,
    pub byte_offset: u64,
    pub byte_len: u64,
}

/// Content-addressed newline-aligned `leanexport` chunk manifest explicitly linked to a
/// `mantle-vcs` `drv_id` (`derivation_id`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanExportChunkManifest {
    pub schema: String,
    /// `mantle-vcs` derivation ID (`drv_id`, lowercase 64-hex BLAKE3).
    pub drv_id: String,
    /// Exact lowercase 64-hex BLAKE3 digest of the full reassembled `leanexport` bytes.
    pub full_export_blake3: String,
    /// Exact total byte length of the full reassembled `leanexport`.
    pub total_bytes: u64,
    /// Target chunk size used for deterministic newline-aligned splitting.
    pub chunk_target_bytes: u64,
    /// Ordered sequence of content-addressed chunk entries.
    pub chunks: Vec<LeanExportChunkRef>,
}

impl LeanExportChunkManifest {
    /// Validate all structural invariants of this `leanexport` chunk manifest fail-closed.
    pub fn validate(&self) -> Result<(), ProofCommitStoreError> {
        let Self {
            schema,
            drv_id,
            full_export_blake3,
            total_bytes,
            chunk_target_bytes,
            chunks,
        } = self;

        if schema != LEANEXPORT_CHUNK_MANIFEST_SCHEMA_V1 {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "unsupported schema `{schema}`, expected `{LEANEXPORT_CHUNK_MANIFEST_SCHEMA_V1}`"
            )));
        }
        Blake3Hex32::parse_hex(drv_id)
            .map_err(|err| ProofCommitStoreError::ChunkingInvalid(format!("invalid drv_id: {err}")))?;
        Blake3Hex32::parse_hex(full_export_blake3).map_err(|err| {
            ProofCommitStoreError::ChunkingInvalid(format!("invalid full_export_blake3: {err}"))
        })?;
        if *chunk_target_bytes == 0 {
            return Err(ProofCommitStoreError::ChunkingInvalid(
                "chunk_target_bytes must be > 0".to_string(),
            ));
        }
        if *total_bytes > MAX_LEANEXPORT_TOTAL_BYTES {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "total_bytes {total_bytes} exceeds MAX_LEANEXPORT_TOTAL_BYTES ({MAX_LEANEXPORT_TOTAL_BYTES})"
            )));
        }
        let max_chunks = MAX_LEANEXPORT_CHUNKS.min(MAX_CASTORE_CHUNKS);
        if chunks.len() > max_chunks {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "chunk count {} exceeds MAX_LEANEXPORT_CHUNKS ({max_chunks})",
                chunks.len()
            )));
        }
        if *total_bytes == 0 && !chunks.is_empty() {
            return Err(ProofCommitStoreError::ChunkingInvalid(
                "empty export must have zero chunks".to_string(),
            ));
        }

        let mut running_offset = 0u64;
        for (expected_idx, entry) in chunks.iter().enumerate() {
            let LeanExportChunkRef {
                chunk_index,
                chunk_digest_hex,
                castore_root,
                byte_offset,
                byte_len,
            } = entry;

            let expected_u32 = u32::try_from(expected_idx).map_err(|_| {
                ProofCommitStoreError::ChunkingInvalid("chunk index exceeds u32".to_string())
            })?;
            if *chunk_index != expected_u32 {
                return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                    "chunk_index mismatch at position {expected_idx}: got {chunk_index}"
                )));
            }
            if *byte_len == 0 {
                return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                    "chunk {expected_idx} has zero byte_len"
                )));
            }
            if *byte_offset != running_offset {
                return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                    "chunk {expected_idx} byte_offset {byte_offset} != expected {running_offset}"
                )));
            }
            let digest = Blake3Hex32::parse_hex(chunk_digest_hex).map_err(|err| {
                ProofCommitStoreError::ChunkingInvalid(format!(
                    "chunk {expected_idx} digest invalid: {err}"
                ))
            })?;
            let expected_node = MantleCastoreNode {
                payload_blake3: digest,
                size: *byte_len,
                executable: false,
                kind: MantlePayloadKind::ProofBaseChunk,
            };
            let (expected_root, _) = expected_node.castore_root_name();
            if castore_root != &expected_root {
                return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                    "chunk {expected_idx} castore_root `{castore_root}` != expected `{expected_root}`"
                )));
            }
            running_offset = running_offset.checked_add(*byte_len).ok_or_else(|| {
                ProofCommitStoreError::ChunkingInvalid("chunk byte_len sum overflow".to_string())
            })?;
        }

        if running_offset != *total_bytes {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "sum of chunk byte_lens {running_offset} != total_bytes {total_bytes}"
            )));
        }

        Ok(())
    }
}

/// Pair of a content-addressed chunk digest and its exact byte slice.
pub type LeanExportChunkPayload = (Blake3Hex32, Vec<u8>);

/// Return pair from [`split_newline_aligned_leanexport_chunks`].
pub type SplitLeanExportResult = (LeanExportChunkManifest, Vec<LeanExportChunkPayload>);

/// Deterministically split `leanexport_bytes` into newline-aligned content-addressed chunks
/// linked directly to `mantle-vcs` `drv_id`.
///
/// Reuses [`crate::mantle_compat::split_into_castore_chunks`] so identical newline-delimited
/// prefix chunks hash to the exact same `mantle/castore/<64-hex>` root across commits.
pub fn split_newline_aligned_leanexport_chunks(
    drv_id: &str,
    leanexport_bytes: &[u8],
    chunk_target_bytes: usize,
) -> Result<SplitLeanExportResult, ProofCommitStoreError> {
    Blake3Hex32::parse_hex(drv_id)
        .map_err(|err| ProofCommitStoreError::ChunkingInvalid(format!("invalid drv_id: {err}")))?;

    let (castore_manifest, chunks_out) =
        split_into_castore_chunks(leanexport_bytes, chunk_target_bytes)
            .map_err(|err| ProofCommitStoreError::ChunkingInvalid(err.to_string()))?;

    let mut chunk_refs = Vec::with_capacity(castore_manifest.chunks.len());
    let mut offset = 0u64;
    for (idx, entry) in castore_manifest.chunks.into_iter().enumerate() {
        let chunk_index = u32::try_from(idx).map_err(|_| {
            ProofCommitStoreError::ChunkingInvalid("chunk index exceeds u32".to_string())
        })?;
        let byte_len = entry.byte_len;
        chunk_refs.push(LeanExportChunkRef {
            chunk_index,
            chunk_digest_hex: entry.chunk_digest_hex,
            castore_root: entry.castore_root,
            byte_offset: offset,
            byte_len,
        });
        offset = offset.checked_add(byte_len).ok_or_else(|| {
            ProofCommitStoreError::ChunkingInvalid("chunk byte offset overflow".to_string())
        })?;
    }

    let manifest = LeanExportChunkManifest {
        schema: LEANEXPORT_CHUNK_MANIFEST_SCHEMA_V1.to_string(),
        drv_id: drv_id.to_string(),
        full_export_blake3: castore_manifest.full_blob_blake3,
        total_bytes: castore_manifest.total_bytes,
        chunk_target_bytes: castore_manifest.chunk_target_bytes,
        chunks: chunk_refs,
    };
    manifest.validate()?;
    Ok((manifest, chunks_out))
}

/// Reassemble a `leanexport` blob from ordered chunks after verifying EVERY chunk's byte length,
/// BLAKE3 digest, `mantle/castore/<64-hex>` root, and the full reassembled BLAKE3 digest.
pub fn reassemble_leanexport_chunks(
    manifest: &LeanExportChunkManifest,
    chunks: &[Vec<u8>],
) -> Result<Vec<u8>, ProofCommitStoreError> {
    manifest.validate()?;
    if chunks.len() != manifest.chunks.len() {
        return Err(ProofCommitStoreError::ChunkingInvalid(format!(
            "chunk count mismatch: manifest declares {}, supplied {}",
            manifest.chunks.len(),
            chunks.len()
        )));
    }
    // Pre-verify every chunk's actual byte length and exact total sum BEFORE allocating `out`.
    let mut actual_total_u64 = 0u64;
    for (idx, (entry, bytes)) in manifest.chunks.iter().zip(chunks.iter()).enumerate() {
        let actual_len = u64::try_from(bytes.len()).map_err(|_| {
            ProofCommitStoreError::ChunkingInvalid("chunk length exceeds u64".to_string())
        })?;
        if actual_len != entry.byte_len {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "chunk {idx} length mismatch: expected {}, actual {actual_len}",
                entry.byte_len
            )));
        }
        actual_total_u64 = actual_total_u64.checked_add(actual_len).ok_or_else(|| {
            ProofCommitStoreError::ChunkingInvalid("actual chunk byte sum overflow".to_string())
        })?;
        if actual_total_u64 > MAX_LEANEXPORT_TOTAL_BYTES {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "actual reassembled bytes {actual_total_u64} exceeds MAX_LEANEXPORT_TOTAL_BYTES ({MAX_LEANEXPORT_TOTAL_BYTES})"
            )));
        }
    }
    if actual_total_u64 != manifest.total_bytes {
        return Err(ProofCommitStoreError::ChunkingInvalid(format!(
            "actual chunk byte sum {actual_total_u64} != manifest.total_bytes {}",
            manifest.total_bytes
        )));
    }
    let expected_total = usize::try_from(actual_total_u64).map_err(|_| {
        ProofCommitStoreError::ChunkingInvalid("total_bytes exceeds usize".to_string())
    })?;
    let mut out = Vec::new();
    out.try_reserve_exact(expected_total).map_err(|_| {
        ProofCommitStoreError::ChunkingInvalid(format!(
            "failed to reserve {expected_total} bytes for leanexport reassembly"
        ))
    })?;
    for (idx, (entry, bytes)) in manifest.chunks.iter().zip(chunks.iter()).enumerate() {
        let actual_len = u64::try_from(bytes.len()).map_err(|_| {
            ProofCommitStoreError::ChunkingInvalid("chunk length exceeds u64".to_string())
        })?;
        let actual_digest = Blake3Hex32::of_bytes(bytes);
        if actual_digest.to_hex() != entry.chunk_digest_hex {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "chunk {idx} digest mismatch: expected {}, actual {}",
                entry.chunk_digest_hex,
                actual_digest.to_hex()
            )));
        }
        let node = MantleCastoreNode {
            payload_blake3: actual_digest,
            size: actual_len,
            executable: false,
            kind: MantlePayloadKind::ProofBaseChunk,
        };
        let (actual_root, _) = node.castore_root_name();
        if actual_root != entry.castore_root {
            return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                "chunk {idx} castore root mismatch: expected {}, actual {actual_root}",
                entry.castore_root
            )));
        }
        out.extend_from_slice(bytes);
    }

    let full_digest = Blake3Hex32::of_bytes(&out).to_hex();
    if full_digest != manifest.full_export_blake3 {
        return Err(ProofCommitStoreError::ChunkingInvalid(format!(
            "reassembled export digest mismatch: expected {}, actual {full_digest}",
            manifest.full_export_blake3
        )));
    }
    Ok(out)
}

/// Content-addressed chunk entry storing exact chunk bytes plus full `drv_id` provenance.
#[derive(Clone, Debug, PartialEq, Eq)]
struct DedupChunkEntry {
    bytes: Vec<u8>,
    castore_root: String,
    referencing_drv_ids: BTreeSet<String>,
}

struct PreparedProofCommit {
    verdict: ProofCommitVerdict,
    manifest: LeanExportChunkManifest,
    chunks_out: Vec<LeanExportChunkPayload>,
}

/// State of the floating `.npkg` tip tracked by [`ProofCommitStore`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloatingNpkgTipState {
    pub tree_id: String,
    pub drv_id: String,
    pub text_manifest_digest: TextManifestDigestV1,
    pub signed_npkg_digest: [u8; 32],
    pub proof_attestation_digest: [u8; 32],
}

/// Immutable record of a verified proof-carrying commit published into [`ProofCommitStore`].
///
/// Holds a sealed [`ProofCommitVerdict`], making unverified or broken commits unrepresentable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublishedProofCommit {
    verdict: ProofCommitVerdict,
    leanexport_manifest: LeanExportChunkManifest,
    new_unique_chunks_stored: usize,
    dedup_reused_chunks: usize,
    floating_npkg_decision: Option<FloatingNpkgEarlyCutoff>,
}

impl PublishedProofCommit {
    #[must_use]
    pub fn verdict(&self) -> &ProofCommitVerdict {
        &self.verdict
    }

    #[must_use]
    pub fn tree_id(&self) -> &str {
        self.verdict.verified_tree_id()
    }

    #[must_use]
    pub fn drv_id(&self) -> &str {
        self.verdict.derivation_id()
    }

    #[must_use]
    pub fn leanexport_manifest(&self) -> &LeanExportChunkManifest {
        &self.leanexport_manifest
    }

    #[must_use]
    pub const fn new_unique_chunks_stored(&self) -> usize {
        self.new_unique_chunks_stored
    }

    #[must_use]
    pub const fn dedup_reused_chunks(&self) -> usize {
        self.dedup_reused_chunks
    }

    #[must_use]
    pub const fn floating_npkg_decision(&self) -> Option<FloatingNpkgEarlyCutoff> {
        self.floating_npkg_decision
    }
}

/// Fail-closed `#![no_std]` + `alloc` proof-carrying commit store (`noble-store-core`).
///
/// Enforces:
/// 1. Triple-kernel offline Lean 4.35 verification BEFORE any `tree_id` publication.
/// 2. Content-addressed newline-aligned `leanexport` chunk deduplication with full `drv_id`
///    provenance tracking and verified byte reconstruction.
/// 3. Floating `.npkg` `.text` + `noble-pinned-spec-manifest/v2` early-cutoff tracking.
#[derive(Clone, Debug)]
pub struct ProofCommitStore {
    pinned_kernels: PinnedKernelBinaries,
    published_by_tree_id: BTreeMap<String, PublishedProofCommit>,
    tree_id_by_drv_id: BTreeMap<String, String>,
    chunks_by_digest: BTreeMap<String, DedupChunkEntry>,
    floating_tip: Option<FloatingNpkgTipState>,
}

impl ProofCommitStore {
    /// Construct an empty fail-closed [`ProofCommitStore`] bound to explicit non-zero
    /// kernel binary pins (`PinnedKernelBinaries`) verified through the Verus-verified
    /// `noble_pcc_elf_core::admission_core::validate_proof_commit_offline_gate`.
    #[must_use]
    pub fn new(pinned_kernels: PinnedKernelBinaries) -> Self {
        Self {
            pinned_kernels,
            published_by_tree_id: BTreeMap::new(),
            tree_id_by_drv_id: BTreeMap::new(),
            chunks_by_digest: BTreeMap::new(),
            floating_tip: None,
        }
    }

    /// Return the pinned Lean 4.35 independent kernel binary digests enforced by this store.
    #[must_use]
    pub fn pinned_kernels(&self) -> &PinnedKernelBinaries {
        &self.pinned_kernels
    }

    /// Publish a verified `mantle.vcs.proof-commit.v1` derivation and its `leanexport` bytes
    /// into the store.
    ///
    /// Fails closed with [`ProofCommitStoreError::UnrepresentableBrokenCommit`] BEFORE any
    /// `tree_id`, `drv_id`, or chunk is written if the triple-kernel gate or any TCB check fails.
    pub fn publish_commit(
        &mut self,
        derivation: &ProofCommitDerivationV1,
        leanexport_bytes: &[u8],
        chunk_target_bytes: usize,
    ) -> Result<&PublishedProofCommit, ProofCommitStoreError> {
        let prepared =
            self.prepare_verified_commit(derivation, leanexport_bytes, chunk_target_bytes)?;
        let tree_id = prepared.verdict.verified_tree_id().to_string();
        self.commit_prepared(prepared, None)?;
        self.published_by_tree_id
            .get(&tree_id)
            .ok_or(ProofCommitStoreError::CommitNotFound { key: tree_id })
    }

    /// Publish a verified proof commit AND evaluate/advance the floating `.npkg` tip using
    /// `.text` + `noble-pinned-spec-manifest/v2` BLAKE3 early cutoff.
    ///
    /// - On initial tip: requires `signed_npkg_digest_if_ceremony = Some(initial_signed_npkg)`
    ///   and records the initial floating tip.
    /// - On proof-only refactor (identical `.text` + `manifest_spec`): hits
    ///   [`FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff`] and reuses the prior
    ///   LMS/HSS-signed `.npkg` WITHOUT requiring `signed_npkg_digest_if_ceremony`.
    /// - On any 1-byte `.text` or `manifest_spec` mutation: hits
    ///   [`FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony`]; fails closed with
    ///   [`ProofCommitStoreError::LmsCeremonyRequired`] unless the caller provides an explicit
    ///   newly signed `.npkg` digest from an LMS/HSS ceremony.
    pub fn publish_commit_with_floating_npkg(
        &mut self,
        derivation: &ProofCommitDerivationV1,
        leanexport_bytes: &[u8],
        chunk_target_bytes: usize,
        candidate_text_manifest: TextManifestDigestV1,
        signed_npkg_digest_if_ceremony: Option<[u8; 32]>,
    ) -> Result<(&PublishedProofCommit, Option<FloatingNpkgEarlyCutoff>), ProofCommitStoreError> {
        candidate_text_manifest
            .verify_integrity()
            .map_err(ProofCommitStoreError::EarlyCutoffInvalid)?;

        // Gate 1: Verify triple-kernel derivation & leanexport BEFORE any state mutation.
        let prepared =
            self.prepare_verified_commit(derivation, leanexport_bytes, chunk_target_bytes)?;

        // Gate 1b: Bind candidate_text_manifest strictly to the verified derivation's
        // `candidate_tree_blake3` so an attacker cannot swap in a stale manifest to bypass LMS!
        let actual_manifest_cutoff_hex =
            Blake3Hex32::from_bytes(candidate_text_manifest.combined_cutoff_blake3).to_hex();
        if actual_manifest_cutoff_hex != prepared.verdict.candidate_tree_blake3() {
            return Err(ProofCommitStoreError::TextManifestDerivationMismatch {
                expected: prepared.verdict.candidate_tree_blake3().to_string(),
                actual: actual_manifest_cutoff_hex,
            });
        }

        let candidate_proof_bytes = *Blake3Hex32::parse_hex(
            prepared.verdict.proof_attestation_digest().as_str(),
        )
        .map_err(|err| ProofCommitStoreError::ChunkingInvalid(err.to_string()))?
        .as_bytes();

        // Gate 2: Evaluate floating .npkg early cutoff BEFORE mutating store state.
        let (cutoff_decision, next_signed_npkg_digest) = match &self.floating_tip {
            None => {
                let initial_npkg = signed_npkg_digest_if_ceremony
                    .ok_or(ProofCommitStoreError::InitialSignedNpkgRequired)?;
                if initial_npkg.iter().all(|&b| b == 0) {
                    return Err(ProofCommitStoreError::EarlyCutoffInvalid(
                        TextEarlyCutoffError::ZeroSignedNpkgDigest,
                    ));
                }
                (None, initial_npkg)
            }
            Some(prior_tip) => {
                let decision = evaluate_floating_npkg_cutoff(
                    &prior_tip.text_manifest_digest,
                    prior_tip.signed_npkg_digest,
                    prior_tip.proof_attestation_digest,
                    &candidate_text_manifest,
                    candidate_proof_bytes,
                )
                .map_err(ProofCommitStoreError::EarlyCutoffInvalid)?;

                match decision {
                    FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
                        reused_npkg_digest,
                        cutoff_digest: _,
                        proof_only_refactor: _,
                    } => (Some(decision), reused_npkg_digest),
                    FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                        prior_cutoff_digest: _,
                        candidate_cutoff_digest,
                        change_reason,
                    } => {
                        let new_npkg = signed_npkg_digest_if_ceremony.ok_or(
                            ProofCommitStoreError::LmsCeremonyRequired {
                                change_reason,
                                candidate_cutoff_digest,
                            },
                        )?;
                        if new_npkg.iter().all(|&b| b == 0) {
                            return Err(ProofCommitStoreError::EarlyCutoffInvalid(
                                TextEarlyCutoffError::ZeroSignedNpkgDigest,
                            ));
                        }
                        (Some(decision), new_npkg)
                    }
                }
            }
        };

        // Gate 3: All checks passed — atomically commit verified tree_id, dedup chunks, and tip.
        let tree_id = prepared.verdict.verified_tree_id().to_string();
        let drv_id = prepared.verdict.derivation_id().to_string();
        self.commit_prepared(prepared, cutoff_decision)?;
        self.floating_tip = Some(FloatingNpkgTipState {
            tree_id: tree_id.clone(),
            drv_id,
            text_manifest_digest: candidate_text_manifest,
            signed_npkg_digest: next_signed_npkg_digest,
            proof_attestation_digest: candidate_proof_bytes,
        });

        let published = self
            .published_by_tree_id
            .get(&tree_id)
            .ok_or(ProofCommitStoreError::CommitNotFound { key: tree_id })?;
        Ok((published, cutoff_decision))
    }

    fn prepare_verified_commit(
        &self,
        derivation: &ProofCommitDerivationV1,
        leanexport_bytes: &[u8],
        chunk_target_bytes: usize,
    ) -> Result<PreparedProofCommit, ProofCommitStoreError> {
        let verdict = verify_proof_commit_derivation_pinned(derivation, &self.pinned_kernels)
            .map_err(|err| ProofCommitStoreError::UnrepresentableBrokenCommit {
                code: err.code,
                detail: err.message,
            })?;

        let actual_export_hex = Blake3Hex32::of_bytes(leanexport_bytes).to_hex();
        if actual_export_hex != verdict.leanexport_blake3() {
            return Err(ProofCommitStoreError::LeanExportDigestMismatch {
                expected: verdict.leanexport_blake3().to_string(),
                actual: actual_export_hex,
            });
        }

        if let Some(existing) = self.published_by_tree_id.get(verdict.verified_tree_id()) {
            if existing.drv_id() != verdict.derivation_id() {
                return Err(ProofCommitStoreError::ConflictingPublication {
                    key: verdict.verified_tree_id().to_string(),
                });
            }
        }
        if let Some(existing_tree) = self.tree_id_by_drv_id.get(verdict.derivation_id()) {
            if existing_tree != verdict.verified_tree_id() {
                return Err(ProofCommitStoreError::ConflictingPublication {
                    key: verdict.derivation_id().to_string(),
                });
            }
        }

        let (manifest, chunks_out) = split_newline_aligned_leanexport_chunks(
            verdict.derivation_id(),
            leanexport_bytes,
            chunk_target_bytes,
        )?;

        Ok(PreparedProofCommit {
            verdict,
            manifest,
            chunks_out,
        })
    }

    fn commit_prepared(
        &mut self,
        prepared: PreparedProofCommit,
        floating_npkg_decision: Option<FloatingNpkgEarlyCutoff>,
    ) -> Result<(), ProofCommitStoreError> {
        let PreparedProofCommit {
            verdict,
            manifest,
            chunks_out,
        } = prepared;
        let tree_id = verdict.verified_tree_id().to_string();
        let drv_id = verdict.derivation_id().to_string();

        // Enforce bounded store capacities BEFORE mutating any map (fail-closed).
        let is_new_commit = !self.published_by_tree_id.contains_key(&tree_id);
        if is_new_commit && self.published_by_tree_id.len() >= MAX_PUBLISHED_PROOF_COMMITS {
            return Err(ProofCommitStoreError::StoreCapacityExceeded {
                resource: "published_by_tree_id",
                max: MAX_PUBLISHED_PROOF_COMMITS,
            });
        }
        let mut prospective_new_chunks = BTreeSet::new();
        for entry_ref in &manifest.chunks {
            if !self.chunks_by_digest.contains_key(&entry_ref.chunk_digest_hex) {
                prospective_new_chunks.insert(entry_ref.chunk_digest_hex.as_str());
            }
        }
        if self
            .chunks_by_digest
            .len()
            .saturating_add(prospective_new_chunks.len())
            > MAX_STORED_LEANEXPORT_CHUNKS
        {
            return Err(ProofCommitStoreError::StoreCapacityExceeded {
                resource: "chunks_by_digest",
                max: MAX_STORED_LEANEXPORT_CHUNKS,
            });
        }

        // Preserve any already-recorded `floating_npkg_decision` on idempotent re-publish.
        let preserved_decision = match (
            floating_npkg_decision,
            self.published_by_tree_id
                .get(&tree_id)
                .and_then(|existing| existing.floating_npkg_decision),
        ) {
            (Some(new_dec), _) => Some(new_dec),
            (None, Some(old_dec)) => Some(old_dec),
            (None, None) => None,
        };

        let mut new_unique_chunks_stored = 0usize;
        let mut dedup_reused_chunks = 0usize;

        for (entry_ref, (_digest, bytes)) in manifest.chunks.iter().zip(chunks_out) {
            if let Some(existing) = self.chunks_by_digest.get_mut(&entry_ref.chunk_digest_hex) {
                dedup_reused_chunks = dedup_reused_chunks.saturating_add(1);
                existing.referencing_drv_ids.insert(drv_id.clone());
            } else {
                new_unique_chunks_stored = new_unique_chunks_stored.saturating_add(1);
                let mut refs = BTreeSet::new();
                refs.insert(drv_id.clone());
                self.chunks_by_digest.insert(
                    entry_ref.chunk_digest_hex.clone(),
                    DedupChunkEntry {
                        bytes,
                        castore_root: entry_ref.castore_root.clone(),
                        referencing_drv_ids: refs,
                    },
                );
            }
        }

        let record = PublishedProofCommit {
            verdict,
            leanexport_manifest: manifest,
            new_unique_chunks_stored,
            dedup_reused_chunks,
            floating_npkg_decision: preserved_decision,
        };
        self.tree_id_by_drv_id
            .insert(drv_id, tree_id.clone());
        self.published_by_tree_id.insert(tree_id, record);
        Ok(())
    }

    /// Reconstruct and cryptographically verify the full `leanexport` bytes for a published `drv_id`.
    pub fn reconstruct_leanexport_by_drv_id(
        &self,
        drv_id: &str,
    ) -> Result<Vec<u8>, ProofCommitStoreError> {
        let tree_id = self
            .tree_id_by_drv_id
            .get(drv_id)
            .ok_or_else(|| ProofCommitStoreError::CommitNotFound {
                key: drv_id.to_string(),
            })?;
        self.reconstruct_leanexport_by_tree_id(tree_id)
    }

    /// Reconstruct and cryptographically verify the full `leanexport` bytes for a published `tree_id`.
    pub fn reconstruct_leanexport_by_tree_id(
        &self,
        tree_id: &str,
    ) -> Result<Vec<u8>, ProofCommitStoreError> {
        let commit = self
            .published_by_tree_id
            .get(tree_id)
            .ok_or_else(|| ProofCommitStoreError::CommitNotFound {
                key: tree_id.to_string(),
            })?;
        let mut chunks = Vec::with_capacity(commit.leanexport_manifest.chunks.len());
        for chunk_ref in &commit.leanexport_manifest.chunks {
            let stored = self
                .chunks_by_digest
                .get(&chunk_ref.chunk_digest_hex)
                .ok_or_else(|| ProofCommitStoreError::MissingChunk {
                    chunk_digest: chunk_ref.chunk_digest_hex.clone(),
                })?;
            if stored.castore_root != chunk_ref.castore_root {
                return Err(ProofCommitStoreError::ChunkingInvalid(format!(
                    "stored castore_root `{}` != manifest `{}`",
                    stored.castore_root, chunk_ref.castore_root
                )));
            }
            chunks.push(stored.bytes.clone());
        }
        reassemble_leanexport_chunks(&commit.leanexport_manifest, &chunks)
    }

    #[must_use]
    pub fn get_by_tree_id(&self, tree_id: &str) -> Option<&PublishedProofCommit> {
        self.published_by_tree_id.get(tree_id)
    }

    #[must_use]
    pub fn get_by_drv_id(&self, drv_id: &str) -> Option<&PublishedProofCommit> {
        let tree_id = self.tree_id_by_drv_id.get(drv_id)?;
        self.published_by_tree_id.get(tree_id)
    }

    #[must_use]
    pub fn contains_tree_id(&self, tree_id: &str) -> bool {
        self.published_by_tree_id.contains_key(tree_id)
    }

    /// Return the set of `mantle-vcs` `drv_id`s referencing a content-addressed chunk digest.
    #[must_use]
    pub fn chunk_provenance(&self, chunk_digest_hex: &str) -> Option<&BTreeSet<String>> {
        self.chunks_by_digest
            .get(chunk_digest_hex)
            .map(|entry| &entry.referencing_drv_ids)
    }

    #[must_use]
    pub fn unique_chunk_count(&self) -> usize {
        self.chunks_by_digest.len()
    }

    #[must_use]
    pub fn published_commit_count(&self) -> usize {
        self.published_by_tree_id.len()
    }

    #[must_use]
    pub fn floating_tip(&self) -> Option<&FloatingNpkgTipState> {
        self.floating_tip.as_ref()
    }
}

#[cfg(test)]
mod tests {
    use alloc::{
        format,
        string::{String, ToString},
        vec,
        vec::Vec,
    };

    use noble_verify_core::{
        CutoffChangeReason, FloatingNpkgEarlyCutoff, KernelReplayReceipt, KernelReplayStatus,
        OfflineKernelName, PackageLmsAuthDigest, PinnedKernelBinaries, ProofCommitBuildInputs,
        ProofCommitDerivationV1, TextManifestDigestV1, TripleKernelBundle,
        UntrustedAutomationKind, UntrustedAutomationProvenance, E_PROOF_COMMIT_KERNEL_FAILED,
        E_PROOF_COMMIT_KERNEL_PIN_MISMATCH, E_PROOF_COMMIT_MISSING_KERNEL,
        E_PROOF_COMMIT_NON_OFFLINE_SANDBOX, E_PROOF_COMMIT_SORRY_FORBIDDEN,
    };

    use crate::core::Blake3Hex32;

    use super::{
        reassemble_leanexport_chunks, split_newline_aligned_leanexport_chunks, ProofCommitStore,
        ProofCommitStoreError,
    };

    fn hex64(byte: u8) -> String {
        let mut s = String::with_capacity(64);
        for _ in 0..32 {
            s.push_str(&format!("{byte:02x}"));
        }
        s
    }

    fn test_pinned_kernels() -> PinnedKernelBinaries {
        PinnedKernelBinaries {
            nanoda_bin_blake3: hex64(0x61),
            con_ron_blake3: hex64(0x62),
            leanchecker_paranoid_blake3: hex64(0x63),
        }
    }

    fn build_clean_commit_with_tree(
        parent_tree: String,
        code_tag: u8,
        tactic_tag: u8,
        pkg_tag: u8,
        candidate_tree_blake3: String,
        leanexport_bytes: &[u8],
    ) -> ProofCommitDerivationV1 {
        let export_hex = Blake3Hex32::of_bytes(leanexport_bytes).to_hex();
        let bundle = TripleKernelBundle::new(
            KernelReplayReceipt::verified_offline(
                OfflineKernelName::NanodaBin,
                export_hex.clone(),
                hex64(0x61),
                256,
            ),
            KernelReplayReceipt::verified_offline(
                OfflineKernelName::ConRon,
                export_hex.clone(),
                hex64(0x62),
                256,
            ),
            KernelReplayReceipt::verified_offline(
                OfflineKernelName::LeancheckerParanoid,
                export_hex.clone(),
                hex64(0x63),
                256,
            ),
        );
        ProofCommitDerivationV1::build(ProofCommitBuildInputs {
            parent_verified_tree_id: parent_tree,
            code_recipe_blake3: hex64(code_tag),
            vermilion_tactic_recipe_blake3: hex64(tactic_tag),
            candidate_tree_blake3,
            leanexport_blake3: export_hex,
            verus_verified: true,
            verus_receipt_blake3: hex64(0x88),
            untrusted_automation: vec![UntrustedAutomationProvenance::non_tcb(
                UntrustedAutomationKind::BvDecide,
                hex64(0x71),
            )
            .expect("non_tcb")],
            triple_kernel_bundle: bundle,
            package_lms_auth_digest: PackageLmsAuthDigest::new(hex64(pkg_tag)).expect("pkg"),
        })
        .expect("valid proof commit")
    }

    fn build_clean_commit(
        parent_tree: String,
        code_tag: u8,
        tactic_tag: u8,
        pkg_tag: u8,
        leanexport_bytes: &[u8],
    ) -> ProofCommitDerivationV1 {
        build_clean_commit_with_tree(
            parent_tree,
            code_tag,
            tactic_tag,
            pkg_tag,
            hex64(code_tag.wrapping_add(0x10)),
            leanexport_bytes,
        )
    }

    #[test]
    fn clean_triple_kernel_publication_succeeds() {
        let export = b"{\"decl\":\"Nat.add_comm\"}\n{\"decl\":\"Noble.refine_ok\"}\n";
        let drv = build_clean_commit(hex64(0x01), 0x11, 0x21, 0x91, export);

        let mut store = ProofCommitStore::new(test_pinned_kernels());
        let published = store
            .publish_commit(&drv, export, 64)
            .expect("clean triple-kernel publication");
        assert!(published.verdict().kernel_binaries_pinned());
        assert_eq!(published.tree_id(), drv.verified_tree_id);
        assert_eq!(published.drv_id(), drv.derivation_id);
        assert_eq!(published.verdict().verified_kernels(), OfflineKernelName::ALL);
        assert_ne!(
            published.verdict().proof_attestation_digest().as_str(),
            published.verdict().package_lms_auth_digest().as_str()
        );
        assert!(store.contains_tree_id(&drv.verified_tree_id));
        assert_eq!(store.published_commit_count(), 1);
        assert_eq!(
            store
                .reconstruct_leanexport_by_drv_id(&drv.derivation_id)
                .expect("reconstruct by drv_id"),
            export
        );
    }

    #[test]
    fn fail_closed_rejects_broken_sorry_and_two_of_three_before_tree_id_publication() {
        let export = b"{\"decl\":\"Noble.broken\"}\n";
        let valid = build_clean_commit(hex64(0x01), 0x12, 0x22, 0x92, export);
        let mut store = ProofCommitStore::new(test_pinned_kernels());

        // 1. sorry_count > 0 rejected BEFORE tree_id publication
        let mut sorry_drv = valid.clone();
        sorry_drv.triple_kernel_bundle.receipts[0].sorry_count = 1;
        let err = store
            .publish_commit(&sorry_drv, export, 64)
            .expect_err("sorry must be rejected");
        assert!(matches!(
            err,
            ProofCommitStoreError::UnrepresentableBrokenCommit {
                code: E_PROOF_COMMIT_SORRY_FORBIDDEN,
                ..
            }
        ));
        assert!(!store.contains_tree_id(&sorry_drv.verified_tree_id));
        assert_eq!(store.published_commit_count(), 0);
        assert_eq!(store.unique_chunk_count(), 0);

        // 2. 2-of-3 missing kernel rejected BEFORE tree_id publication
        let mut two_of_three = valid.clone();
        two_of_three.triple_kernel_bundle.receipts.pop();
        let err = store
            .publish_commit(&two_of_three, export, 64)
            .expect_err("2-of-3 kernels must be rejected");
        assert!(matches!(
            err,
            ProofCommitStoreError::UnrepresentableBrokenCommit {
                code: E_PROOF_COMMIT_MISSING_KERNEL,
                ..
            }
        ));
        assert_eq!(store.published_commit_count(), 0);
        assert_eq!(store.unique_chunk_count(), 0);

        // 3. Failing kernel rejected BEFORE tree_id publication
        let mut failed_kernel = valid.clone();
        failed_kernel.triple_kernel_bundle.receipts[2].status = KernelReplayStatus::Rejected;
        let err = store
            .publish_commit(&failed_kernel, export, 64)
            .expect_err("failing kernel must be rejected");
        assert!(matches!(
            err,
            ProofCommitStoreError::UnrepresentableBrokenCommit {
                code: E_PROOF_COMMIT_KERNEL_FAILED,
                ..
            }
        ));
        assert_eq!(store.published_commit_count(), 0);

        // 4. Non-offline run rejected BEFORE tree_id publication
        let mut non_offline = valid.clone();
        non_offline.triple_kernel_bundle.receipts[1].offline_sandbox = false;
        let err = store
            .publish_commit(&non_offline, export, 64)
            .expect_err("non-offline run must be rejected");
        assert!(matches!(
            err,
            ProofCommitStoreError::UnrepresentableBrokenCommit {
                code: E_PROOF_COMMIT_NON_OFFLINE_SANDBOX,
                ..
            }
        ));
        assert_eq!(store.published_commit_count(), 0);
        assert_eq!(store.unique_chunk_count(), 0);

        // 5. Unpinned / mismatched kernel binary digest rejected fail-closed via Verus gate
        let mut wrong_pin_store = ProofCommitStore::new(PinnedKernelBinaries {
            nanoda_bin_blake3: hex64(0xfe),
            con_ron_blake3: hex64(0x62),
            leanchecker_paranoid_blake3: hex64(0x63),
        });
        let err = wrong_pin_store
            .publish_commit(&valid, export, 64)
            .expect_err("mismatched kernel binary pin must fail closed");
        assert!(matches!(
            err,
            ProofCommitStoreError::UnrepresentableBrokenCommit {
                code: E_PROOF_COMMIT_KERNEL_PIN_MISMATCH,
                ..
            }
        ));
        assert_eq!(wrong_pin_store.published_commit_count(), 0);
        assert_eq!(wrong_pin_store.unique_chunk_count(), 0);
    }

    #[test]
    fn newline_aligned_leanexport_chunks_deduplicate_across_commits_with_drv_id_provenance() {
        // Shared newline-delimited Lean stdlib/base prefix (~600 bytes)
        let mut shared_prefix = Vec::new();
        for i in 0..16usize {
            let line = format!("{{\"decl\":\"Std.Base.lemma_{i:02}\",\"kind\":\"thm\"}}\n");
            shared_prefix.extend_from_slice(line.as_bytes());
        }
        let mut export_commit_a = shared_prefix.clone();
        export_commit_a.extend_from_slice(b"{\"decl\":\"Noble.CommitA.thm\",\"v\":1}\n");

        let mut export_commit_b = shared_prefix;
        export_commit_b.extend_from_slice(b"{\"decl\":\"Noble.CommitB.thm\",\"v\":2}\n");

        let drv_a = build_clean_commit(hex64(0x01), 0x10, 0x20, 0x90, &export_commit_a);
        let drv_b = build_clean_commit(
            drv_a.verified_tree_id.clone(),
            0x11,
            0x21,
            0x91,
            &export_commit_b,
        );

        let chunk_target = 160usize;
        let mut store = ProofCommitStore::new(test_pinned_kernels());

        let (a_chunks_total, first_chunk_digest, a_last_chunk_digest) = {
            let pub_a = store
                .publish_commit(&drv_a, &export_commit_a, chunk_target)
                .expect("publish commit A");
            assert_eq!(pub_a.dedup_reused_chunks(), 0);
            assert!(pub_a.new_unique_chunks_stored() >= 3);
            assert_eq!(pub_a.leanexport_manifest().drv_id, drv_a.derivation_id);
            (
                pub_a.leanexport_manifest().chunks.len(),
                pub_a.leanexport_manifest().chunks[0]
                    .chunk_digest_hex
                    .clone(),
                pub_a
                    .leanexport_manifest()
                    .chunks
                    .last()
                    .expect("last chunk")
                    .chunk_digest_hex
                    .clone(),
            )
        };

        let (b_chunks_total, b_reused, b_new, b_last_chunk_digest) = {
            let pub_b = store
                .publish_commit(&drv_b, &export_commit_b, chunk_target)
                .expect("publish commit B");
            assert_eq!(pub_b.leanexport_manifest().drv_id, drv_b.derivation_id);
            (
                pub_b.leanexport_manifest().chunks.len(),
                pub_b.dedup_reused_chunks(),
                pub_b.new_unique_chunks_stored(),
                pub_b
                    .leanexport_manifest()
                    .chunks
                    .last()
                    .expect("last chunk")
                    .chunk_digest_hex
                    .clone(),
            )
        };

        // Shared prefix chunks deduplicated across commit A and commit B!
        assert!(b_reused >= 2, "expected >= 2 shared prefix chunks reused, got {b_reused}");
        assert_eq!(b_new, 1, "only the trailing commit-B chunk should be newly stored");
        assert_eq!(
            store.unique_chunk_count(),
            a_chunks_total + b_chunks_total - b_reused
        );

        // Shared chunk provenance lists BOTH drv_a and drv_b.
        let shared_prov = store
            .chunk_provenance(&first_chunk_digest)
            .expect("shared chunk provenance");
        assert!(shared_prov.contains(&drv_a.derivation_id));
        assert!(shared_prov.contains(&drv_b.derivation_id));
        assert_eq!(shared_prov.len(), 2);

        // Tail chunks each point strictly to their owning drv_id.
        let a_tail_prov = store
            .chunk_provenance(&a_last_chunk_digest)
            .expect("A tail provenance");
        assert_eq!(a_tail_prov.len(), 1);
        assert!(a_tail_prov.contains(&drv_a.derivation_id));

        let b_tail_prov = store
            .chunk_provenance(&b_last_chunk_digest)
            .expect("B tail provenance");
        assert_eq!(b_tail_prov.len(), 1);
        assert!(b_tail_prov.contains(&drv_b.derivation_id));

        // Exact byte-for-byte reconstruction verified for both commits!
        assert_eq!(
            store
                .reconstruct_leanexport_by_drv_id(&drv_a.derivation_id)
                .expect("reconstruct A"),
            export_commit_a
        );
        assert_eq!(
            store
                .reconstruct_leanexport_by_drv_id(&drv_b.derivation_id)
                .expect("reconstruct B"),
            export_commit_b
        );

        // Tampered chunk fails closed during standalone reassembly.
        let (manifest, mut raw_chunks) =
            split_newline_aligned_leanexport_chunks(&drv_a.derivation_id, &export_commit_a, 160)
                .expect("split");
        let mut chunk_vecs: Vec<Vec<u8>> = raw_chunks.drain(..).map(|(_, b)| b).collect();
        chunk_vecs[0][0] ^= 0xff;
        assert!(matches!(
            reassemble_leanexport_chunks(&manifest, &chunk_vecs),
            Err(ProofCommitStoreError::ChunkingInvalid(_))
        ));
    }

    #[test]
    fn floating_npkg_early_cutoff_reuses_signed_npkg_on_proof_only_refactor_and_gates_text_changes()
    {
        let text_v1 = b"\x55\x48\x89\xe5\x48\x89\xf8\x5d\xc3";
        let manifest_v1 =
            br#"{"schema":"noble-pinned-spec-manifest/v2","spec_id":"11","entries":[]}"#;
        let digest_v1 = TextManifestDigestV1::compute(text_v1, manifest_v1).expect("v1 digest");
        let digest_v1_hex = Blake3Hex32::from_bytes(digest_v1.combined_cutoff_blake3).to_hex();
        let initial_signed_npkg = [0xaa; 32];

        let export_v1 = b"{\"decl\":\"Noble.ProofV1\"}\n";
        let drv_v1 = build_clean_commit_with_tree(
            hex64(0x01),
            0x10,
            0x20,
            0x90,
            digest_v1_hex.clone(),
            export_v1,
        );

        let mut store = ProofCommitStore::new(test_pinned_kernels());
        let (_, init_cutoff) = store
            .publish_commit_with_floating_npkg(
                &drv_v1,
                export_v1,
                64,
                digest_v1,
                Some(initial_signed_npkg),
            )
            .expect("initial floating tip");
        assert_eq!(init_cutoff, None);
        assert_eq!(
            store.floating_tip().expect("tip").signed_npkg_digest,
            initial_signed_npkg
        );

        // Commit 2: proof-only refactor (different tactic recipe & leanexport, SAME .text & manifest).
        let export_v2_refactor = b"{\"decl\":\"Noble.ProofV2RefactoredTactic\"}\n";
        let drv_v2 = build_clean_commit_with_tree(
            drv_v1.verified_tree_id.clone(),
            0x10,
            0x29,
            0x90,
            digest_v1_hex,
            export_v2_refactor,
        );
        let (_, cutoff_v2) = store
            .publish_commit_with_floating_npkg(
                &drv_v2,
                export_v2_refactor,
                64,
                digest_v1,
                None, // NO LMS/HSS signing ceremony needed!
            )
            .expect("proof-only refactor should hit early cutoff");
        assert_eq!(
            cutoff_v2,
            Some(FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff {
                reused_npkg_digest: initial_signed_npkg,
                cutoff_digest: digest_v1.combined_cutoff_blake3,
                proof_only_refactor: true,
            })
        );
        // Idempotent re-publish via plain `publish_commit` MUST preserve recorded `floating_npkg_decision`!
        let republished = store
            .publish_commit(&drv_v2, export_v2_refactor, 64)
            .expect("idempotent re-publish");
        assert_eq!(republished.floating_npkg_decision(), cutoff_v2);
        assert_eq!(
            store.floating_tip().expect("tip after refactor").signed_npkg_digest,
            initial_signed_npkg
        );

        // Commit 3: 1-byte .text mutation MUST require an explicit LMS/HSS ceremony.
        let mut text_v3 = *text_v1;
        text_v3[2] ^= 0x01;
        let digest_v3 = TextManifestDigestV1::compute(&text_v3, manifest_v1).expect("v3 digest");
        let digest_v3_hex = Blake3Hex32::from_bytes(digest_v3.combined_cutoff_blake3).to_hex();
        let export_v3 = b"{\"decl\":\"Noble.ProofV3NewText\"}\n";
        let drv_v3 = build_clean_commit_with_tree(
            drv_v2.verified_tree_id.clone(),
            0x13,
            0x2a,
            0x93,
            digest_v3_hex,
            export_v3,
        );

        // Unbound manifest swap attack: passing stale `digest_v1` alongside `drv_v3` MUST fail closed!
        let err_swap = store
            .publish_commit_with_floating_npkg(&drv_v3, export_v3, 64, digest_v1, None)
            .expect_err("swapping stale candidate_text_manifest against drv_v3 must fail closed");
        assert!(matches!(
            err_swap,
            ProofCommitStoreError::TextManifestDerivationMismatch {
                expected: _,
                actual: _,
            }
        ));
        assert!(!store.contains_tree_id(&drv_v3.verified_tree_id));

        // Omitting the newly signed .npkg digest fails closed BEFORE publishing drv_v3.
        let err = store
            .publish_commit_with_floating_npkg(&drv_v3, export_v3, 64, digest_v3, None)
            .expect_err("1-byte .text change without LMS ceremony must fail closed");
        assert!(matches!(
            err,
            ProofCommitStoreError::LmsCeremonyRequired {
                change_reason: CutoffChangeReason::TextBytesChanged,
                ..
            }
        ));
        assert!(!store.contains_tree_id(&drv_v3.verified_tree_id));

        // Providing the newly LMS/HSS-signed .npkg digest succeeds and advances the floating tip.
        let new_signed_npkg = [0xbb; 32];
        let (_, cutoff_v3) = store
            .publish_commit_with_floating_npkg(
                &drv_v3,
                export_v3,
                64,
                digest_v3,
                Some(new_signed_npkg),
            )
            .expect("explicit LMS ceremony advances floating tip");
        assert_eq!(
            cutoff_v3,
            Some(FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                prior_cutoff_digest: digest_v1.combined_cutoff_blake3,
                candidate_cutoff_digest: digest_v3.combined_cutoff_blake3,
                change_reason: CutoffChangeReason::TextBytesChanged,
            })
        );
        assert_eq!(
            store.floating_tip().expect("tip after ceremony").signed_npkg_digest,
            new_signed_npkg
        );
        assert!(store.contains_tree_id(&drv_v3.verified_tree_id));
    }

    #[test]
    fn p1_wip_1_rejects_100gb_fake_manifest_oom_dos_before_allocation() {
        let fake_size: u64 = 100_000_000_000; // 100 GB fake total_bytes
        let fake_digest = Blake3Hex32::of_bytes(b"tiny");
        let (fake_root, _) = crate::mantle_compat::MantleCastoreNode {
            payload_blake3: fake_digest.clone(),
            size: fake_size,
            executable: false,
            kind: crate::mantle_compat::MantlePayloadKind::ProofBaseChunk,
        }
        .castore_root_name();
        let fake_manifest = super::LeanExportChunkManifest {
            schema: super::LEANEXPORT_CHUNK_MANIFEST_SCHEMA_V1.to_string(),
            drv_id: hex64(0x11),
            full_export_blake3: fake_digest.to_hex(),
            total_bytes: fake_size,
            chunk_target_bytes: 64 * 1024,
            chunks: vec![super::LeanExportChunkRef {
                chunk_index: 0,
                chunk_digest_hex: fake_digest.to_hex(),
                castore_root: fake_root,
                byte_offset: 0,
                byte_len: fake_size,
            }],
        };
        assert!(matches!(
            fake_manifest.validate(),
            Err(ProofCommitStoreError::ChunkingInvalid(_))
        ));
        assert!(matches!(
            reassemble_leanexport_chunks(&fake_manifest, &[b"tiny".to_vec()]),
            Err(ProofCommitStoreError::ChunkingInvalid(_))
        ));
    }
}
