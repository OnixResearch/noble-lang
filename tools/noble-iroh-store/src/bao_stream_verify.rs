#![forbid(unsafe_code)]
//! O(log N) 4 KiB Chunk-Group BLAKE3 Merkle Streaming (`bao-tree`) Encoder,
//! Fail-Closed Incremental Verifier, and Sparse Byte-Range Proof Verifier.
//!
//! Security Guarantees:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Left-balanced 4 KiB chunk-group binary Merkle tree with strict domain separation
//!   (`noble-bao-4k-leaf/v1`, `noble-bao-4k-parent/v1`, `noble-bao-4k-root/v1`), binding
//!   `chunk_index`, `chunk_len`, and `total_len` into the cryptographic root.
//! - Fail-closed incremental verification: any 1-bit tamper in chunk #0 (or any chunk `k`)
//!   is rejected IMMEDIATELY on packet #1 with `E_BAO_ROOT_MISMATCH` BEFORE buffering the
//!   remaining stream, and permanently aborts the verifier (`E_BAO_STREAM_ABORTED`).
//! - O(K + log N) sparse byte-range slice proofs (`extract_slice_proof` / `verify_slice_proof`)
//!   authenticate arbitrary byte ranges without transferring or buffering untouched chunks.

use std::collections::BTreeMap;
use std::fmt;

use noble_verify_core::pqc_lms::ct_root_eq;
use serde::{Deserialize, Serialize};

/// 4 KiB chunk-group granularity matching page-aligned Bao streaming.
pub const BAO_CHUNK_GROUP_BYTES: usize = 4096;

/// Domain separator for leaf chunk-group chaining values.
pub const BAO_LEAF_DOMAIN: &[u8] = b"noble-bao-4k-leaf/v1\0";

/// Domain separator for internal binary Merkle parent nodes.
pub const BAO_PARENT_DOMAIN: &[u8] = b"noble-bao-4k-parent/v1\0";

/// Domain separator for the final root hash binding `total_len` and top tree CV.
pub const BAO_ROOT_DOMAIN: &[u8] = b"noble-bao-4k-root/v1\0";

/// Hard upper bound on a single Bao-streamed artifact (256 MiB, zero unbounded growth).
pub const MAX_BAO_STREAM_BYTES: u64 = 256 * 1024 * 1024;

/// Hard upper bound on chunk count (`256 MiB / 4 KiB = 65,536` chunks).
pub const MAX_BAO_CHUNKS: usize = (MAX_BAO_STREAM_BYTES as usize) / BAO_CHUNK_GROUP_BYTES;

/// Hard upper bound on Merkle path depth.
pub const MAX_BAO_TREE_DEPTH: usize = 32;

/// Fail-closed Bao error codes.
pub const E_BAO_ROOT_MISMATCH: &str = "E_BAO_ROOT_MISMATCH";
pub const E_BAO_CHUNK_OOB: &str = "E_BAO_CHUNK_OOB";
pub const E_BAO_PROOF_TRUNCATED: &str = "E_BAO_PROOF_TRUNCATED";
pub const E_BAO_LENGTH_MISMATCH: &str = "E_BAO_LENGTH_MISMATCH";
pub const E_BAO_STREAM_ABORTED: &str = "E_BAO_STREAM_ABORTED";
pub const E_BAO_DUPLICATE_CHUNK: &str = "E_BAO_DUPLICATE_CHUNK";
pub const E_BAO_INVALID_RANGE: &str = "E_BAO_INVALID_RANGE";
pub const E_BAO_CAPACITY_EXCEEDED: &str = "E_BAO_CAPACITY_EXCEEDED";

/// Closed error classification for 4 KiB Bao streaming and slice verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BaoStreamErrorKind {
    RootMismatch,
    ChunkOob,
    ProofTruncated,
    LengthMismatch,
    StreamAborted,
    DuplicateChunk,
    InvalidRange,
    CapacityExceeded,
}

impl BaoStreamErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::RootMismatch => E_BAO_ROOT_MISMATCH,
            Self::ChunkOob => E_BAO_CHUNK_OOB,
            Self::ProofTruncated => E_BAO_PROOF_TRUNCATED,
            Self::LengthMismatch => E_BAO_LENGTH_MISMATCH,
            Self::StreamAborted => E_BAO_STREAM_ABORTED,
            Self::DuplicateChunk => E_BAO_DUPLICATE_CHUNK,
            Self::InvalidRange => E_BAO_INVALID_RANGE,
            Self::CapacityExceeded => E_BAO_CAPACITY_EXCEEDED,
        }
    }
}

/// Fail-closed structured error returned by Bao stream encoding and verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaoStreamError {
    pub kind: BaoStreamErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl BaoStreamError {
    pub fn new(kind: BaoStreamErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for BaoStreamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for BaoStreamError {}

/// Single 4 KiB verified stream packet carrying its chunk payload and O(log N) sibling path.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaoChunkPacket {
    pub chunk_index: u64,
    pub data: Vec<u8>,
    pub auth_path: Vec<[u8; 32]>,
}

/// Complete 4 KiB Bao-encoded stream ready for incremental chunk-by-chunk transport.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaoEncodedStream {
    pub root_hash: [u8; 32],
    pub total_len: u64,
    pub chunk_count: u64,
    pub packets: Vec<BaoChunkPacket>,
}

/// Minimal O(K + log N) sparse byte-range proof covering `[byte_offset, byte_offset + byte_len)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaoSliceProof {
    pub total_len: u64,
    pub byte_offset: u64,
    pub byte_len: u64,
    pub start_chunk: u64,
    pub end_chunk_inclusive: u64,
    pub chunks: Vec<Vec<u8>>,
    pub frontier_cvs: Vec<[u8; 32]>,
}

/// Returns the largest power of two strictly less than `n` (requires `n >= 2`).
#[inline]
const fn largest_power_of_two_less_than(n: u64) -> u64 {
    let shift = 63u32.saturating_sub((n - 1).leading_zeros());
    1u64 << shift
}

/// Number of 4 KiB chunk groups for a payload of `total_len` bytes (empty blob has 1 empty chunk).
#[inline]
pub const fn chunk_count_for_len(total_len: u64) -> u64 {
    if total_len == 0 {
        1
    } else {
        ((total_len - 1) / (BAO_CHUNK_GROUP_BYTES as u64)) + 1
    }
}

/// Exact expected byte length of `chunk_index` in a stream of `total_len` bytes.
pub fn expected_chunk_len(total_len: u64, chunk_index: u64) -> Result<usize, BaoStreamError> {
    let total_chunks = chunk_count_for_len(total_len);
    if chunk_index >= total_chunks {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::ChunkOob,
            format!("chunk index {chunk_index} out of bounds for total_chunks={total_chunks}"),
        ));
    }
    if total_len == 0 {
        return Ok(0);
    }
    if chunk_index + 1 < total_chunks {
        Ok(BAO_CHUNK_GROUP_BYTES)
    } else {
        let start = chunk_index
            .checked_mul(BAO_CHUNK_GROUP_BYTES as u64)
            .ok_or_else(|| {
                BaoStreamError::new(BaoStreamErrorKind::ChunkOob, "chunk offset overflow")
            })?;
        let rem = total_len.checked_sub(start).ok_or_else(|| {
            BaoStreamError::new(
                BaoStreamErrorKind::LengthMismatch,
                "final chunk byte length underflow",
            )
        })?;
        usize::try_from(rem).map_err(|_| {
            BaoStreamError::new(
                BaoStreamErrorKind::LengthMismatch,
                format!("final chunk byte length {rem} exceeds usize::MAX"),
            )
        })
    }
}

/// Validate that a leaf chunk byte length fits losslessly in a 32-bit unsigned integer (`<= u32::MAX`).
pub fn validate_bao_leaf_len(len: u64) -> Result<u32, BaoStreamError> {
    u32::try_from(len).map_err(|_| {
        BaoStreamError::new(
            BaoStreamErrorKind::LengthMismatch,
            format!(
                "Bao leaf chunk length {len} exceeds u32::MAX ({})",
                u32::MAX
            ),
        )
    })
}

/// Compute domain-separated BLAKE3 leaf chaining value for chunk `(chunk_index, data)`.
///
/// Fails closed if `data.len() > u32::MAX as usize` (zero silent `as u32` narrowing).
pub fn bao_leaf_cv(chunk_index: u64, data: &[u8]) -> Result<[u8; 32], BaoStreamError> {
    let data_len_u64 = u64::try_from(data.len()).map_err(|_| {
        BaoStreamError::new(
            BaoStreamErrorKind::LengthMismatch,
            "Bao leaf chunk length exceeds u64::MAX",
        )
    })?;
    let len_u32 = validate_bao_leaf_len(data_len_u64)?;
    let mut h = blake3::Hasher::new();
    h.update(BAO_LEAF_DOMAIN);
    h.update(&chunk_index.to_le_bytes());
    h.update(&len_u32.to_le_bytes());
    h.update(data);
    Ok(*h.finalize().as_bytes())
}

/// Compute domain-separated BLAKE3 internal parent chaining value.
pub fn bao_parent_cv(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(BAO_PARENT_DOMAIN);
    h.update(left);
    h.update(right);
    *h.finalize().as_bytes()
}

/// Finalize the top Merkle tree CV with `total_len` into the stream root hash.
pub fn bao_finalize_root(total_len: u64, top_cv: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(BAO_ROOT_DOMAIN);
    h.update(&total_len.to_le_bytes());
    h.update(top_cv);
    *h.finalize().as_bytes()
}

/// Deterministically computes bottom-up left/right turns for `chunk_index` in a left-balanced
/// binary tree of `total_chunks` leaves (`true` => node is the right child of its parent).
fn expected_path_turns(chunk_index: u64, total_chunks: u64) -> Result<Vec<bool>, BaoStreamError> {
    if chunk_index >= total_chunks {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::ChunkOob,
            format!("chunk index {chunk_index} >= total_chunks {total_chunks}"),
        ));
    }
    let mut turns_top_down = Vec::with_capacity(MAX_BAO_TREE_DEPTH);
    let mut lo = 0u64;
    let mut count = total_chunks;
    while count > 1 {
        let left = largest_power_of_two_less_than(count);
        if chunk_index < lo + left {
            turns_top_down.push(false);
            count = left;
        } else {
            turns_top_down.push(true);
            lo += left;
            count -= left;
        }
    }
    turns_top_down.reverse();
    Ok(turns_top_down)
}

/// Internal recursive tree node storing precomputed subtree CVs for O(N) encoding.
enum BaoTreeNode {
    Leaf {
        cv: [u8; 32],
    },
    Parent {
        cv: [u8; 32],
        left_chunks: u64,
        left: Box<BaoTreeNode>,
        right: Box<BaoTreeNode>,
    },
}

impl BaoTreeNode {
    const fn cv(&self) -> &[u8; 32] {
        match self {
            Self::Leaf { cv } => cv,
            Self::Parent {
                cv,
                left_chunks: _,
                left: _,
                right: _,
            } => cv,
        }
    }

    fn build(leaf_cvs: &[[u8; 32]], lo: u64, count: u64) -> Self {
        if count == 1 {
            return Self::Leaf {
                cv: leaf_cvs[lo as usize],
            };
        }
        let left_chunks = largest_power_of_two_less_than(count);
        let right_chunks = count - left_chunks;
        let left = Self::build(leaf_cvs, lo, left_chunks);
        let right = Self::build(leaf_cvs, lo + left_chunks, right_chunks);
        let cv = bao_parent_cv(left.cv(), right.cv());
        Self::Parent {
            cv,
            left_chunks,
            left: Box::new(left),
            right: Box::new(right),
        }
    }

    /// Collect bottom-up sibling authentication path for `chunk_index` in O(log N).
    fn auth_path_for_chunk(&self, chunk_index: u64, lo: u64) -> Vec<[u8; 32]> {
        let mut path_top_down = Vec::with_capacity(MAX_BAO_TREE_DEPTH);
        let mut cur = self;
        let mut cur_lo = lo;
        while let Self::Parent {
            cv: _,
            left_chunks,
            left,
            right,
        } = cur
        {
            if chunk_index < cur_lo + *left_chunks {
                path_top_down.push(*right.cv());
                cur = left;
            } else {
                path_top_down.push(*left.cv());
                cur_lo += *left_chunks;
                cur = right;
            }
        }
        path_top_down.reverse();
        path_top_down
    }

    /// Collect minimal frontier CVs outside `[start_chunk..=end_chunk]` in exact preorder.
    fn collect_slice_frontier(
        &self,
        lo: u64,
        count: u64,
        start_chunk: u64,
        end_chunk_inclusive: u64,
        frontier_out: &mut Vec<[u8; 32]>,
    ) {
        let hi_inclusive = lo + count - 1;
        if hi_inclusive < start_chunk || lo > end_chunk_inclusive {
            frontier_out.push(*self.cv());
            return;
        }
        match self {
            Self::Leaf { cv: _ } => {}
            Self::Parent {
                cv: _,
                left_chunks,
                left,
                right,
            } => {
                left.collect_slice_frontier(
                    lo,
                    *left_chunks,
                    start_chunk,
                    end_chunk_inclusive,
                    frontier_out,
                );
                right.collect_slice_frontier(
                    lo + *left_chunks,
                    count - *left_chunks,
                    start_chunk,
                    end_chunk_inclusive,
                    frontier_out,
                );
            }
        }
    }
}

fn validate_stream_len(total_len: u64) -> Result<u64, BaoStreamError> {
    if total_len > MAX_BAO_STREAM_BYTES {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::CapacityExceeded,
            format!(
                "stream length {total_len} exceeds MAX_BAO_STREAM_BYTES ({MAX_BAO_STREAM_BYTES})"
            ),
        ));
    }
    let chunks = chunk_count_for_len(total_len);
    if (chunks as usize) > MAX_BAO_CHUNKS {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::CapacityExceeded,
            format!("chunk count {chunks} exceeds MAX_BAO_CHUNKS ({MAX_BAO_CHUNKS})"),
        ));
    }
    Ok(chunks)
}

fn compute_leaf_cvs(data: &[u8]) -> Result<(u64, Vec<[u8; 32]>), BaoStreamError> {
    let total_len = data.len() as u64;
    let total_chunks = validate_stream_len(total_len)?;
    let total_chunks_usize = usize::try_from(total_chunks).map_err(|_| {
        BaoStreamError::new(
            BaoStreamErrorKind::CapacityExceeded,
            "chunk count exceeds usize::MAX",
        )
    })?;
    let mut leaf_cvs = Vec::with_capacity(total_chunks_usize);
    if data.is_empty() {
        leaf_cvs.push(bao_leaf_cv(0, &[])?);
    } else {
        for (idx, chunk) in data.chunks(BAO_CHUNK_GROUP_BYTES).enumerate() {
            leaf_cvs.push(bao_leaf_cv(idx as u64, chunk)?);
        }
    }
    Ok((total_chunks, leaf_cvs))
}

/// Compute the 4 KiB Bao root hash of `data` without materializing chunk packets.
pub fn compute_bao_root(data: &[u8]) -> Result<[u8; 32], BaoStreamError> {
    let (total_chunks, leaf_cvs) = compute_leaf_cvs(data)?;
    let tree = BaoTreeNode::build(&leaf_cvs, 0, total_chunks);
    Ok(bao_finalize_root(data.len() as u64, tree.cv()))
}

/// Encode `data` into a 4 KiB chunk-group BLAKE3 Merkle stream with O(log N) per-chunk proofs.
pub fn encode_bao_stream(data: &[u8]) -> Result<BaoEncodedStream, BaoStreamError> {
    let total_len = data.len() as u64;
    let (total_chunks, leaf_cvs) = compute_leaf_cvs(data)?;
    let tree = BaoTreeNode::build(&leaf_cvs, 0, total_chunks);
    let root_hash = bao_finalize_root(total_len, tree.cv());

    let mut packets = Vec::with_capacity(total_chunks as usize);
    if data.is_empty() {
        packets.push(BaoChunkPacket {
            chunk_index: 0,
            data: Vec::new(),
            auth_path: tree.auth_path_for_chunk(0, 0),
        });
    } else {
        for (idx, chunk) in data.chunks(BAO_CHUNK_GROUP_BYTES).enumerate() {
            let chunk_index = idx as u64;
            packets.push(BaoChunkPacket {
                chunk_index,
                data: chunk.to_vec(),
                auth_path: tree.auth_path_for_chunk(chunk_index, 0),
            });
        }
    }

    Ok(BaoEncodedStream {
        root_hash,
        total_len,
        chunk_count: total_chunks,
        packets,
    })
}

/// Fail-closed incremental 4 KiB chunk-group Bao stream verifier.
///
/// Rejects any 1-bit tamper in chunk #0 (or any chunk `k`) immediately on arrival BEFORE
/// storing unverified bytes or pre-allocating slots for unverified chunks.
#[derive(Clone, Debug)]
pub struct BaoStreamVerifier {
    expected_root: [u8; 32],
    total_len: u64,
    chunk_count: u64,
    verified_chunks: BTreeMap<u64, Vec<u8>>,
    chunks_verified: u64,
    buffered_verified_bytes: u64,
    aborted: bool,
}

impl BaoStreamVerifier {
    /// Initialize a fail-closed stream verifier pinned strictly to `(expected_root, total_len)`.
    ///
    /// Performs ZERO slot pre-allocation prior to chunk #0 verification so an untrusted peer
    /// claiming a 256 MiB stream cannot force heap allocation before proving packet #0.
    pub fn new(expected_root: [u8; 32], total_len: u64) -> Result<Self, BaoStreamError> {
        let chunk_count = validate_stream_len(total_len)?;
        Ok(Self {
            expected_root,
            total_len,
            chunk_count,
            verified_chunks: BTreeMap::new(),
            chunks_verified: 0,
            buffered_verified_bytes: 0,
            aborted: false,
        })
    }

    pub const fn expected_root(&self) -> &[u8; 32] {
        &self.expected_root
    }

    pub const fn total_len(&self) -> u64 {
        self.total_len
    }

    pub const fn chunk_count(&self) -> u64 {
        self.chunk_count
    }

    pub const fn chunks_verified(&self) -> u64 {
        self.chunks_verified
    }

    pub const fn buffered_verified_bytes(&self) -> u64 {
        self.buffered_verified_bytes
    }

    /// Number of lazily allocated verified chunk slots currently held in memory.
    pub fn allocated_slot_count(&self) -> usize {
        self.verified_chunks.len()
    }

    pub const fn is_aborted(&self) -> bool {
        self.aborted
    }

    /// Incrementally verify a single 4 KiB chunk packet against `expected_root` in O(log N).
    ///
    /// On ANY error (root mismatch, OOB chunk, truncated proof, length mismatch, duplicate),
    /// permanently aborts the stream and buffers ZERO bytes from the rejected packet.
    pub fn verify_chunk(&mut self, packet: &BaoChunkPacket) -> Result<(), BaoStreamError> {
        let BaoChunkPacket {
            chunk_index,
            data,
            auth_path,
        } = packet;

        if self.aborted {
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::StreamAborted,
                "cannot verify chunk: Bao stream verifier already aborted after prior tamper/error",
            ));
        }

        if *chunk_index >= self.chunk_count {
            self.aborted = true;
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::ChunkOob,
                format!(
                    "chunk index {chunk_index} out of bounds for chunk_count={}",
                    self.chunk_count
                ),
            ));
        }

        if self.verified_chunks.contains_key(chunk_index) {
            self.aborted = true;
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::DuplicateChunk,
                format!("duplicate chunk index {chunk_index} rejected fail-closed"),
            ));
        }

        let expected_len = match expected_chunk_len(self.total_len, *chunk_index) {
            Ok(len) => len,
            Err(err) => {
                self.aborted = true;
                return Err(err);
            }
        };
        if data.len() != expected_len {
            self.aborted = true;
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::LengthMismatch,
                format!(
                    "chunk {chunk_index} byte length {} != expected {expected_len}",
                    data.len()
                ),
            ));
        }

        let turns = match expected_path_turns(*chunk_index, self.chunk_count) {
            Ok(t) => t,
            Err(err) => {
                self.aborted = true;
                return Err(err);
            }
        };
        if auth_path.len() != turns.len() {
            self.aborted = true;
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::ProofTruncated,
                format!(
                    "chunk {chunk_index} auth_path length {} != required Merkle depth {}",
                    auth_path.len(),
                    turns.len()
                ),
            ));
        }

        let mut cv = match bao_leaf_cv(*chunk_index, data) {
            Ok(v) => v,
            Err(err) => {
                self.aborted = true;
                return Err(err);
            }
        };
        for (sib, is_right) in auth_path.iter().zip(turns.iter()) {
            cv = if *is_right {
                bao_parent_cv(sib, &cv)
            } else {
                bao_parent_cv(&cv, sib)
            };
        }

        let computed_root = bao_finalize_root(self.total_len, &cv);
        if !ct_root_eq(&computed_root, &self.expected_root) {
            self.aborted = true;
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::RootMismatch,
                format!(
                    "chunk {chunk_index} failed Bao Merkle root check immediately (stream aborted; {} verified bytes buffered)",
                    self.buffered_verified_bytes
                ),
            ));
        }

        self.verified_chunks.insert(*chunk_index, data.clone());
        self.chunks_verified = self.chunks_verified.saturating_add(1);
        self.buffered_verified_bytes = self
            .buffered_verified_bytes
            .saturating_add(data.len() as u64);
        Ok(())
    }

    /// Assemble the complete verified byte buffer once 100% of chunks have passed verification.
    pub fn finish(self) -> Result<Vec<u8>, BaoStreamError> {
        if self.aborted {
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::StreamAborted,
                "cannot finish aborted Bao stream",
            ));
        }
        if self.chunks_verified != self.chunk_count {
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::ProofTruncated,
                format!(
                    "incomplete Bao stream: verified {} of {} chunks",
                    self.chunks_verified, self.chunk_count
                ),
            ));
        }
        if self.buffered_verified_bytes != self.total_len {
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::LengthMismatch,
                format!(
                    "verified byte count {} != expected total_len {}",
                    self.buffered_verified_bytes, self.total_len
                ),
            ));
        }
        let total_len_usize = usize::try_from(self.total_len).map_err(|_| {
            BaoStreamError::new(
                BaoStreamErrorKind::CapacityExceeded,
                "verified total_len exceeds usize::MAX",
            )
        })?;
        let mut out = Vec::with_capacity(total_len_usize);
        for expected_idx in 0..self.chunk_count {
            let chunk = self.verified_chunks.get(&expected_idx).ok_or_else(|| {
                BaoStreamError::new(
                    BaoStreamErrorKind::ProofTruncated,
                    format!("missing verified chunk {expected_idx} during Bao stream finish"),
                )
            })?;
            out.extend_from_slice(chunk);
        }
        if (out.len() as u64) != self.total_len {
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::LengthMismatch,
                format!(
                    "assembled output len {} != total_len {}",
                    out.len(),
                    self.total_len
                ),
            ));
        }
        Ok(out)
    }
}

/// Extract a minimal O(K + log N) sparse byte-range proof for `[byte_offset, byte_offset + byte_len)`.
pub fn extract_slice_proof(
    data: &[u8],
    byte_offset: u64,
    byte_len: u64,
) -> Result<BaoSliceProof, BaoStreamError> {
    let total_len = data.len() as u64;
    let (total_chunks, leaf_cvs) = compute_leaf_cvs(data)?;
    let end_exclusive = byte_offset.checked_add(byte_len).ok_or_else(|| {
        BaoStreamError::new(BaoStreamErrorKind::InvalidRange, "slice range overflow")
    })?;
    if byte_len == 0 || end_exclusive > total_len {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::InvalidRange,
            format!(
                "invalid slice range [{byte_offset}..{end_exclusive}) for total_len={total_len}"
            ),
        ));
    }

    let start_chunk = byte_offset / (BAO_CHUNK_GROUP_BYTES as u64);
    let end_chunk_inclusive = (end_exclusive - 1) / (BAO_CHUNK_GROUP_BYTES as u64);

    let tree = BaoTreeNode::build(&leaf_cvs, 0, total_chunks);
    let mut frontier_cvs = Vec::new();
    tree.collect_slice_frontier(
        0,
        total_chunks,
        start_chunk,
        end_chunk_inclusive,
        &mut frontier_cvs,
    );

    let mut chunks = Vec::with_capacity((end_chunk_inclusive - start_chunk + 1) as usize);
    for chunk_idx in start_chunk..=end_chunk_inclusive {
        let start = (chunk_idx as usize) * BAO_CHUNK_GROUP_BYTES;
        let expected_len = expected_chunk_len(total_len, chunk_idx)?;
        let end = start + expected_len;
        chunks.push(data[start..end].to_vec());
    }

    Ok(BaoSliceProof {
        total_len,
        byte_offset,
        byte_len,
        start_chunk,
        end_chunk_inclusive,
        chunks,
        frontier_cvs,
    })
}

fn verify_slice_subtree(
    lo: u64,
    count: u64,
    total_len: u64,
    start_chunk: u64,
    end_chunk_inclusive: u64,
    chunks: &[Vec<u8>],
    chunk_cursor: &mut usize,
    frontier_cvs: &[[u8; 32]],
    frontier_cursor: &mut usize,
) -> Result<[u8; 32], BaoStreamError> {
    let hi_inclusive = lo + count - 1;
    if hi_inclusive < start_chunk || lo > end_chunk_inclusive {
        let cv = frontier_cvs.get(*frontier_cursor).ok_or_else(|| {
            BaoStreamError::new(
                BaoStreamErrorKind::ProofTruncated,
                "truncated Bao slice proof: missing frontier CV",
            )
        })?;
        *frontier_cursor += 1;
        return Ok(*cv);
    }
    if count == 1 {
        let chunk_bytes = chunks.get(*chunk_cursor).ok_or_else(|| {
            BaoStreamError::new(
                BaoStreamErrorKind::ProofTruncated,
                "truncated Bao slice proof: missing chunk payload",
            )
        })?;
        *chunk_cursor += 1;
        let expected_len = expected_chunk_len(total_len, lo)?;
        if chunk_bytes.len() != expected_len {
            return Err(BaoStreamError::new(
                BaoStreamErrorKind::LengthMismatch,
                format!(
                    "slice chunk {lo} length {} != expected {expected_len}",
                    chunk_bytes.len()
                ),
            ));
        }
        return bao_leaf_cv(lo, chunk_bytes);
    }
    let left_chunks = largest_power_of_two_less_than(count);
    let left_cv = verify_slice_subtree(
        lo,
        left_chunks,
        total_len,
        start_chunk,
        end_chunk_inclusive,
        chunks,
        chunk_cursor,
        frontier_cvs,
        frontier_cursor,
    )?;
    let right_cv = verify_slice_subtree(
        lo + left_chunks,
        count - left_chunks,
        total_len,
        start_chunk,
        end_chunk_inclusive,
        chunks,
        chunk_cursor,
        frontier_cvs,
        frontier_cursor,
    )?;
    Ok(bao_parent_cv(&left_cv, &right_cv))
}

/// Verify an O(K + log N) sparse byte-range [`BaoSliceProof`] against `expected_root` and return
/// the exact authenticated bytes for `[proof.byte_offset, proof.byte_offset + proof.byte_len)`.
pub fn verify_slice_proof(
    expected_root: &[u8; 32],
    proof: &BaoSliceProof,
) -> Result<Vec<u8>, BaoStreamError> {
    let BaoSliceProof {
        total_len,
        byte_offset,
        byte_len,
        start_chunk,
        end_chunk_inclusive,
        chunks,
        frontier_cvs,
    } = proof;

    let total_chunks = validate_stream_len(*total_len)?;
    let end_exclusive = byte_offset.checked_add(*byte_len).ok_or_else(|| {
        BaoStreamError::new(BaoStreamErrorKind::InvalidRange, "slice range overflow")
    })?;
    if *byte_len == 0 || end_exclusive > *total_len {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::InvalidRange,
            format!(
                "invalid slice range [{byte_offset}..{end_exclusive}) for total_len={total_len}"
            ),
        ));
    }

    let expected_start = *byte_offset / (BAO_CHUNK_GROUP_BYTES as u64);
    let expected_end = (end_exclusive - 1) / (BAO_CHUNK_GROUP_BYTES as u64);
    if *start_chunk != expected_start || *end_chunk_inclusive != expected_end {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::ChunkOob,
            format!(
                "slice chunk bounds [{start_chunk}..={end_chunk_inclusive}] != expected [{expected_start}..={expected_end}]"
            ),
        ));
    }

    let mut chunk_cursor = 0usize;
    let mut frontier_cursor = 0usize;
    let top_cv = verify_slice_subtree(
        0,
        total_chunks,
        *total_len,
        expected_start,
        expected_end,
        chunks,
        &mut chunk_cursor,
        frontier_cvs,
        &mut frontier_cursor,
    )?;

    if chunk_cursor != chunks.len() || frontier_cursor != frontier_cvs.len() {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::ProofTruncated,
            format!(
                "unexpected trailing elements in Bao slice proof (chunks {chunk_cursor}/{}, frontier {frontier_cursor}/{})",
                chunks.len(),
                frontier_cvs.len()
            ),
        ));
    }

    let computed_root = bao_finalize_root(*total_len, &top_cv);
    if !ct_root_eq(&computed_root, expected_root) {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::RootMismatch,
            "Bao sparse slice proof failed Merkle root verification",
        ));
    }

    let mut assembled = Vec::with_capacity(chunks.iter().map(Vec::len).sum());
    for chunk in chunks {
        assembled.extend_from_slice(chunk);
    }
    let rel_start = (*byte_offset - expected_start * (BAO_CHUNK_GROUP_BYTES as u64)) as usize;
    let rel_end = rel_start + (*byte_len as usize);
    let slice = assembled.get(rel_start..rel_end).ok_or_else(|| {
        BaoStreamError::new(
            BaoStreamErrorKind::LengthMismatch,
            "slice byte extraction out of verified chunk bounds",
        )
    })?;
    Ok(slice.to_vec())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_payload(len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
        for i in 0..len {
            x = x.wrapping_mul(6364136223846793005).wrapping_add(i as u64 | 1);
            out.push((x >> 56) as u8);
        }
        out
    }

    #[test]
    fn bao_stream_roundtrip_and_immediate_packet_1_tamper_rejection() {
        // 13 chunks (~51 KiB) — non-power-of-two chunk count & non-4K-aligned final chunk
        let payload = sample_payload(12 * BAO_CHUNK_GROUP_BYTES + 1337);
        let encoded = encode_bao_stream(&payload).expect("encode bao stream");
        assert_eq!(encoded.chunk_count, 13);
        assert_eq!(encoded.packets.len(), 13);
        assert_eq!(encoded.root_hash, compute_bao_root(&payload).unwrap());
        // O(log N): 13 chunks => depth <= 4
        for pkt in &encoded.packets {
            assert!(pkt.auth_path.len() <= 4);
        }

        // Full positive incremental verification
        let mut ok_verifier =
            BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).expect("new verifier");
        for pkt in &encoded.packets {
            ok_verifier.verify_chunk(pkt).expect("verify chunk");
        }
        let reassembled = ok_verifier.finish().expect("finish");
        assert_eq!(reassembled, payload);

        // 1-bit tamper in chunk #0 MUST fail IMMEDIATELY on packet #1 with 0 bytes buffered!
        let mut tampered_pkt0 = encoded.packets[0].clone();
        tampered_pkt0.data[0] ^= 0x01;
        let mut bad_verifier =
            BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).expect("new verifier");
        let err = bad_verifier
            .verify_chunk(&tampered_pkt0)
            .expect_err("1-bit chunk-0 tamper must fail on packet #1");
        assert_eq!(err.code, E_BAO_ROOT_MISMATCH);
        assert!(bad_verifier.is_aborted());
        assert_eq!(bad_verifier.chunks_verified(), 0);
        assert_eq!(bad_verifier.buffered_verified_bytes(), 0);

        // Subsequent packets after abort MUST also fail closed immediately
        let post_abort = bad_verifier
            .verify_chunk(&encoded.packets[1])
            .expect_err("aborted stream must reject subsequent packets");
        assert_eq!(post_abort.code, E_BAO_STREAM_ABORTED);
    }

    #[test]
    fn bao_stream_rejects_oob_truncated_and_length_mismatch() {
        let payload = sample_payload(5 * BAO_CHUNK_GROUP_BYTES + 77);
        let encoded = encode_bao_stream(&payload).expect("encode");

        // OOB chunk index
        let mut v_oob = BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).unwrap();
        let mut pkt_oob = encoded.packets[0].clone();
        pkt_oob.chunk_index = encoded.chunk_count;
        assert_eq!(
            v_oob.verify_chunk(&pkt_oob).unwrap_err().code,
            E_BAO_CHUNK_OOB
        );

        // Truncated auth_path
        let mut v_trunc = BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).unwrap();
        let mut pkt_trunc = encoded.packets[0].clone();
        pkt_trunc.auth_path.pop();
        assert_eq!(
            v_trunc.verify_chunk(&pkt_trunc).unwrap_err().code,
            E_BAO_PROOF_TRUNCATED
        );

        // Wrong chunk byte length
        let mut v_len = BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).unwrap();
        let mut pkt_len = encoded.packets[0].clone();
        pkt_len.data.pop();
        assert_eq!(
            v_len.verify_chunk(&pkt_len).unwrap_err().code,
            E_BAO_LENGTH_MISMATCH
        );

        // Tamper in middle chunk k=3 rejected immediately before chunks 4..5
        let mut v_mid = BaoStreamVerifier::new(encoded.root_hash, encoded.total_len).unwrap();
        for i in 0..3 {
            v_mid.verify_chunk(&encoded.packets[i]).unwrap();
        }
        let mut pkt3 = encoded.packets[3].clone();
        pkt3.data[4095] ^= 0x80;
        assert_eq!(
            v_mid.verify_chunk(&pkt3).unwrap_err().code,
            E_BAO_ROOT_MISMATCH
        );
        assert_eq!(v_mid.chunks_verified(), 3);
    }

    #[test]
    fn bao_sparse_slice_proof_verifies_and_rejects_1bit_tamper() {
        let payload = sample_payload(16 * BAO_CHUNK_GROUP_BYTES + 512);
        let root = compute_bao_root(&payload).expect("root");

        // Cross-chunk sparse range [17000..26500) -> only chunks 4, 5, 6!
        let offset = 17_000u64;
        let len = 9_500u64;
        let proof = extract_slice_proof(&payload, offset, len).expect("slice proof");
        assert_eq!(proof.start_chunk, 4);
        assert_eq!(proof.end_chunk_inclusive, 6);
        assert_eq!(proof.chunks.len(), 3);
        // O(log N) frontier CVs (far smaller than 17 total chunks)
        assert!(proof.frontier_cvs.len() <= 5);

        let verified = verify_slice_proof(&root, &proof).expect("verify slice");
        assert_eq!(verified, payload[offset as usize..(offset + len) as usize]);

        // 1-bit tamper in slice chunk data -> E_BAO_ROOT_MISMATCH
        let mut tampered_slice = proof.clone();
        tampered_slice.chunks[1][123] ^= 0x04;
        assert_eq!(
            verify_slice_proof(&root, &tampered_slice).unwrap_err().code,
            E_BAO_ROOT_MISMATCH
        );

        // Truncated frontier CV -> E_BAO_PROOF_TRUNCATED
        let mut trunc_slice = proof;
        trunc_slice.frontier_cvs.pop();
        assert_eq!(
            verify_slice_proof(&root, &trunc_slice).unwrap_err().code,
            E_BAO_PROOF_TRUNCATED
        );
    }

    #[test]
    fn p1_bao_verifier_lazy_allocation_zero_slots_before_chunk_0_and_u32_len_check() {
        // Claiming maximum 256 MiB stream (65,536 chunks) MUST NOT pre-allocate any chunk slots
        // prior to verifying packet #0!
        let fake_root = [0xab; 32];
        let mut verifier =
            BaoStreamVerifier::new(fake_root, MAX_BAO_STREAM_BYTES).expect("init 256 MiB verifier");
        assert_eq!(verifier.chunk_count(), MAX_BAO_CHUNKS as u64);
        assert_eq!(verifier.allocated_slot_count(), 0);
        assert_eq!(verifier.buffered_verified_bytes(), 0);

        // Sending a forged chunk #0 fails immediately with ZERO chunk slots allocated!
        let bogus_pkt0 = BaoChunkPacket {
            chunk_index: 0,
            data: vec![0x55; BAO_CHUNK_GROUP_BYTES],
            auth_path: vec![[0x11; 32]; 16],
        };
        let err = verifier
            .verify_chunk(&bogus_pkt0)
            .expect_err("forged chunk #0 must fail immediately");
        assert_eq!(err.code, E_BAO_ROOT_MISMATCH);
        assert!(verifier.is_aborted());
        assert_eq!(verifier.allocated_slot_count(), 0);
        assert_eq!(verifier.buffered_verified_bytes(), 0);

        // bao_leaf_cv u32::MAX length guard rejects lengths > u32::MAX fail-closed
        assert_eq!(validate_bao_leaf_len(u32::MAX as u64).unwrap(), u32::MAX);
        let overflow_err = validate_bao_leaf_len((u32::MAX as u64) + 1)
            .expect_err("length > u32::MAX must fail closed");
        assert_eq!(overflow_err.code, E_BAO_LENGTH_MISMATCH);
    }
}
