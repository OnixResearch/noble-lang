#![forbid(unsafe_code)]
//! Canonical 4 KiB Chunk-Group BLAKE3 Merkle Streaming (`bao-tree`) re-exported from
//! `#![no_std]` Verus-backed `noble-store-core::bao_stream` (single source of truth),
//! preserving Verus `check_iroh_bao_and_gossip_gate` attachment for `noble-iroh-store`.

pub use noble_store_core::bao_stream::{
    bao_finalize_root, bao_leaf_cv, bao_parent_cv, chunk_count_for_len, compute_bao_root,
    encode_bao_stream, extract_slice_proof, validate_bao_leaf_len, verify_slice_proof,
    BaoChunkPacket, BaoEncodedStream, BaoSliceProof, BaoStreamError, BaoStreamErrorKind,
    BaoStreamVerifier, BAO_CHUNK_GROUP_BYTES, BAO_LEAF_DOMAIN, BAO_PARENT_DOMAIN, BAO_ROOT_DOMAIN,
    E_BAO_CAPACITY_EXCEEDED, E_BAO_CHUNK_OOB, E_BAO_DUPLICATE_CHUNK, E_BAO_INVALID_RANGE,
    E_BAO_LENGTH_MISMATCH, E_BAO_PROOF_TRUNCATED, E_BAO_ROOT_MISMATCH, E_BAO_STREAM_ABORTED,
    MAX_BAO_CHUNKS, MAX_BAO_STREAM_BYTES, MAX_BAO_TREE_DEPTH,
};

/// Exact expected byte length of `chunk_index` in a stream of `total_len` bytes,
/// gated by Verus `check_iroh_bao_and_gossip_gate` before delegating to `noble-store-core::bao_stream`.
pub fn expected_chunk_len(total_len: u64, chunk_index: u64) -> Result<usize, BaoStreamError> {
    let total_chunks = chunk_count_for_len(total_len);
    if noble_verified_cores::tools_runtime_core::check_iroh_bao_and_gossip_gate(
        chunk_index < total_chunks,
        true,
        chunk_index,
        total_chunks,
    )
    .is_err()
    {
        return Err(BaoStreamError::new(
            BaoStreamErrorKind::ChunkOob,
            format!("chunk index {chunk_index} out of bounds for total_chunks={total_chunks}"),
        ));
    }
    noble_store_core::bao_stream::expected_chunk_len(total_len, chunk_index)
}
