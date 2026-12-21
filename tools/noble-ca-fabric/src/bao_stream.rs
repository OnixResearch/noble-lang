#![forbid(unsafe_code)]
//! Compact 4 KiB Chunk-Group BLAKE3 Merkle Streaming (`bao-tree`) Encoder & Incremental Verifier
//! for `noble-ca-fabric` (zero cyclic dependency on `noble-iroh-store`).

use std::collections::BTreeMap;

use noble_verify_core::pqc_lms::ct_root_eq;
use serde::{Deserialize, Serialize};

use crate::{CaFabricError, E_BAO_ROOT_MISMATCH, E_CA_FABRIC_INVALID_INPUT};

/// 4 KiB chunk-group granularity matching page-aligned Bao streaming.
pub const BAO_CHUNK_GROUP_BYTES: usize = 4_096;

const BAO_LEAF_DOMAIN: &[u8] = b"noble-bao-4k-leaf/v1\0";
const BAO_PARENT_DOMAIN: &[u8] = b"noble-bao-4k-parent/v1\0";
const BAO_ROOT_DOMAIN: &[u8] = b"noble-bao-4k-root/v1\0";
const MAX_BAO_STREAM_BYTES: u64 = 256 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaoChunkPacket {
    pub chunk_index: u64,
    pub data: Vec<u8>,
    pub auth_path: Vec<[u8; 32]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaoEncodedStream {
    pub root_hash: [u8; 32],
    pub total_len: u64,
    pub chunk_count: u64,
    pub packets: Vec<BaoChunkPacket>,
}

const fn largest_power_of_two_less_than(n: u64) -> u64 {
    let shift = 63u32.saturating_sub((n - 1).leading_zeros());
    1u64 << shift
}

pub const fn chunk_count_for_len(total_len: u64) -> u64 {
    if total_len == 0 {
        1
    } else {
        ((total_len - 1) / (BAO_CHUNK_GROUP_BYTES as u64)) + 1
    }
}

fn leaf_cv(chunk_index: u64, data: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(BAO_LEAF_DOMAIN);
    h.update(&chunk_index.to_le_bytes());
    h.update(&(data.len() as u64).to_le_bytes());
    h.update(data);
    *h.finalize().as_bytes()
}

fn parent_cv(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(BAO_PARENT_DOMAIN);
    h.update(left);
    h.update(right);
    *h.finalize().as_bytes()
}

fn root_cv(total_len: u64, top_cv: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(BAO_ROOT_DOMAIN);
    h.update(&total_len.to_le_bytes());
    h.update(top_cv);
    *h.finalize().as_bytes()
}

fn subtree_cv(leaves: &[[u8; 32]]) -> [u8; 32] {
    if leaves.len() <= 1 {
        return leaves.first().copied().unwrap_or([0u8; 32]);
    }
    let split = largest_power_of_two_less_than(leaves.len() as u64) as usize;
    let left = subtree_cv(&leaves[..split]);
    let right = subtree_cv(&leaves[split..]);
    parent_cv(&left, &right)
}

fn collect_auth_path(leaves: &[[u8; 32]], target: usize, out: &mut Vec<[u8; 32]>) {
    if leaves.len() <= 1 {
        return;
    }
    let split = largest_power_of_two_less_than(leaves.len() as u64) as usize;
    if target < split {
        collect_auth_path(&leaves[..split], target, out);
        out.push(subtree_cv(&leaves[split..]));
    } else {
        collect_auth_path(&leaves[split..], target - split, out);
        out.push(subtree_cv(&leaves[..split]));
    }
}

fn verify_path_top_cv(
    leaf: [u8; 32],
    chunk_index: u64,
    total_chunks: u64,
    auth_path: &[[u8; 32]],
) -> Result<[u8; 32], CaFabricError> {
    let mut directions = Vec::new();
    let mut n = total_chunks;
    let mut idx = chunk_index;
    while n > 1 {
        let split = largest_power_of_two_less_than(n);
        if idx < split {
            directions.push(true);
            n = split;
        } else {
            directions.push(false);
            idx -= split;
            n -= split;
        }
    }
    if directions.len() != auth_path.len() {
        return Err(CaFabricError::new(
            E_BAO_ROOT_MISMATCH,
            format!(
                "Bao auth_path len {} != expected {}",
                auth_path.len(),
                directions.len()
            ),
        ));
    }
    let mut cur = leaf;
    for (is_left, sibling) in directions.into_iter().rev().zip(auth_path.iter()) {
        cur = if is_left {
            parent_cv(&cur, sibling)
        } else {
            parent_cv(sibling, &cur)
        };
    }
    Ok(cur)
}

pub fn encode_bao_stream(bytes: &[u8]) -> Result<BaoEncodedStream, CaFabricError> {
    let total_len = u64::try_from(bytes.len()).map_err(|_| {
        CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, "blob len exceeds u64")
    })?;
    if total_len > MAX_BAO_STREAM_BYTES {
        return Err(CaFabricError::new(
            E_CA_FABRIC_INVALID_INPUT,
            format!("blob len {total_len} exceeds max {MAX_BAO_STREAM_BYTES}"),
        ));
    }
    let chunk_count = chunk_count_for_len(total_len);
    let mut chunks: Vec<Vec<u8>> = Vec::with_capacity(chunk_count as usize);
    let mut leaves: Vec<[u8; 32]> = Vec::with_capacity(chunk_count as usize);
    if bytes.is_empty() {
        chunks.push(Vec::new());
        leaves.push(leaf_cv(0, &[]));
    } else {
        for (i, slice) in bytes.chunks(BAO_CHUNK_GROUP_BYTES).enumerate() {
            chunks.push(slice.to_vec());
            leaves.push(leaf_cv(i as u64, slice));
        }
    }
    let top = subtree_cv(&leaves);
    let root_hash = root_cv(total_len, &top);
    let mut packets = Vec::with_capacity(chunks.len());
    for (i, data) in chunks.into_iter().enumerate() {
        let mut auth_path = Vec::new();
        collect_auth_path(&leaves, i, &mut auth_path);
        packets.push(BaoChunkPacket {
            chunk_index: i as u64,
            data,
            auth_path,
        });
    }
    Ok(BaoEncodedStream {
        root_hash,
        total_len,
        chunk_count,
        packets,
    })
}

pub struct BaoStreamVerifier {
    expected_root: [u8; 32],
    total_len: u64,
    chunk_count: u64,
    aborted: bool,
    chunks: BTreeMap<u64, Vec<u8>>,
}

impl BaoStreamVerifier {
    pub fn new(expected_root: [u8; 32], total_len: u64) -> Result<Self, CaFabricError> {
        if total_len > MAX_BAO_STREAM_BYTES {
            return Err(CaFabricError::new(
                E_CA_FABRIC_INVALID_INPUT,
                format!("total_len {total_len} exceeds max {MAX_BAO_STREAM_BYTES}"),
            ));
        }
        Ok(Self {
            expected_root,
            total_len,
            chunk_count: chunk_count_for_len(total_len),
            aborted: false,
            chunks: BTreeMap::new(),
        })
    }

    pub fn verify_chunk(&mut self, packet: &BaoChunkPacket) -> Result<(), CaFabricError> {
        if self.aborted {
            return Err(CaFabricError::new(
                E_BAO_ROOT_MISMATCH,
                "Bao verifier permanently aborted after prior tamper",
            ));
        }
        if packet.chunk_index >= self.chunk_count {
            self.aborted = true;
            return Err(CaFabricError::new(
                E_BAO_ROOT_MISMATCH,
                format!(
                    "chunk_index {} out of bounds (chunk_count={})",
                    packet.chunk_index, self.chunk_count
                ),
            ));
        }
        let leaf = leaf_cv(packet.chunk_index, &packet.data);
        let top = match verify_path_top_cv(
            leaf,
            packet.chunk_index,
            self.chunk_count,
            &packet.auth_path,
        ) {
            Ok(cv) => cv,
            Err(e) => {
                self.aborted = true;
                return Err(e);
            }
        };
        let derived_root = root_cv(self.total_len, &top);
        if !ct_root_eq(&derived_root, &self.expected_root) {
            self.aborted = true;
            return Err(CaFabricError::new(
                E_BAO_ROOT_MISMATCH,
                format!(
                    "1-bit tamper detected on Bao chunk #{}: root hash mismatch",
                    packet.chunk_index
                ),
            ));
        }
        self.chunks.insert(packet.chunk_index, packet.data.clone());
        Ok(())
    }

    pub fn finish(self) -> Result<Vec<u8>, CaFabricError> {
        if self.aborted || (self.chunks.len() as u64) != self.chunk_count {
            return Err(CaFabricError::new(
                E_BAO_ROOT_MISMATCH,
                "Bao stream incomplete or aborted",
            ));
        }
        let mut out = Vec::with_capacity(self.total_len as usize);
        for idx in 0..self.chunk_count {
            let chunk = self.chunks.get(&idx).ok_or_else(|| {
                CaFabricError::new(E_BAO_ROOT_MISMATCH, format!("missing Bao chunk {idx}"))
            })?;
            out.extend_from_slice(chunk);
        }
        if (out.len() as u64) != self.total_len {
            return Err(CaFabricError::new(
                E_BAO_ROOT_MISMATCH,
                "reassembled Bao length mismatch",
            ));
        }
        Ok(out)
    }
}
