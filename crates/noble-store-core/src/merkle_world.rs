#![forbid(unsafe_code)]
//! Unified `#![no_std]` + `alloc` 100x CA Store Noble DAG (`NMD1`).
//!
//! Implements all three tiers of Noble's content-addressed Merkle world store strictly over
//! [`SlotStoragePort`] with ZERO POSIX syscalls, ZERO `serde_json` in the binary wire codec,
//! ZERO `unsafe`, ZERO `#[allow(...)]`, and ZERO `..` struct wildcards:
//!
//! 1. **Tier 1 — Unified Merkle-HAMT World Root (`NMD1`):**
//!    - Closed [`WorldNodeKind`] enum with canonical length-prefixed binary wire envelopes.
//!    - Persistent 16-way [`MerkleHamtIndex`] (depth `<= 16`, 4-bit nibble fanout, compressed
//!      leaf paths, history-independent canonical deletion) stored strictly in CAS blobs.
//!    - Sealed [`WorldRootSnapshot`] MVCC witness binding `(generation, parent_world_root,
//!      spec_subgraph_root, pareto_egraph_root, equiv_edges_root, vein_promotions_blob)`.
//! 2. **Tier 2 — `NFD1` Subgraph Memoization & Proof-Carrying Pareto E-Graph:**
//!    - [`index_flat_dag_subgraphs`] indexes every hash-consed [`DagDigest`] in a
//!      [`FlatDagArena`] into `spec_subgraph_root` for O(1) cross-module proof reuse.
//!    - [`ParetoFrontierTable`] maintains pruned non-dominated per-`(spec_id, isa_tag)`
//!      frontiers with O(1) [`resolve_pareto_optimal`] budget queries.
//!    - [`record_equiv_edge`] + [`check_dep_cut_unaffected`] formalize zero-reproof early cutoff.
//! 3. **Tier 3 — Merkle Subtree Set-Reconciliation:**
//!    - [`diff_hamt_roots`] descends ONLY differing subtrees (`local_child != remote_child`).
//!    - [`reconcile_world_from_peer`] transfers ONLY missing blobs, verifying every blob's
//!      BLAKE3 digest via [`SlotStoragePort::put_blob_verified`] fail-closed.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Reverse;

use noble_verify_ext::flat_ssa_dag::{DagDigest, DagNodeId, FlatDagArena, FlatDagNode};

use crate::core::Blake3Hex32;
use crate::flat_dag_store::put_flat_dag;
use crate::storage_port::{verify_blob_digest, SlotStoragePort, StoreError};

/// Canonical 8-byte wire magic + version prefix for `NMD1` Merkle world nodes
/// (`b"NMD1"` + `1u32` little-endian).
pub const NMD1_MAGIC: [u8; 8] = *b"NMD1\x01\x00\x00\x00";

/// Domain separator for canonical domain-separated `NMD1` node identities.
pub const WORLD_NODE_DOMAIN: &[u8] = b"noble-merkle-world-node/v1\0";

/// Domain separator for `(spec_id, isa_tag)` Pareto frontier HAMT keys.
pub const PARETO_KEY_DOMAIN: &[u8] = b"noble-pareto-key/v1\0";

/// Domain separator for canonical E-graph equivalence edge HAMT keys.
pub const EQUIV_EDGE_KEY_DOMAIN: &[u8] = b"noble-equiv-edge-key/v1\0";

/// Maximum depth of the persistent 16-way Merkle-HAMT (4 bits/level = 64 prefix bits).
pub const MAX_HAMT_DEPTH: usize = 16;

/// Maximum serialized byte size of a single `NMD1` wire node (256 KiB).
pub const MAX_WORLD_NODE_BYTES: usize = 256 * 1024;

/// Maximum non-dominated candidates retained in a single `(spec_id, isa_tag)` Pareto frontier.
pub const MAX_PARETO_FRONTIER_ENTRIES: usize = 256;

/// Maximum reachable blobs collected in a single mark-and-sweep traversal.
pub const MAX_HAMT_REACHABLE_BLOBS: usize = 65_536;

/// Maximum byte length of a validated ISA tag string.
pub const MAX_ISA_TAG_BYTES: usize = 64;

/// Fail-closed error code: `NMD1` wire magic/version prefix mismatch.
pub const E_MERKLE_WORLD_MAGIC: &str = "E_MERKLE_WORLD_MAGIC";
/// Fail-closed error code: unknown or mismatched [`WorldNodeKind`] tag.
pub const E_MERKLE_WORLD_KIND: &str = "E_MERKLE_WORLD_KIND";
/// Fail-closed error code: truncated `NMD1` binary payload.
pub const E_MERKLE_WORLD_TRUNCATED: &str = "E_MERKLE_WORLD_TRUNCATED";
/// Fail-closed error code: unexpected trailing bytes after decoded `NMD1` payload.
pub const E_MERKLE_WORLD_TRAILING_BYTES: &str = "E_MERKLE_WORLD_TRAILING_BYTES";
/// Fail-closed error code: referenced CAS blob not found in storage.
pub const E_MERKLE_WORLD_BLOB_NOT_FOUND: &str = "E_MERKLE_WORLD_BLOB_NOT_FOUND";
/// Fail-closed error code: HAMT traversal or insertion exceeded [`MAX_HAMT_DEPTH`].
pub const E_MERKLE_WORLD_MAX_DEPTH: &str = "E_MERKLE_WORLD_MAX_DEPTH";
/// Fail-closed error code: malformed HAMT internal node bitmap or child array.
pub const E_MERKLE_WORLD_INVALID_BITMAP: &str = "E_MERKLE_WORLD_INVALID_BITMAP";
/// Fail-closed error code: invalid candidate fields (empty/bad ISA tag or zero step/code bound).
pub const E_MERKLE_WORLD_INVALID_CANDIDATE: &str = "E_MERKLE_WORLD_INVALID_CANDIDATE";
/// Fail-closed error code: non-monotonic MVCC world generation or missing parent root.
pub const E_MERKLE_WORLD_INVALID_GENERATION: &str = "E_MERKLE_WORLD_INVALID_GENERATION";
/// Fail-closed error code: decoded frontier or equivalence record disagrees with lookup key.
pub const E_MERKLE_WORLD_KEY_MISMATCH: &str = "E_MERKLE_WORLD_KEY_MISMATCH";

const NMD1_HEADER_LEN: usize = 13;

fn world_err(code: &'static str, detail: impl core::fmt::Display) -> StoreError {
    StoreError::Storage(format!("{code}: {detail}"))
}

/// Closed enumeration of canonical `NMD1` Merkle world node types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum WorldNodeKind {
    SpecNfd1 = 0x01,
    ProofNld1 = 0x02,
    CodeNpkgV3 = 0x03,
    EquivEdge = 0x04,
    HamtInternal = 0x05,
    HamtLeaf = 0x06,
    WorldRoot = 0x07,
}

impl WorldNodeKind {
    /// Canonical single-byte wire tag.
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Decode a canonical wire tag fail-closed.
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0x01 => Some(Self::SpecNfd1),
            0x02 => Some(Self::ProofNld1),
            0x03 => Some(Self::CodeNpkgV3),
            0x04 => Some(Self::EquivEdge),
            0x05 => Some(Self::HamtInternal),
            0x06 => Some(Self::HamtLeaf),
            0x07 => Some(Self::WorldRoot),
            _ => None,
        }
    }

    /// Stable diagnostic label for this node kind.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SpecNfd1 => "SpecNfd1",
            Self::ProofNld1 => "ProofNld1",
            Self::CodeNpkgV3 => "CodeNpkgV3",
            Self::EquivEdge => "EquivEdge",
            Self::HamtInternal => "HamtInternal",
            Self::HamtLeaf => "HamtLeaf",
            Self::WorldRoot => "WorldRoot",
        }
    }
}

/// Compute the domain-separated BLAKE3 identity of an `NMD1` node kind + payload.
#[must_use]
pub fn world_node_identity(kind: WorldNodeKind, payload: &[u8]) -> Blake3Hex32 {
    let mut h = blake3::Hasher::new();
    h.update(WORLD_NODE_DOMAIN);
    h.update(&[kind.tag()]);
    h.update(&(payload.len() as u64).to_le_bytes());
    h.update(payload);
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

/// Encode an `NMD1` canonical length-prefixed binary node envelope.
pub fn encode_nmd1_node(kind: WorldNodeKind, payload: &[u8]) -> Result<Vec<u8>, StoreError> {
    let total_len = NMD1_HEADER_LEN.saturating_add(payload.len());
    if total_len > MAX_WORLD_NODE_BYTES {
        return Err(StoreError::BlobTooLarge {
            actual: total_len,
            max: MAX_WORLD_NODE_BYTES,
        });
    }
    let payload_len_u32 = u32::try_from(payload.len()).map_err(|_| StoreError::BlobTooLarge {
        actual: payload.len(),
        max: MAX_WORLD_NODE_BYTES,
    })?;
    let mut out = Vec::with_capacity(total_len);
    out.extend_from_slice(&NMD1_MAGIC);
    out.push(kind.tag());
    out.extend_from_slice(&payload_len_u32.to_le_bytes());
    out.extend_from_slice(payload);
    Ok(out)
}

/// Decode any `NMD1` binary node envelope fail-closed, verifying magic, kind tag, length, and EOF.
pub fn decode_nmd1_any(bytes: &[u8]) -> Result<(WorldNodeKind, &[u8]), StoreError> {
    if bytes.len() > MAX_WORLD_NODE_BYTES {
        return Err(StoreError::BlobTooLarge {
            actual: bytes.len(),
            max: MAX_WORLD_NODE_BYTES,
        });
    }
    if bytes.len() < NMD1_HEADER_LEN {
        return Err(world_err(
            E_MERKLE_WORLD_TRUNCATED,
            format!("NMD1 envelope shorter than {NMD1_HEADER_LEN} bytes"),
        ));
    }
    if bytes[..8] != NMD1_MAGIC {
        return Err(world_err(E_MERKLE_WORLD_MAGIC, "invalid NMD1 magic prefix"));
    }
    let kind = WorldNodeKind::from_tag(bytes[8]).ok_or_else(|| {
        world_err(
            E_MERKLE_WORLD_KIND,
            format!("unknown NMD1 node kind tag 0x{:02x}", bytes[8]),
        )
    })?;
    let mut len_arr = [0u8; 4];
    len_arr.copy_from_slice(&bytes[9..13]);
    let payload_len = u32::from_le_bytes(len_arr) as usize;
    let expected_total = NMD1_HEADER_LEN.saturating_add(payload_len);
    if bytes.len() < expected_total {
        return Err(world_err(
            E_MERKLE_WORLD_TRUNCATED,
            format!(
                "NMD1 {} truncated: need {expected_total} bytes, got {}",
                kind.as_str(),
                bytes.len()
            ),
        ));
    }
    if bytes.len() > expected_total {
        return Err(world_err(
            E_MERKLE_WORLD_TRAILING_BYTES,
            format!(
                "NMD1 {} has {} trailing bytes",
                kind.as_str(),
                bytes.len().saturating_sub(expected_total)
            ),
        ));
    }
    Ok((kind, &bytes[NMD1_HEADER_LEN..expected_total]))
}

/// Decode an `NMD1` node envelope requiring an exact [`WorldNodeKind`].
pub fn decode_nmd1_node(bytes: &[u8], expected_kind: WorldNodeKind) -> Result<&[u8], StoreError> {
    let (kind, payload) = decode_nmd1_any(bytes)?;
    if kind != expected_kind {
        return Err(world_err(
            E_MERKLE_WORLD_KIND,
            format!(
                "expected NMD1 kind {}, decoded {}",
                expected_kind.as_str(),
                kind.as_str()
            ),
        ));
    }
    Ok(payload)
}

// ---------------------------------------------------------------------------
// Minimal zero-alloc binary cursor helpers (shared by all NMD1 codecs)
// ---------------------------------------------------------------------------

struct WireReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    const fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], StoreError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| world_err(E_MERKLE_WORLD_TRUNCATED, "wire cursor overflow"))?;
        if end > self.buf.len() {
            return Err(world_err(
                E_MERKLE_WORLD_TRUNCATED,
                format!(
                    "need {n} bytes at offset {}, only {} remain",
                    self.pos,
                    self.buf.len().saturating_sub(self.pos)
                ),
            ));
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, StoreError> {
        Ok(self.take(1)?[0])
    }

    fn read_u16(&mut self) -> Result<u16, StoreError> {
        let mut arr = [0u8; 2];
        arr.copy_from_slice(self.take(2)?);
        Ok(u16::from_le_bytes(arr))
    }

    fn read_u32(&mut self) -> Result<u32, StoreError> {
        let mut arr = [0u8; 4];
        arr.copy_from_slice(self.take(4)?);
        Ok(u32::from_le_bytes(arr))
    }

    fn read_u64(&mut self) -> Result<u64, StoreError> {
        let mut arr = [0u8; 8];
        arr.copy_from_slice(self.take(8)?);
        Ok(u64::from_le_bytes(arr))
    }

    fn read_digest(&mut self) -> Result<Blake3Hex32, StoreError> {
        let mut arr = [0u8; 32];
        arr.copy_from_slice(self.take(32)?);
        Ok(Blake3Hex32::from_bytes(arr))
    }

    fn read_opt_digest(&mut self) -> Result<Option<Blake3Hex32>, StoreError> {
        match self.read_u8()? {
            0 => Ok(None),
            1 => Ok(Some(self.read_digest()?)),
            other => Err(world_err(
                E_MERKLE_WORLD_KIND,
                format!("invalid option discriminant 0x{other:02x}"),
            )),
        }
    }

    fn read_len_prefixed_str(&mut self, max_len: usize) -> Result<String, StoreError> {
        let len = self.read_u32()? as usize;
        if len > max_len {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_CANDIDATE,
                format!("string length {len} exceeds cap {max_len}"),
            ));
        }
        let raw = self.take(len)?;
        let s = core::str::from_utf8(raw)
            .map_err(|e| world_err(E_MERKLE_WORLD_INVALID_CANDIDATE, format!("utf8: {e}")))?;
        Ok(s.to_string())
    }

    fn ensure_eof(&self) -> Result<(), StoreError> {
        if self.pos != self.buf.len() {
            return Err(world_err(
                E_MERKLE_WORLD_TRAILING_BYTES,
                format!(
                    "decoded payload has {} trailing bytes",
                    self.buf.len().saturating_sub(self.pos)
                ),
            ));
        }
        Ok(())
    }
}

fn write_opt_digest(out: &mut Vec<u8>, opt: Option<&Blake3Hex32>) {
    match opt {
        None => out.push(0u8),
        Some(digest) => {
            out.push(1u8);
            out.extend_from_slice(digest.as_bytes());
        }
    }
}

fn store_nmd1_blob<S: SlotStoragePort>(
    storage: &mut S,
    kind: WorldNodeKind,
    payload: &[u8],
) -> Result<Blake3Hex32, StoreError> {
    let wire = encode_nmd1_node(kind, payload)?;
    let digest = Blake3Hex32::of_bytes(&wire);
    storage.put_blob_verified(&digest, &wire)?;
    Ok(digest)
}

fn fetch_verified_blob<S: SlotStoragePort>(
    storage: &S,
    digest: &Blake3Hex32,
    label: &str,
) -> Result<Vec<u8>, StoreError> {
    let bytes = storage.get_blob(digest)?.ok_or_else(|| {
        world_err(
            E_MERKLE_WORLD_BLOB_NOT_FOUND,
            format!("{label} blob `{}` not found in storage", digest.to_hex()),
        )
    })?;
    verify_blob_digest(digest, &bytes)?;
    Ok(bytes)
}

// ---------------------------------------------------------------------------
// Tier 1: Persistent 16-way Merkle-HAMT (`MerkleHamtIndex`)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum HamtNode {
    Leaf {
        key: Blake3Hex32,
        val: Blake3Hex32,
    },
    Internal {
        bitmap: u16,
        children: Vec<Blake3Hex32>,
    },
}

fn nibble_at(key: &Blake3Hex32, depth: usize) -> u8 {
    let byte = key.as_bytes()[depth / 2];
    if depth.is_multiple_of(2) {
        (byte >> 4) & 0x0f
    } else {
        byte & 0x0f
    }
}

fn child_index_for_nibble(bitmap: u16, nibble: u8) -> Option<usize> {
    let bit = 1u16 << u32::from(nibble);
    if (bitmap & bit) == 0 {
        return None;
    }
    let below_mask = bit.wrapping_sub(1);
    Some((bitmap & below_mask).count_ones() as usize)
}

fn insert_slot_index(bitmap: u16, nibble: u8) -> usize {
    let bit = 1u16 << u32::from(nibble);
    let below_mask = bit.wrapping_sub(1);
    (bitmap & below_mask).count_ones() as usize
}

fn store_hamt_node<S: SlotStoragePort>(
    storage: &mut S,
    node: &HamtNode,
) -> Result<Blake3Hex32, StoreError> {
    match node {
        HamtNode::Leaf { key, val } => {
            let mut payload = Vec::with_capacity(64);
            payload.extend_from_slice(key.as_bytes());
            payload.extend_from_slice(val.as_bytes());
            store_nmd1_blob(storage, WorldNodeKind::HamtLeaf, &payload)
        }
        HamtNode::Internal { bitmap, children } => {
            if *bitmap == 0 || (bitmap.count_ones() as usize) != children.len() {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_BITMAP,
                    "HAMT internal bitmap disagrees with child count",
                ));
            }
            let mut payload = Vec::with_capacity(2usize.saturating_add(children.len() * 32));
            payload.extend_from_slice(&bitmap.to_le_bytes());
            for child in children {
                payload.extend_from_slice(child.as_bytes());
            }
            store_nmd1_blob(storage, WorldNodeKind::HamtInternal, &payload)
        }
    }
}

fn load_hamt_node<S: SlotStoragePort>(
    storage: &S,
    digest: &Blake3Hex32,
) -> Result<HamtNode, StoreError> {
    let raw = fetch_verified_blob(storage, digest, "HAMT node")?;
    let (kind, payload) = decode_nmd1_any(&raw)?;
    let mut rd = WireReader::new(payload);
    match kind {
        WorldNodeKind::HamtLeaf => {
            let key = rd.read_digest()?;
            let val = rd.read_digest()?;
            rd.ensure_eof()?;
            Ok(HamtNode::Leaf { key, val })
        }
        WorldNodeKind::HamtInternal => {
            let bitmap = rd.read_u16()?;
            if bitmap == 0 {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_BITMAP,
                    "empty HAMT internal node is forbidden",
                ));
            }
            let count = bitmap.count_ones() as usize;
            let mut children = Vec::with_capacity(count);
            for _ in 0..count {
                children.push(rd.read_digest()?);
            }
            rd.ensure_eof()?;
            Ok(HamtNode::Internal { bitmap, children })
        }
        other => Err(world_err(
            E_MERKLE_WORLD_KIND,
            format!("expected HAMT node, got {}", other.as_str()),
        )),
    }
}

fn hamt_insert_at<S: SlotStoragePort>(
    storage: &mut S,
    node_opt: Option<&Blake3Hex32>,
    key: &Blake3Hex32,
    val: &Blake3Hex32,
    depth: usize,
) -> Result<Blake3Hex32, StoreError> {
    let Some(node_hash) = node_opt else {
        return store_hamt_node(
            storage,
            &HamtNode::Leaf {
                key: key.clone(),
                val: val.clone(),
            },
        );
    };
    if depth >= MAX_HAMT_DEPTH {
        return Err(world_err(
            E_MERKLE_WORLD_MAX_DEPTH,
            format!("HAMT insert exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
        ));
    }

    match load_hamt_node(storage, node_hash)? {
        HamtNode::Leaf {
            key: existing_key,
            val: existing_val,
        } => {
            if &existing_key == key {
                if &existing_val == val {
                    return Ok(node_hash.clone());
                }
                return store_hamt_node(
                    storage,
                    &HamtNode::Leaf {
                        key: key.clone(),
                        val: val.clone(),
                    },
                );
            }
            let existing_nib = nibble_at(&existing_key, depth);
            let new_nib = nibble_at(key, depth);
            if existing_nib == new_nib {
                let sub =
                    hamt_insert_at(storage, Some(node_hash), key, val, depth.saturating_add(1))?;
                let bitmap = 1u16 << u32::from(existing_nib);
                return store_hamt_node(
                    storage,
                    &HamtNode::Internal {
                        bitmap,
                        children: vec![sub],
                    },
                );
            }
            let new_leaf = store_hamt_node(
                storage,
                &HamtNode::Leaf {
                    key: key.clone(),
                    val: val.clone(),
                },
            )?;
            let bitmap = (1u16 << u32::from(existing_nib)) | (1u16 << u32::from(new_nib));
            let children = if existing_nib < new_nib {
                vec![node_hash.clone(), new_leaf]
            } else {
                vec![new_leaf, node_hash.clone()]
            };
            store_hamt_node(storage, &HamtNode::Internal { bitmap, children })
        }
        HamtNode::Internal {
            mut bitmap,
            mut children,
        } => {
            let nib = nibble_at(key, depth);
            let bit = 1u16 << u32::from(nib);
            if let Some(idx) = child_index_for_nibble(bitmap, nib) {
                let updated = hamt_insert_at(
                    storage,
                    Some(&children[idx]),
                    key,
                    val,
                    depth.saturating_add(1),
                )?;
                if updated == children[idx] {
                    return Ok(node_hash.clone());
                }
                children[idx] = updated;
            } else {
                let new_leaf = store_hamt_node(
                    storage,
                    &HamtNode::Leaf {
                        key: key.clone(),
                        val: val.clone(),
                    },
                )?;
                let idx = insert_slot_index(bitmap, nib);
                bitmap |= bit;
                children.insert(idx, new_leaf);
            }
            store_hamt_node(storage, &HamtNode::Internal { bitmap, children })
        }
    }
}

fn collapse_or_store_internal<S: SlotStoragePort>(
    storage: &mut S,
    bitmap: u16,
    mut children: Vec<Blake3Hex32>,
) -> Result<Option<Blake3Hex32>, StoreError> {
    if children.is_empty() {
        return Ok(None);
    }
    if children.len() == 1 {
        if let HamtNode::Leaf { key: _, val: _ } = load_hamt_node(storage, &children[0])? {
            return Ok(Some(children.remove(0)));
        }
    }
    Ok(Some(store_hamt_node(
        storage,
        &HamtNode::Internal { bitmap, children },
    )?))
}

fn hamt_remove_at<S: SlotStoragePort>(
    storage: &mut S,
    node_hash: &Blake3Hex32,
    key: &Blake3Hex32,
    depth: usize,
) -> Result<Option<Blake3Hex32>, StoreError> {
    if depth > MAX_HAMT_DEPTH {
        return Err(world_err(
            E_MERKLE_WORLD_MAX_DEPTH,
            format!("HAMT remove exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
        ));
    }
    match load_hamt_node(storage, node_hash)? {
        HamtNode::Leaf {
            key: existing_key,
            val: _,
        } => {
            if &existing_key == key {
                Ok(None)
            } else {
                Ok(Some(node_hash.clone()))
            }
        }
        HamtNode::Internal {
            mut bitmap,
            mut children,
        } => {
            if depth >= MAX_HAMT_DEPTH {
                return Err(world_err(
                    E_MERKLE_WORLD_MAX_DEPTH,
                    format!("HAMT internal node at MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
                ));
            }
            let nib = nibble_at(key, depth);
            let Some(idx) = child_index_for_nibble(bitmap, nib) else {
                return Ok(Some(node_hash.clone()));
            };
            let prev_child = children[idx].clone();
            match hamt_remove_at(storage, &prev_child, key, depth.saturating_add(1))? {
                Some(next_child) if next_child == prev_child => Ok(Some(node_hash.clone())),
                Some(next_child) => {
                    children[idx] = next_child;
                    collapse_or_store_internal(storage, bitmap, children)
                }
                None => {
                    let bit = 1u16 << u32::from(nib);
                    bitmap &= !bit;
                    children.remove(idx);
                    collapse_or_store_internal(storage, bitmap, children)
                }
            }
        }
    }
}

/// Insert `(key, val)` into the persistent 16-way Merkle-HAMT stored in `storage`.
pub fn hamt_insert<S: SlotStoragePort>(
    storage: &mut S,
    root: Option<&Blake3Hex32>,
    key: &Blake3Hex32,
    val: &Blake3Hex32,
) -> Result<Blake3Hex32, StoreError> {
    hamt_insert_at(storage, root, key, val, 0)
}

/// Look up `key` in the persistent 16-way Merkle-HAMT in O(depth <= 16) CAS reads.
pub fn hamt_get<S: SlotStoragePort>(
    storage: &S,
    root: Option<&Blake3Hex32>,
    key: &Blake3Hex32,
) -> Result<Option<Blake3Hex32>, StoreError> {
    let Some(mut cur) = root.cloned() else {
        return Ok(None);
    };
    for depth in 0..=MAX_HAMT_DEPTH {
        match load_hamt_node(storage, &cur)? {
            HamtNode::Leaf {
                key: leaf_key,
                val: leaf_val,
            } => {
                return Ok((&leaf_key == key).then_some(leaf_val));
            }
            HamtNode::Internal { bitmap, children } => {
                if depth >= MAX_HAMT_DEPTH {
                    return Err(world_err(
                        E_MERKLE_WORLD_MAX_DEPTH,
                        format!("HAMT get exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
                    ));
                }
                let nib = nibble_at(key, depth);
                let Some(idx) = child_index_for_nibble(bitmap, nib) else {
                    return Ok(None);
                };
                cur = children[idx].clone();
            }
        }
    }
    Err(world_err(
        E_MERKLE_WORLD_MAX_DEPTH,
        format!("HAMT get exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
    ))
}

/// Remove `key` from the persistent 16-way Merkle-HAMT, collapsing single-leaf internal nodes
/// to preserve canonical history-independent Merkle roots.
pub fn hamt_remove<S: SlotStoragePort>(
    storage: &mut S,
    root: Option<&Blake3Hex32>,
    key: &Blake3Hex32,
) -> Result<Option<Blake3Hex32>, StoreError> {
    let Some(root_hash) = root else {
        return Ok(None);
    };
    hamt_remove_at(storage, root_hash, key, 0)
}

fn mark_reachable_digest(
    out: &mut BTreeSet<Blake3Hex32>,
    digest: Blake3Hex32,
) -> Result<bool, StoreError> {
    if out.contains(&digest) {
        return Ok(false);
    }
    if out.len() >= MAX_HAMT_REACHABLE_BLOBS {
        return Err(StoreError::CapacityExceeded {
            kind: "hamt_reachable_blobs",
            max: MAX_HAMT_REACHABLE_BLOBS,
        });
    }
    out.insert(digest);
    Ok(true)
}

/// Pure Merkle mark-and-sweep reachability traversal over a HAMT root (zero directory scans!).
///
/// Marks every reachable HAMT node blob AND every leaf value digest in `out`.
pub fn hamt_collect_reachable<S: SlotStoragePort>(
    storage: &S,
    root: &Blake3Hex32,
    out: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), StoreError> {
    let mut stack: Vec<(Blake3Hex32, usize)> = vec![(root.clone(), 0)];
    while let Some((cur, depth)) = stack.pop() {
        if depth > MAX_HAMT_DEPTH {
            return Err(world_err(
                E_MERKLE_WORLD_MAX_DEPTH,
                format!("HAMT reachable walk exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
            ));
        }
        if !mark_reachable_digest(out, cur.clone())? {
            continue;
        }
        match load_hamt_node(storage, &cur)? {
            HamtNode::Leaf { key: _, val } => {
                let _ = mark_reachable_digest(out, val)?;
            }
            HamtNode::Internal {
                bitmap: _,
                children,
            } => {
                for child in children.into_iter().rev() {
                    stack.push((child, depth.saturating_add(1)));
                }
            }
        }
    }
    Ok(())
}

/// Persistent 16-way Merkle-HAMT handle wrapping an optional CAS root hash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleHamtIndex {
    root: Option<Blake3Hex32>,
}

impl MerkleHamtIndex {
    /// Construct an empty HAMT handle.
    #[must_use]
    pub const fn empty() -> Self {
        Self { root: None }
    }

    /// Construct a HAMT handle pointing at an existing root digest.
    #[must_use]
    pub const fn from_root(root: Option<Blake3Hex32>) -> Self {
        Self { root }
    }

    /// Current HAMT root digest (if non-empty).
    #[must_use]
    pub const fn root(&self) -> Option<&Blake3Hex32> {
        self.root.as_ref()
    }

    /// Insert `(key, val)`, updating this handle's root digest.
    pub fn insert<S: SlotStoragePort>(
        &mut self,
        storage: &mut S,
        key: &Blake3Hex32,
        val: &Blake3Hex32,
    ) -> Result<Blake3Hex32, StoreError> {
        let next = hamt_insert(storage, self.root.as_ref(), key, val)?;
        self.root = Some(next.clone());
        Ok(next)
    }

    /// Lookup `key` in O(depth <= 16).
    pub fn get<S: SlotStoragePort>(
        &self,
        storage: &S,
        key: &Blake3Hex32,
    ) -> Result<Option<Blake3Hex32>, StoreError> {
        hamt_get(storage, self.root.as_ref(), key)
    }

    /// Remove `key`, updating this handle's root digest.
    pub fn remove<S: SlotStoragePort>(
        &mut self,
        storage: &mut S,
        key: &Blake3Hex32,
    ) -> Result<Option<Blake3Hex32>, StoreError> {
        let next = hamt_remove(storage, self.root.as_ref(), key)?;
        self.root = next.clone();
        Ok(next)
    }

    /// Collect all reachable CAS blob digests under this HAMT root.
    pub fn collect_reachable<S: SlotStoragePort>(
        &self,
        storage: &S,
        out: &mut BTreeSet<Blake3Hex32>,
    ) -> Result<(), StoreError> {
        if let Some(root) = &self.root {
            hamt_collect_reachable(storage, root, out)?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Tier 1: Sealed MVCC `WorldRootSnapshot`
// ---------------------------------------------------------------------------

/// Unvalidated input parameters for [`commit_world_root`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldRootCommitInput {
    pub generation: u64,
    pub parent_world_root: Option<Blake3Hex32>,
    pub spec_subgraph_root: Option<Blake3Hex32>,
    pub pareto_egraph_root: Option<Blake3Hex32>,
    pub equiv_edges_root: Option<Blake3Hex32>,
    pub vein_promotions_blob: Option<Blake3Hex32>,
}

impl WorldRootCommitInput {
    /// Construct a genesis (generation `1`, no parent) world commit input.
    #[must_use]
    pub const fn genesis(
        spec_subgraph_root: Option<Blake3Hex32>,
        pareto_egraph_root: Option<Blake3Hex32>,
        equiv_edges_root: Option<Blake3Hex32>,
        vein_promotions_blob: Option<Blake3Hex32>,
    ) -> Self {
        Self {
            generation: 1,
            parent_world_root: None,
            spec_subgraph_root,
            pareto_egraph_root,
            equiv_edges_root,
            vein_promotions_blob,
        }
    }

    /// Construct the next monotonic generation input anchored to `parent`.
    pub fn next_from(
        parent: &WorldRootSnapshot,
        spec_subgraph_root: Option<Blake3Hex32>,
        pareto_egraph_root: Option<Blake3Hex32>,
        equiv_edges_root: Option<Blake3Hex32>,
        vein_promotions_blob: Option<Blake3Hex32>,
    ) -> Result<Self, StoreError> {
        let generation = parent.generation.checked_add(1).ok_or_else(|| {
            world_err(
                E_MERKLE_WORLD_INVALID_GENERATION,
                "MVCC world generation overflow",
            )
        })?;
        Ok(Self {
            generation,
            parent_world_root: Some(parent.world_root_blake3.clone()),
            spec_subgraph_root,
            pareto_egraph_root,
            equiv_edges_root,
            vein_promotions_blob,
        })
    }
}

/// Sealed MVCC witness binding a single 32-byte `world_root_blake3` over all world trees.
///
/// Constructible ONLY via [`commit_world_root`] or [`load_world_root`].
/// Private fields prevent external forgery (`ZERO` `pub fn new()`, `ZERO` `Default`,
/// `ZERO` `Deserialize`).
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::WorldRootSnapshot;
///
/// fn forge(root: Blake3Hex32) -> WorldRootSnapshot {
///     WorldRootSnapshot {
///         world_root_blake3: root,
///         generation: 1,
///         parent_world_root: None,
///         spec_subgraph_root: None,
///         pareto_egraph_root: None,
///         equiv_edges_root: None,
///         vein_promotions_blob: None,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldRootSnapshot {
    world_root_blake3: Blake3Hex32,
    generation: u64,
    parent_world_root: Option<Blake3Hex32>,
    spec_subgraph_root: Option<Blake3Hex32>,
    pareto_egraph_root: Option<Blake3Hex32>,
    equiv_edges_root: Option<Blake3Hex32>,
    vein_promotions_blob: Option<Blake3Hex32>,
}

impl WorldRootSnapshot {
    #[must_use]
    pub const fn world_root_blake3(&self) -> &Blake3Hex32 {
        &self.world_root_blake3
    }

    #[must_use]
    pub const fn generation(&self) -> u64 {
        self.generation
    }

    #[must_use]
    pub const fn parent_world_root(&self) -> Option<&Blake3Hex32> {
        self.parent_world_root.as_ref()
    }

    #[must_use]
    pub const fn spec_subgraph_root(&self) -> Option<&Blake3Hex32> {
        self.spec_subgraph_root.as_ref()
    }

    #[must_use]
    pub const fn pareto_egraph_root(&self) -> Option<&Blake3Hex32> {
        self.pareto_egraph_root.as_ref()
    }

    #[must_use]
    pub const fn equiv_edges_root(&self) -> Option<&Blake3Hex32> {
        self.equiv_edges_root.as_ref()
    }

    #[must_use]
    pub const fn vein_promotions_blob(&self) -> Option<&Blake3Hex32> {
        self.vein_promotions_blob.as_ref()
    }

    /// Domain-separated `WORLD_NODE_DOMAIN` identity over this snapshot's canonical payload.
    #[must_use]
    pub fn node_identity_blake3(&self) -> Blake3Hex32 {
        let payload = encode_world_root_payload(
            self.generation,
            self.parent_world_root.as_ref(),
            self.spec_subgraph_root.as_ref(),
            self.pareto_egraph_root.as_ref(),
            self.equiv_edges_root.as_ref(),
            self.vein_promotions_blob.as_ref(),
        );
        world_node_identity(WorldNodeKind::WorldRoot, &payload)
    }
}

fn encode_world_root_payload(
    generation: u64,
    parent_world_root: Option<&Blake3Hex32>,
    spec_subgraph_root: Option<&Blake3Hex32>,
    pareto_egraph_root: Option<&Blake3Hex32>,
    equiv_edges_root: Option<&Blake3Hex32>,
    vein_promotions_blob: Option<&Blake3Hex32>,
) -> Vec<u8> {
    let mut payload = Vec::with_capacity(8 + 5 * 33);
    payload.extend_from_slice(&generation.to_le_bytes());
    write_opt_digest(&mut payload, parent_world_root);
    write_opt_digest(&mut payload, spec_subgraph_root);
    write_opt_digest(&mut payload, pareto_egraph_root);
    write_opt_digest(&mut payload, equiv_edges_root);
    write_opt_digest(&mut payload, vein_promotions_blob);
    payload
}

fn verify_blob_exists<S: SlotStoragePort>(
    storage: &S,
    digest: &Blake3Hex32,
    label: &str,
) -> Result<(), StoreError> {
    let _ = fetch_verified_blob(storage, digest, label)?;
    Ok(())
}

/// Commit a new MVCC [`WorldRootSnapshot`] into `storage`, enforcing monotonic generation
/// and verifying every referenced subtree root exists in CAS fail-closed.
pub fn commit_world_root<S: SlotStoragePort>(
    storage: &mut S,
    input: WorldRootCommitInput,
) -> Result<WorldRootSnapshot, StoreError> {
    let WorldRootCommitInput {
        generation,
        parent_world_root,
        spec_subgraph_root,
        pareto_egraph_root,
        equiv_edges_root,
        vein_promotions_blob,
    } = input;

    match &parent_world_root {
        None => {
            if generation != 1 {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_GENERATION,
                    format!("genesis world root requires generation 1, got {generation}"),
                ));
            }
        }
        Some(parent_hash) => {
            let parent = load_world_root(storage, parent_hash)?;
            let expected_gen = parent.generation.checked_add(1).ok_or_else(|| {
                world_err(
                    E_MERKLE_WORLD_INVALID_GENERATION,
                    "parent generation overflow",
                )
            })?;
            if generation != expected_gen {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_GENERATION,
                    format!("expected monotonic generation {expected_gen}, got {generation}"),
                ));
            }
        }
    }

    if let Some(ref root) = spec_subgraph_root {
        let _ = load_hamt_node(storage, root)?;
    }
    if let Some(ref root) = pareto_egraph_root {
        let _ = load_hamt_node(storage, root)?;
    }
    if let Some(ref root) = equiv_edges_root {
        let _ = load_hamt_node(storage, root)?;
    }
    if let Some(ref blob) = vein_promotions_blob {
        verify_blob_exists(storage, blob, "vein_promotions_blob")?;
    }

    let payload = encode_world_root_payload(
        generation,
        parent_world_root.as_ref(),
        spec_subgraph_root.as_ref(),
        pareto_egraph_root.as_ref(),
        equiv_edges_root.as_ref(),
        vein_promotions_blob.as_ref(),
    );
    let world_root_blake3 = store_nmd1_blob(storage, WorldNodeKind::WorldRoot, &payload)?;

    Ok(WorldRootSnapshot {
        world_root_blake3,
        generation,
        parent_world_root,
        spec_subgraph_root,
        pareto_egraph_root,
        equiv_edges_root,
        vein_promotions_blob,
    })
}

/// Load and cryptographically verify a [`WorldRootSnapshot`] from `storage` fail-closed.
pub fn load_world_root<S: SlotStoragePort>(
    storage: &S,
    expected_root: &Blake3Hex32,
) -> Result<WorldRootSnapshot, StoreError> {
    let raw = fetch_verified_blob(storage, expected_root, "WorldRoot")?;
    let payload = decode_nmd1_node(&raw, WorldNodeKind::WorldRoot)?;
    let mut rd = WireReader::new(payload);
    let generation = rd.read_u64()?;
    let parent_world_root = rd.read_opt_digest()?;
    let spec_subgraph_root = rd.read_opt_digest()?;
    let pareto_egraph_root = rd.read_opt_digest()?;
    let equiv_edges_root = rd.read_opt_digest()?;
    let vein_promotions_blob = rd.read_opt_digest()?;
    rd.ensure_eof()?;

    if generation == 0 {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_GENERATION,
            "world root generation 0 is invalid",
        ));
    }

    Ok(WorldRootSnapshot {
        world_root_blake3: expected_root.clone(),
        generation,
        parent_world_root,
        spec_subgraph_root,
        pareto_egraph_root,
        equiv_edges_root,
        vein_promotions_blob,
    })
}

/// Collect all CAS blobs reachable from a [`WorldRootSnapshot`] (zero directory scans).
pub fn world_collect_reachable<S: SlotStoragePort>(
    storage: &S,
    world_root: &Blake3Hex32,
    out: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), StoreError> {
    let snap = load_world_root(storage, world_root)?;
    let _ = mark_reachable_digest(out, snap.world_root_blake3.clone())?;
    if let Some(ref root) = snap.spec_subgraph_root {
        hamt_collect_reachable(storage, root, out)?;
    }
    if let Some(ref root) = snap.pareto_egraph_root {
        hamt_collect_reachable(storage, root, out)?;
    }
    if let Some(ref root) = snap.equiv_edges_root {
        hamt_collect_reachable(storage, root, out)?;
    }
    if let Some(ref blob) = snap.vein_promotions_blob {
        let _ = mark_reachable_digest(out, blob.clone())?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Tier 2A: Store-Wide `NFD1` Subgraph Memoization
// ---------------------------------------------------------------------------

/// Sealed receipt proving every hash-consed subgraph of an `NFD1` [`FlatDagArena`] was stored
/// and indexed into `spec_subgraph_root`.
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::SubgraphIndexReceipt;
/// use noble_verify_ext::flat_ssa_dag::DagDigest;
///
/// fn forge(h: Blake3Hex32, d: DagDigest) -> SubgraphIndexReceipt {
///     SubgraphIndexReceipt {
///         new_hamt_root: h.clone(),
///         nfd1_blob_blake3: h.clone(),
///         spec_node_blob_blake3: h.clone(),
///         root_dag_digest: d,
///         proof_blob_blake3: h,
///         total_subgraphs: 1,
///         reused_subgraphs: 0,
///         newly_indexed_subgraphs: 1,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubgraphIndexReceipt {
    new_hamt_root: Blake3Hex32,
    nfd1_blob_blake3: Blake3Hex32,
    spec_node_blob_blake3: Blake3Hex32,
    root_dag_digest: DagDigest,
    proof_blob_blake3: Blake3Hex32,
    total_subgraphs: usize,
    reused_subgraphs: usize,
    newly_indexed_subgraphs: usize,
}

impl SubgraphIndexReceipt {
    #[must_use]
    pub const fn new_hamt_root(&self) -> &Blake3Hex32 {
        &self.new_hamt_root
    }

    #[must_use]
    pub const fn nfd1_blob_blake3(&self) -> &Blake3Hex32 {
        &self.nfd1_blob_blake3
    }

    #[must_use]
    pub const fn spec_node_blob_blake3(&self) -> &Blake3Hex32 {
        &self.spec_node_blob_blake3
    }

    #[must_use]
    pub const fn root_dag_digest(&self) -> DagDigest {
        self.root_dag_digest
    }

    #[must_use]
    pub const fn proof_blob_blake3(&self) -> &Blake3Hex32 {
        &self.proof_blob_blake3
    }

    #[must_use]
    pub const fn total_subgraphs(&self) -> usize {
        self.total_subgraphs
    }

    #[must_use]
    pub const fn reused_subgraphs(&self) -> usize {
        self.reused_subgraphs
    }

    #[must_use]
    pub const fn newly_indexed_subgraphs(&self) -> usize {
        self.newly_indexed_subgraphs
    }
}

fn push_node_children(node: &FlatDagNode, stack: &mut Vec<DagNodeId>) {
    match node {
        FlatDagNode::ExprDeBruijn(_)
        | FlatDagNode::ExprImm(_)
        | FlatDagNode::ExprVar(_)
        | FlatDagNode::ExprFieldRef { base: _, field: _ }
        | FlatDagNode::PredBool(_)
        | FlatDagNode::SwNop
        | FlatDagNode::SwSetConst { dst: _, imm: _ }
        | FlatDagNode::SwCopy { dst: _, src: _ }
        | FlatDagNode::SwBinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | FlatDagNode::SwLoad {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | FlatDagNode::SwLoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | FlatDagNode::SwStore {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | FlatDagNode::SwStoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | FlatDagNode::SwCall {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | FlatDagNode::SwCallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | FlatDagNode::SwBreakIf { cond_slot: _ }
        | FlatDagNode::SwEntryPre {
            readable_const: _,
            writable_const: _,
            readable_slices: _,
            writable_tables: _,
            arg_bounds: _,
            has_world_token: _,
        }
        | FlatDagNode::SwBuiltinCallee {
            callee_idx: _,
            arity: _,
            static_stack_bytes: _,
            builtin_kind: _,
            ssa_blake3: _,
            raw_text_blake3: _,
        } => {}
        FlatDagNode::ExprBinOp { op: _, lhs, rhs } | FlatDagNode::PredCmp { op: _, lhs, rhs } => {
            stack.push(*lhs);
            stack.push(*rhs);
        }
        FlatDagNode::ExprBitNot(child) | FlatDagNode::PredNot(child) => {
            stack.push(*child);
        }
        FlatDagNode::PredAnd(kids) | FlatDagNode::PredOr(kids) => {
            stack.extend(kids.iter().copied());
        }
        FlatDagNode::RefinedTypeRoot { base_prim: _, pred } => {
            stack.push(*pred);
        }
        FlatDagNode::SwIfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            stack.push(*then_body);
            stack.push(*else_body);
        }
        FlatDagNode::SwForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => {
            stack.push(*body);
        }
        FlatDagNode::SwPair { first, second } => {
            stack.push(*first);
            stack.push(*second);
        }
        FlatDagNode::SwCallee {
            callee_idx: _,
            depth: _,
            arity: _,
            static_stack_bytes: _,
            ssa_blake3: _,
            raw_text_blake3: _,
            entry_pre,
        }
        | FlatDagNode::SwImport {
            callee_idx: _,
            depth: _,
            arity: _,
            static_stack_bytes: _,
            import_id: _,
            entry_pre,
        } => {
            stack.push(*entry_pre);
        }
        FlatDagNode::StoreWorldProgRoot {
            arity: _,
            num_slots: _,
            frame_bytes: _,
            ret_slot: _,
            body,
            entry_pre,
            callees,
            sw_callees,
            sw_imports,
        } => {
            stack.push(*body);
            stack.push(*entry_pre);
            stack.extend(callees.iter().copied());
            stack.extend(sw_callees.iter().copied());
            stack.extend(sw_imports.iter().copied());
        }
    }
}

fn collect_arena_digests(arena: &FlatDagArena) -> Result<Vec<DagDigest>, StoreError> {
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    let mut stack: Vec<DagNodeId> = vec![arena.root()];
    let mut ordered_ids: Vec<DagNodeId> = Vec::with_capacity(arena.node_count());

    while let Some(id) = stack.pop() {
        if !visited.insert(id.index()) {
            continue;
        }
        let node = arena.node(id).ok_or_else(|| {
            world_err(
                E_MERKLE_WORLD_TRUNCATED,
                format!("FlatDagArena missing node id {}", id.index()),
            )
        })?;
        ordered_ids.push(id);
        push_node_children(node, &mut stack);
    }

    ordered_ids.sort_by_key(|id| id.index());
    let mut digests = Vec::with_capacity(ordered_ids.len());
    for id in ordered_ids {
        let digest = arena.digest_of(id).ok_or_else(|| {
            world_err(
                E_MERKLE_WORLD_TRUNCATED,
                format!("FlatDagArena missing digest for node {}", id.index()),
            )
        })?;
        digests.push(digest);
    }
    Ok(digests)
}

/// Walk every hash-consed node in `arena`, store the canonical `NFD1` wire blob and its
/// `WorldNodeKind::SpecNfd1` descriptor in CAS, and memoize every subgraph `DagDigest ->
/// proof_blob` in the `spec_subgraph_root` HAMT.
pub fn index_flat_dag_subgraphs<S: SlotStoragePort>(
    storage: &mut S,
    hamt_root: Option<&Blake3Hex32>,
    arena: &FlatDagArena,
    proof_blob: &Blake3Hex32,
) -> Result<SubgraphIndexReceipt, StoreError> {
    let stored = put_flat_dag(storage, arena)?;
    let nfd1_blob_blake3 = stored.wire_blob_blake3().clone();
    let root_dag_digest = stored.root_digest();

    let mut spec_payload = Vec::with_capacity(96);
    spec_payload.extend_from_slice(root_dag_digest.as_bytes());
    spec_payload.extend_from_slice(nfd1_blob_blake3.as_bytes());
    spec_payload.extend_from_slice(proof_blob.as_bytes());
    let spec_node_blob_blake3 = store_nmd1_blob(storage, WorldNodeKind::SpecNfd1, &spec_payload)?;

    let subgraph_digests = collect_arena_digests(arena)?;
    let total_subgraphs = subgraph_digests.len();
    let mut cur_root: Option<Blake3Hex32> = hamt_root.cloned();
    let mut reused_subgraphs = 0usize;
    let mut newly_indexed_subgraphs = 0usize;

    for dag_digest in subgraph_digests {
        let key = Blake3Hex32::from_bytes(*dag_digest.as_bytes());
        if hamt_get(storage, cur_root.as_ref(), &key)?.is_some() {
            reused_subgraphs = reused_subgraphs.saturating_add(1);
        } else {
            let next = hamt_insert(storage, cur_root.as_ref(), &key, proof_blob)?;
            cur_root = Some(next);
            newly_indexed_subgraphs = newly_indexed_subgraphs.saturating_add(1);
        }
    }

    let new_hamt_root = cur_root.ok_or_else(|| {
        world_err(
            E_MERKLE_WORLD_TRUNCATED,
            "FlatDagArena contained zero indexable subgraphs",
        )
    })?;

    Ok(SubgraphIndexReceipt {
        new_hamt_root,
        nfd1_blob_blake3,
        spec_node_blob_blake3,
        root_dag_digest,
        proof_blob_blake3: proof_blob.clone(),
        total_subgraphs,
        reused_subgraphs,
        newly_indexed_subgraphs,
    })
}

/// O(1) lookup of a memoized proof blob digest for a hash-consed `NFD1` subgraph [`DagDigest`].
pub fn lookup_subgraph_proof<S: SlotStoragePort>(
    storage: &S,
    hamt_root: Option<&Blake3Hex32>,
    subgraph_digest: DagDigest,
) -> Result<Option<Blake3Hex32>, StoreError> {
    let key = Blake3Hex32::from_bytes(*subgraph_digest.as_bytes());
    hamt_get(storage, hamt_root, &key)
}

// ---------------------------------------------------------------------------
// Tier 2B: Proof-Carrying E-Graph & Materialized Pareto Views
// ---------------------------------------------------------------------------

/// Unvalidated candidate fields passed to [`ParetoCandidate::validated`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoCandidateInput {
    pub spec_id: Blake3Hex32,
    pub isa_tag: String,
    pub npkg_blob_blake3: Blake3Hex32,
    pub proof_blob_blake3: Blake3Hex32,
    pub step_bound: u64,
    pub stack_bytes: u64,
    pub code_bytes: u64,
    pub ct_level: u8,
    pub dep_cut_mask: u64,
}

/// Validated, private-field verified implementation candidate for a `(spec_id, isa_tag)` Pareto
/// frontier (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`).
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::{ParetoCandidate, ParetoCandidateInput};
///
/// fn forge(h: Blake3Hex32) -> ParetoCandidate {
///     ParetoCandidate {
///         inner: ParetoCandidateInput {
///             spec_id: h.clone(),
///             isa_tag: String::from("x86_64_baseline"),
///             npkg_blob_blake3: h.clone(),
///             proof_blob_blake3: h,
///             step_bound: 10,
///             stack_bytes: 0,
///             code_bytes: 32,
///             ct_level: 1,
///             dep_cut_mask: 0,
///         },
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoCandidate {
    inner: ParetoCandidateInput,
}

fn validate_isa_tag(isa_tag: &str) -> Result<(), StoreError> {
    if isa_tag.is_empty() || isa_tag.len() > MAX_ISA_TAG_BYTES {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_CANDIDATE,
            format!(
                "isa_tag length {} out of 1..={MAX_ISA_TAG_BYTES}",
                isa_tag.len()
            ),
        ));
    }
    if !isa_tag
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
    {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_CANDIDATE,
            format!("isa_tag `{isa_tag}` contains forbidden characters"),
        ));
    }
    Ok(())
}

impl ParetoCandidate {
    /// Validate and construct a [`ParetoCandidate`] fail-closed.
    pub fn validated(input: ParetoCandidateInput) -> Result<Self, StoreError> {
        let ParetoCandidateInput {
            spec_id,
            isa_tag,
            npkg_blob_blake3,
            proof_blob_blake3,
            step_bound,
            stack_bytes,
            code_bytes,
            ct_level,
            dep_cut_mask,
        } = input;
        validate_isa_tag(&isa_tag)?;
        if step_bound == 0 {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_CANDIDATE,
                "step_bound must be > 0",
            ));
        }
        if code_bytes == 0 {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_CANDIDATE,
                "code_bytes must be > 0",
            ));
        }
        Ok(Self {
            inner: ParetoCandidateInput {
                spec_id,
                isa_tag,
                npkg_blob_blake3,
                proof_blob_blake3,
                step_bound,
                stack_bytes,
                code_bytes,
                ct_level,
                dep_cut_mask,
            },
        })
    }

    #[must_use]
    pub const fn spec_id(&self) -> &Blake3Hex32 {
        &self.inner.spec_id
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        &self.inner.isa_tag
    }

    #[must_use]
    pub const fn npkg_blob_blake3(&self) -> &Blake3Hex32 {
        &self.inner.npkg_blob_blake3
    }

    #[must_use]
    pub const fn proof_blob_blake3(&self) -> &Blake3Hex32 {
        &self.inner.proof_blob_blake3
    }

    #[must_use]
    pub const fn step_bound(&self) -> u64 {
        self.inner.step_bound
    }

    #[must_use]
    pub const fn stack_bytes(&self) -> u64 {
        self.inner.stack_bytes
    }

    #[must_use]
    pub const fn code_bytes(&self) -> u64 {
        self.inner.code_bytes
    }

    #[must_use]
    pub const fn ct_level(&self) -> u8 {
        self.inner.ct_level
    }

    #[must_use]
    pub const fn dep_cut_mask(&self) -> u64 {
        self.inner.dep_cut_mask
    }

    /// Strict Pareto dominance predicate: `self` dominates `other` on the same `(spec_id, isa_tag)`.
    #[must_use]
    pub fn dominates(&self, other: &Self) -> bool {
        pareto_dominates(self, other)
    }
}

/// Strict Pareto dominance relation: `a` dominates `b` on the same `(spec_id, isa_tag)` iff
/// `a` is `<=` in `(step_bound, stack_bytes, code_bytes)` and `>=` in `ct_level` with at least
/// one strict improvement.
#[must_use]
pub fn pareto_dominates(a: &ParetoCandidate, b: &ParetoCandidate) -> bool {
    if a.inner.spec_id != b.inner.spec_id || a.inner.isa_tag != b.inner.isa_tag {
        return false;
    }
    let no_worse = a.inner.step_bound <= b.inner.step_bound
        && a.inner.stack_bytes <= b.inner.stack_bytes
        && a.inner.code_bytes <= b.inner.code_bytes
        && a.inner.ct_level >= b.inner.ct_level;
    let strictly_better = a.inner.step_bound < b.inner.step_bound
        || a.inner.stack_bytes < b.inner.stack_bytes
        || a.inner.code_bytes < b.inner.code_bytes
        || a.inner.ct_level > b.inner.ct_level;
    no_worse && strictly_better
}

/// Compute the canonical domain-separated HAMT key for `(spec_id, isa_tag)`.
#[must_use]
pub fn pareto_frontier_key(spec_id: &Blake3Hex32, isa_tag: &str) -> Blake3Hex32 {
    let mut h = blake3::Hasher::new();
    h.update(PARETO_KEY_DOMAIN);
    h.update(spec_id.as_bytes());
    h.update(&(isa_tag.len() as u64).to_le_bytes());
    h.update(isa_tag.as_bytes());
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

fn check_pareto_frontier_cap(len: usize) -> Result<(), StoreError> {
    if len > MAX_PARETO_FRONTIER_ENTRIES {
        return Err(StoreError::CapacityExceeded {
            kind: "pareto_frontier",
            max: MAX_PARETO_FRONTIER_ENTRIES,
        });
    }
    Ok(())
}

fn encode_pareto_frontier(
    spec_id: &Blake3Hex32,
    isa_tag: &str,
    candidates: &[ParetoCandidate],
) -> Result<Vec<u8>, StoreError> {
    check_pareto_frontier_cap(candidates.len())?;
    let isa_bytes = isa_tag.as_bytes();
    let isa_len = u32::try_from(isa_bytes.len()).map_err(|_| {
        world_err(
            E_MERKLE_WORLD_INVALID_CANDIDATE,
            "isa_tag length exceeds u32",
        )
    })?;
    let count = u32::try_from(candidates.len()).map_err(|_| StoreError::CapacityExceeded {
        kind: "pareto_frontier",
        max: MAX_PARETO_FRONTIER_ENTRIES,
    })?;

    let mut payload = Vec::with_capacity(
        32usize
            .saturating_add(4)
            .saturating_add(isa_bytes.len())
            .saturating_add(4)
            .saturating_add(candidates.len().saturating_mul(97)),
    );
    payload.extend_from_slice(spec_id.as_bytes());
    payload.extend_from_slice(&isa_len.to_le_bytes());
    payload.extend_from_slice(isa_bytes);
    payload.extend_from_slice(&count.to_le_bytes());
    for cand in candidates {
        let ParetoCandidateInput {
            spec_id: c_spec,
            isa_tag: c_isa,
            npkg_blob_blake3,
            proof_blob_blake3,
            step_bound,
            stack_bytes,
            code_bytes,
            ct_level,
            dep_cut_mask,
        } = &cand.inner;
        if c_spec != spec_id || c_isa != isa_tag {
            return Err(world_err(
                E_MERKLE_WORLD_KEY_MISMATCH,
                "frontier candidate spec_id/isa_tag mismatch",
            ));
        }
        payload.extend_from_slice(npkg_blob_blake3.as_bytes());
        payload.extend_from_slice(proof_blob_blake3.as_bytes());
        payload.extend_from_slice(&step_bound.to_le_bytes());
        payload.extend_from_slice(&stack_bytes.to_le_bytes());
        payload.extend_from_slice(&code_bytes.to_le_bytes());
        payload.push(*ct_level);
        payload.extend_from_slice(&dep_cut_mask.to_le_bytes());
    }
    Ok(payload)
}

fn decode_pareto_frontier(
    raw: &[u8],
    expected_spec_id: &Blake3Hex32,
    expected_isa_tag: &str,
) -> Result<Vec<ParetoCandidate>, StoreError> {
    let payload = decode_nmd1_node(raw, WorldNodeKind::CodeNpkgV3)?;
    let mut rd = WireReader::new(payload);
    let spec_id = rd.read_digest()?;
    let isa_tag = rd.read_len_prefixed_str(MAX_ISA_TAG_BYTES)?;
    validate_isa_tag(&isa_tag)?;
    if &spec_id != expected_spec_id || isa_tag != expected_isa_tag {
        return Err(world_err(
            E_MERKLE_WORLD_KEY_MISMATCH,
            format!(
                "frontier header ({}, {}) disagrees with lookup ({}, {})",
                spec_id.to_hex(),
                isa_tag,
                expected_spec_id.to_hex(),
                expected_isa_tag
            ),
        ));
    }
    let count = rd.read_u32()? as usize;
    check_pareto_frontier_cap(count)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let npkg_blob_blake3 = rd.read_digest()?;
        let proof_blob_blake3 = rd.read_digest()?;
        let step_bound = rd.read_u64()?;
        let stack_bytes = rd.read_u64()?;
        let code_bytes = rd.read_u64()?;
        let ct_level = rd.read_u8()?;
        let dep_cut_mask = rd.read_u64()?;
        out.push(ParetoCandidate::validated(ParetoCandidateInput {
            spec_id: spec_id.clone(),
            isa_tag: isa_tag.clone(),
            npkg_blob_blake3,
            proof_blob_blake3,
            step_bound,
            stack_bytes,
            code_bytes,
            ct_level,
            dep_cut_mask,
        })?);
    }
    rd.ensure_eof()?;
    Ok(out)
}

fn sort_pareto_frontier_canonical(candidates: &mut [ParetoCandidate]) {
    candidates.sort_by(|a, b| {
        (
            a.inner.step_bound,
            a.inner.code_bytes,
            a.inner.stack_bytes,
            Reverse(a.inner.ct_level),
            &a.inner.npkg_blob_blake3,
            &a.inner.proof_blob_blake3,
            a.inner.dep_cut_mask,
        )
            .cmp(&(
                b.inner.step_bound,
                b.inner.code_bytes,
                b.inner.stack_bytes,
                Reverse(b.inner.ct_level),
                &b.inner.npkg_blob_blake3,
                &b.inner.proof_blob_blake3,
                b.inner.dep_cut_mask,
            ))
    });
}

/// Sealed receipt proving a [`ParetoCandidate`] was evaluated against the non-dominated
/// frontier and persisted into `pareto_egraph_root`.
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::ParetoCandidateReceipt;
///
/// fn forge(h: Blake3Hex32) -> ParetoCandidateReceipt {
///     ParetoCandidateReceipt {
///         new_pareto_root: h.clone(),
///         frontier_key: h.clone(),
///         frontier_blob_blake3: h.clone(),
///         admitted_to_frontier: true,
///         evicted_dominated_count: 0,
///         frontier_len: 1,
///         candidate_npkg_blake3: h,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoCandidateReceipt {
    new_pareto_root: Blake3Hex32,
    frontier_key: Blake3Hex32,
    frontier_blob_blake3: Blake3Hex32,
    admitted_to_frontier: bool,
    evicted_dominated_count: usize,
    frontier_len: usize,
    candidate_npkg_blake3: Blake3Hex32,
}

impl ParetoCandidateReceipt {
    #[must_use]
    pub const fn new_pareto_root(&self) -> &Blake3Hex32 {
        &self.new_pareto_root
    }

    #[must_use]
    pub const fn frontier_key(&self) -> &Blake3Hex32 {
        &self.frontier_key
    }

    #[must_use]
    pub const fn frontier_blob_blake3(&self) -> &Blake3Hex32 {
        &self.frontier_blob_blake3
    }

    #[must_use]
    pub const fn admitted_to_frontier(&self) -> bool {
        self.admitted_to_frontier
    }

    #[must_use]
    pub const fn evicted_dominated_count(&self) -> usize {
        self.evicted_dominated_count
    }

    #[must_use]
    pub const fn frontier_len(&self) -> usize {
        self.frontier_len
    }

    #[must_use]
    pub const fn candidate_npkg_blake3(&self) -> &Blake3Hex32 {
        &self.candidate_npkg_blake3
    }
}

/// Insert `candidate` into the materialized Pareto frontier for `(spec_id, isa_tag)`, pruning
/// any strictly dominated incumbents and updating `pareto_egraph_root`.
pub fn insert_pareto_candidate<S: SlotStoragePort>(
    storage: &mut S,
    pareto_root: Option<&Blake3Hex32>,
    candidate: ParetoCandidate,
) -> Result<ParetoCandidateReceipt, StoreError> {
    let frontier_key = pareto_frontier_key(&candidate.inner.spec_id, &candidate.inner.isa_tag);
    let candidate_npkg_blake3 = candidate.inner.npkg_blob_blake3.clone();

    let existing_blob_opt = hamt_get(storage, pareto_root, &frontier_key)?;
    let mut frontier = match &existing_blob_opt {
        None => Vec::new(),
        Some(blob_hash) => {
            let raw = fetch_verified_blob(storage, blob_hash, "Pareto frontier")?;
            decode_pareto_frontier(&raw, &candidate.inner.spec_id, &candidate.inner.isa_tag)?
        }
    };

    let dominated_or_dup = frontier
        .iter()
        .any(|inc| inc == &candidate || pareto_dominates(inc, &candidate));
    if dominated_or_dup {
        let unchanged_root = pareto_root.cloned().ok_or_else(|| {
            world_err(
                E_MERKLE_WORLD_BLOB_NOT_FOUND,
                "dominated candidate cannot occur on empty pareto root",
            )
        })?;
        let unchanged_blob = existing_blob_opt.ok_or_else(|| {
            world_err(
                E_MERKLE_WORLD_BLOB_NOT_FOUND,
                "dominated candidate missing incumbent frontier blob",
            )
        })?;
        return Ok(ParetoCandidateReceipt {
            new_pareto_root: unchanged_root,
            frontier_key,
            frontier_blob_blake3: unchanged_blob,
            admitted_to_frontier: false,
            evicted_dominated_count: 0,
            frontier_len: frontier.len(),
            candidate_npkg_blake3,
        });
    }

    let before_len = frontier.len();
    frontier.retain(|inc| !pareto_dominates(&candidate, inc));
    let evicted_dominated_count = before_len.saturating_sub(frontier.len());
    if frontier.len() >= MAX_PARETO_FRONTIER_ENTRIES {
        return Err(StoreError::CapacityExceeded {
            kind: "pareto_frontier",
            max: MAX_PARETO_FRONTIER_ENTRIES,
        });
    }
    let spec_id = candidate.inner.spec_id.clone();
    let isa_tag = candidate.inner.isa_tag.clone();
    frontier.push(candidate);
    sort_pareto_frontier_canonical(&mut frontier);

    let payload = encode_pareto_frontier(&spec_id, &isa_tag, &frontier)?;
    let frontier_blob_blake3 = store_nmd1_blob(storage, WorldNodeKind::CodeNpkgV3, &payload)?;
    let new_pareto_root = hamt_insert(storage, pareto_root, &frontier_key, &frontier_blob_blake3)?;

    Ok(ParetoCandidateReceipt {
        new_pareto_root,
        frontier_key,
        frontier_blob_blake3,
        admitted_to_frontier: true,
        evicted_dominated_count,
        frontier_len: frontier.len(),
        candidate_npkg_blake3,
    })
}

/// O(1) HAMT lookup returning the minimum-`step_bound` (tie-break `code_bytes`, `stack_bytes`,
/// higher `ct_level`) verified candidate satisfying `stack_bytes <= max_stack_bytes` and
/// `ct_level >= min_ct_level`.
pub fn resolve_pareto_optimal<S: SlotStoragePort>(
    storage: &S,
    pareto_root: Option<&Blake3Hex32>,
    spec_id: &Blake3Hex32,
    isa_tag: &str,
    max_stack_bytes: u64,
    min_ct_level: u8,
) -> Result<Option<ParetoCandidate>, StoreError> {
    validate_isa_tag(isa_tag)?;
    let key = pareto_frontier_key(spec_id, isa_tag);
    let Some(blob_hash) = hamt_get(storage, pareto_root, &key)? else {
        return Ok(None);
    };
    let raw = fetch_verified_blob(storage, &blob_hash, "Pareto frontier")?;
    let frontier = decode_pareto_frontier(&raw, spec_id, isa_tag)?;
    let best = frontier
        .into_iter()
        .filter(|c| c.inner.stack_bytes <= max_stack_bytes && c.inner.ct_level >= min_ct_level)
        .min_by(|a, b| {
            (
                a.inner.step_bound,
                a.inner.code_bytes,
                a.inner.stack_bytes,
                Reverse(a.inner.ct_level),
            )
                .cmp(&(
                    b.inner.step_bound,
                    b.inner.code_bytes,
                    b.inner.stack_bytes,
                    Reverse(b.inner.ct_level),
                ))
        });
    Ok(best)
}

/// Stateful handle for materialized proof-carrying Pareto views backed by a CAS HAMT root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoFrontierTable {
    root: Option<Blake3Hex32>,
}

impl ParetoFrontierTable {
    #[must_use]
    pub const fn empty() -> Self {
        Self { root: None }
    }

    #[must_use]
    pub const fn from_root(root: Option<Blake3Hex32>) -> Self {
        Self { root }
    }

    #[must_use]
    pub const fn root(&self) -> Option<&Blake3Hex32> {
        self.root.as_ref()
    }

    pub fn insert_candidate<S: SlotStoragePort>(
        &mut self,
        storage: &mut S,
        candidate: ParetoCandidate,
    ) -> Result<ParetoCandidateReceipt, StoreError> {
        let receipt = insert_pareto_candidate(storage, self.root.as_ref(), candidate)?;
        self.root = Some(receipt.new_pareto_root.clone());
        Ok(receipt)
    }

    pub fn resolve_optimal<S: SlotStoragePort>(
        &self,
        storage: &S,
        spec_id: &Blake3Hex32,
        isa_tag: &str,
        max_stack_bytes: u64,
        min_ct_level: u8,
    ) -> Result<Option<ParetoCandidate>, StoreError> {
        resolve_pareto_optimal(
            storage,
            self.root.as_ref(),
            spec_id,
            isa_tag,
            max_stack_bytes,
            min_ct_level,
        )
    }
}

// ---------------------------------------------------------------------------
// Tier 2C: Proof-Carrying Equivalence Edges & Dependency Early-Cutoff
// ---------------------------------------------------------------------------

/// Compute the symmetric canonical HAMT key for an equivalence edge `{lhs_spec, rhs_spec}`.
#[must_use]
pub fn equiv_edge_key(lhs_spec: &Blake3Hex32, rhs_spec: &Blake3Hex32) -> Blake3Hex32 {
    let (lo, hi) = if lhs_spec <= rhs_spec {
        (lhs_spec, rhs_spec)
    } else {
        (rhs_spec, lhs_spec)
    };
    let mut h = blake3::Hasher::new();
    h.update(EQUIV_EDGE_KEY_DOMAIN);
    h.update(lo.as_bytes());
    h.update(hi.as_bytes());
    Blake3Hex32::from_bytes(*h.finalize().as_bytes())
}

/// Pure early-cutoff predicate formalizing `W1|_{D(f)} = W2|_{D(f)} => f(W1) = f(W2)`.
///
/// Returns `true` iff none of the changed dependency bits intersect `node_dep_cut_mask`,
/// permitting zero-reproof reuse of the cached proof/artifact.
#[must_use]
pub const fn check_dep_cut_unaffected(changed_dep_mask: u64, node_dep_cut_mask: u64) -> bool {
    (changed_dep_mask & node_dep_cut_mask) == 0
}

/// Decoded proof-carrying E-graph equivalence edge (`lhs_spec == rhs_spec`).
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::EquivEdgeRecord;
///
/// fn forge(h: Blake3Hex32) -> EquivEdgeRecord {
///     EquivEdgeRecord {
///         lhs_spec: h.clone(),
///         rhs_spec: h.clone(),
///         proof_blob: h.clone(),
///         dep_cut_mask: 0,
///         edge_blob_blake3: h,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivEdgeRecord {
    lhs_spec: Blake3Hex32,
    rhs_spec: Blake3Hex32,
    proof_blob: Blake3Hex32,
    dep_cut_mask: u64,
    edge_blob_blake3: Blake3Hex32,
}

impl EquivEdgeRecord {
    #[must_use]
    pub const fn lhs_spec(&self) -> &Blake3Hex32 {
        &self.lhs_spec
    }

    #[must_use]
    pub const fn rhs_spec(&self) -> &Blake3Hex32 {
        &self.rhs_spec
    }

    #[must_use]
    pub const fn proof_blob(&self) -> &Blake3Hex32 {
        &self.proof_blob
    }

    #[must_use]
    pub const fn dep_cut_mask(&self) -> u64 {
        self.dep_cut_mask
    }

    #[must_use]
    pub const fn edge_blob_blake3(&self) -> &Blake3Hex32 {
        &self.edge_blob_blake3
    }
}

/// Sealed receipt proving an E-graph equivalence edge was persisted in `equiv_edges_root`.
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::EquivEdgeReceipt;
///
/// fn forge(h: Blake3Hex32) -> EquivEdgeReceipt {
///     EquivEdgeReceipt {
///         new_equiv_root: h.clone(),
///         edge_key: h.clone(),
///         edge_blob_blake3: h.clone(),
///         lhs_spec: h.clone(),
///         rhs_spec: h.clone(),
///         proof_blob: h,
///         dep_cut_mask: 0,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivEdgeReceipt {
    new_equiv_root: Blake3Hex32,
    edge_key: Blake3Hex32,
    edge_blob_blake3: Blake3Hex32,
    lhs_spec: Blake3Hex32,
    rhs_spec: Blake3Hex32,
    proof_blob: Blake3Hex32,
    dep_cut_mask: u64,
}

impl EquivEdgeReceipt {
    #[must_use]
    pub const fn new_equiv_root(&self) -> &Blake3Hex32 {
        &self.new_equiv_root
    }

    #[must_use]
    pub const fn edge_key(&self) -> &Blake3Hex32 {
        &self.edge_key
    }

    #[must_use]
    pub const fn edge_blob_blake3(&self) -> &Blake3Hex32 {
        &self.edge_blob_blake3
    }

    #[must_use]
    pub const fn lhs_spec(&self) -> &Blake3Hex32 {
        &self.lhs_spec
    }

    #[must_use]
    pub const fn rhs_spec(&self) -> &Blake3Hex32 {
        &self.rhs_spec
    }

    #[must_use]
    pub const fn proof_blob(&self) -> &Blake3Hex32 {
        &self.proof_blob
    }

    #[must_use]
    pub const fn dep_cut_mask(&self) -> u64 {
        self.dep_cut_mask
    }
}

/// Record a proof-carrying E-graph equivalence edge `(lhs_spec == rhs_spec)` in CAS and update
/// `equiv_edges_root`.
pub fn record_equiv_edge<S: SlotStoragePort>(
    storage: &mut S,
    equiv_root: Option<&Blake3Hex32>,
    lhs_spec: &Blake3Hex32,
    rhs_spec: &Blake3Hex32,
    proof_blob: &Blake3Hex32,
    dep_cut_mask: u64,
) -> Result<EquivEdgeReceipt, StoreError> {
    let (canon_lhs, canon_rhs) = if lhs_spec <= rhs_spec {
        (lhs_spec.clone(), rhs_spec.clone())
    } else {
        (rhs_spec.clone(), lhs_spec.clone())
    };
    let mut payload = Vec::with_capacity(104);
    payload.extend_from_slice(canon_lhs.as_bytes());
    payload.extend_from_slice(canon_rhs.as_bytes());
    payload.extend_from_slice(proof_blob.as_bytes());
    payload.extend_from_slice(&dep_cut_mask.to_le_bytes());

    let edge_blob_blake3 = store_nmd1_blob(storage, WorldNodeKind::EquivEdge, &payload)?;
    let edge_key = equiv_edge_key(&canon_lhs, &canon_rhs);
    let new_equiv_root = hamt_insert(storage, equiv_root, &edge_key, &edge_blob_blake3)?;

    Ok(EquivEdgeReceipt {
        new_equiv_root,
        edge_key,
        edge_blob_blake3,
        lhs_spec: canon_lhs,
        rhs_spec: canon_rhs,
        proof_blob: proof_blob.clone(),
        dep_cut_mask,
    })
}

/// O(1) lookup of a verified E-graph equivalence edge between `lhs_spec` and `rhs_spec`.
pub fn lookup_equiv_edge<S: SlotStoragePort>(
    storage: &S,
    equiv_root: Option<&Blake3Hex32>,
    lhs_spec: &Blake3Hex32,
    rhs_spec: &Blake3Hex32,
) -> Result<Option<EquivEdgeRecord>, StoreError> {
    let (canon_lhs, canon_rhs) = if lhs_spec <= rhs_spec {
        (lhs_spec, rhs_spec)
    } else {
        (rhs_spec, lhs_spec)
    };
    let key = equiv_edge_key(canon_lhs, canon_rhs);
    let Some(edge_blob_blake3) = hamt_get(storage, equiv_root, &key)? else {
        return Ok(None);
    };
    let raw = fetch_verified_blob(storage, &edge_blob_blake3, "EquivEdge")?;
    let payload = decode_nmd1_node(&raw, WorldNodeKind::EquivEdge)?;
    let mut rd = WireReader::new(payload);
    let dec_lhs = rd.read_digest()?;
    let dec_rhs = rd.read_digest()?;
    let proof_blob = rd.read_digest()?;
    let dep_cut_mask = rd.read_u64()?;
    rd.ensure_eof()?;

    if &dec_lhs != canon_lhs || &dec_rhs != canon_rhs {
        return Err(world_err(
            E_MERKLE_WORLD_KEY_MISMATCH,
            "EquivEdge endpoints disagree with lookup key",
        ));
    }
    Ok(Some(EquivEdgeRecord {
        lhs_spec: dec_lhs,
        rhs_spec: dec_rhs,
        proof_blob,
        dep_cut_mask,
        edge_blob_blake3,
    }))
}

// ---------------------------------------------------------------------------
// Tier 3: Merkle Subtree Set-Reconciliation
// ---------------------------------------------------------------------------

/// Minimal set-reconciliation plan computed by [`diff_hamt_roots`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleDiffPlan {
    pub missing_blobs: Vec<Blake3Hex32>,
    pub nodes_visited: usize,
    pub subtrees_skipped: usize,
}

fn enqueue_if_missing_locally<L: SlotStoragePort>(
    local: &L,
    digest: &Blake3Hex32,
    seen: &mut BTreeSet<Blake3Hex32>,
    out: &mut Vec<Blake3Hex32>,
) -> Result<(), StoreError> {
    if local.get_blob(digest)?.is_none() && seen.insert(digest.clone()) {
        out.push(digest.clone());
    }
    Ok(())
}

fn diff_hamt_step<L: SlotStoragePort, R: SlotStoragePort>(
    local_storage: &L,
    local_node: Option<&Blake3Hex32>,
    remote_storage: &R,
    remote_node: &Blake3Hex32,
    depth: usize,
    seen_missing: &mut BTreeSet<Blake3Hex32>,
    missing_blobs: &mut Vec<Blake3Hex32>,
    nodes_visited: &mut usize,
    subtrees_skipped: &mut usize,
) -> Result<(), StoreError> {
    if depth > MAX_HAMT_DEPTH {
        return Err(world_err(
            E_MERKLE_WORLD_MAX_DEPTH,
            format!("HAMT diff exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
        ));
    }
    if local_node == Some(remote_node) {
        *subtrees_skipped = subtrees_skipped.saturating_add(1);
        return Ok(());
    }
    *nodes_visited = nodes_visited.saturating_add(1);

    let remote_decoded = load_hamt_node(remote_storage, remote_node)?;
    enqueue_if_missing_locally(local_storage, remote_node, seen_missing, missing_blobs)?;

    match remote_decoded {
        HamtNode::Leaf { key: _, val } => {
            if remote_storage.get_blob(&val)?.is_some() {
                enqueue_if_missing_locally(local_storage, &val, seen_missing, missing_blobs)?;
            }
        }
        HamtNode::Internal {
            bitmap: r_bm,
            children: r_children,
        } => {
            let local_internal = match local_node {
                Some(l_hash) => match local_storage.get_blob(l_hash)? {
                    Some(_) => match load_hamt_node(local_storage, l_hash)? {
                        HamtNode::Internal { bitmap, children } => Some((bitmap, children)),
                        HamtNode::Leaf { key: _, val: _ } => None,
                    },
                    None => None,
                },
                None => None,
            };

            let mut r_idx = 0usize;
            for nib in 0u8..16u8 {
                let bit = 1u16 << u32::from(nib);
                if (r_bm & bit) == 0 {
                    continue;
                }
                let r_child = &r_children[r_idx];
                r_idx = r_idx.saturating_add(1);
                let l_child = local_internal.as_ref().and_then(|(l_bm, l_kids)| {
                    child_index_for_nibble(*l_bm, nib).map(|idx| &l_kids[idx])
                });
                diff_hamt_step(
                    local_storage,
                    l_child,
                    remote_storage,
                    r_child,
                    depth.saturating_add(1),
                    seen_missing,
                    missing_blobs,
                    nodes_visited,
                    subtrees_skipped,
                )?;
            }
        }
    }
    Ok(())
}

/// Compute the minimal Merkle subtree diff between `local_root` and `remote_root`.
///
/// Descends ONLY differing HAMT subtrees (`local_child != remote_child`), skipping all identical
/// subtrees in O(1) without reading their children.
pub fn diff_hamt_roots<L: SlotStoragePort, R: SlotStoragePort>(
    local_storage: &L,
    local_root: Option<&Blake3Hex32>,
    remote_storage: &R,
    remote_root: Option<&Blake3Hex32>,
) -> Result<MerkleDiffPlan, StoreError> {
    let Some(r_root) = remote_root else {
        return Ok(MerkleDiffPlan {
            missing_blobs: Vec::new(),
            nodes_visited: 0,
            subtrees_skipped: 0,
        });
    };
    let mut seen_missing = BTreeSet::new();
    let mut missing_blobs = Vec::new();
    let mut nodes_visited = 0usize;
    let mut subtrees_skipped = 0usize;
    diff_hamt_step(
        local_storage,
        local_root,
        remote_storage,
        r_root,
        0,
        &mut seen_missing,
        &mut missing_blobs,
        &mut nodes_visited,
        &mut subtrees_skipped,
    )?;
    Ok(MerkleDiffPlan {
        missing_blobs,
        nodes_visited,
        subtrees_skipped,
    })
}

/// Sealed receipt proving a peer world root was reconciled by transferring ONLY missing blobs
/// and verifying every blob's BLAKE3 digest via [`SlotStoragePort::put_blob_verified`].
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::ReconcileReceipt;
///
/// fn forge(h: Blake3Hex32) -> ReconcileReceipt {
///     ReconcileReceipt {
///         blobs_transferred: 0,
///         bytes_transferred: 0,
///         nodes_visited: 0,
///         subtrees_skipped: 1,
///         new_world_root: h,
///         new_generation: 1,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReconcileReceipt {
    blobs_transferred: usize,
    bytes_transferred: usize,
    nodes_visited: usize,
    subtrees_skipped: usize,
    new_world_root: Blake3Hex32,
    new_generation: u64,
}

impl ReconcileReceipt {
    #[must_use]
    pub const fn blobs_transferred(&self) -> usize {
        self.blobs_transferred
    }

    #[must_use]
    pub const fn bytes_transferred(&self) -> usize {
        self.bytes_transferred
    }

    #[must_use]
    pub const fn nodes_visited(&self) -> usize {
        self.nodes_visited
    }

    #[must_use]
    pub const fn subtrees_skipped(&self) -> usize {
        self.subtrees_skipped
    }

    #[must_use]
    pub const fn new_world_root(&self) -> &Blake3Hex32 {
        &self.new_world_root
    }

    #[must_use]
    pub const fn new_generation(&self) -> u64 {
        self.new_generation
    }
}

/// Reconcile `local` up to `remote_root` from `remote`, transferring ONLY missing blobs and
/// verifying every blob fail-closed via [`SlotStoragePort::put_blob_verified`].
pub fn reconcile_world_from_peer<L: SlotStoragePort, R: SlotStoragePort>(
    local: &mut L,
    local_root: Option<&Blake3Hex32>,
    remote: &R,
    remote_root: &Blake3Hex32,
) -> Result<ReconcileReceipt, StoreError> {
    let remote_snap = load_world_root(remote, remote_root)?;

    if local_root == Some(remote_root) && local.get_blob(remote_root)?.is_some() {
        let verified_local = load_world_root(local, remote_root)?;
        return Ok(ReconcileReceipt {
            blobs_transferred: 0,
            bytes_transferred: 0,
            nodes_visited: 0,
            subtrees_skipped: 1,
            new_world_root: verified_local.world_root_blake3,
            new_generation: verified_local.generation,
        });
    }

    let local_snap = match local_root {
        Some(lr) => Some(load_world_root(local, lr)?),
        None => None,
    };

    let mut seen = BTreeSet::new();
    let mut transfer_order = Vec::new();
    let mut nodes_visited = 0usize;
    let mut subtrees_skipped = 0usize;

    let tree_pairs = [
        (
            local_snap
                .as_ref()
                .and_then(|s| s.spec_subgraph_root.as_ref()),
            remote_snap.spec_subgraph_root.as_ref(),
        ),
        (
            local_snap
                .as_ref()
                .and_then(|s| s.pareto_egraph_root.as_ref()),
            remote_snap.pareto_egraph_root.as_ref(),
        ),
        (
            local_snap
                .as_ref()
                .and_then(|s| s.equiv_edges_root.as_ref()),
            remote_snap.equiv_edges_root.as_ref(),
        ),
    ];

    for (l_tree, r_tree) in tree_pairs {
        let plan = diff_hamt_roots(local, l_tree, remote, r_tree)?;
        nodes_visited = nodes_visited.saturating_add(plan.nodes_visited);
        subtrees_skipped = subtrees_skipped.saturating_add(plan.subtrees_skipped);
        for digest in plan.missing_blobs {
            if seen.insert(digest.clone()) {
                transfer_order.push(digest);
            }
        }
    }

    if let Some(ref vein_blob) = remote_snap.vein_promotions_blob {
        enqueue_if_missing_locally(local, vein_blob, &mut seen, &mut transfer_order)?;
    }

    enqueue_if_missing_locally(local, remote_root, &mut seen, &mut transfer_order)?;

    let mut blobs_transferred = 0usize;
    let mut bytes_transferred = 0usize;
    for digest in &transfer_order {
        let raw = fetch_verified_blob(remote, digest, "reconcile peer")?;
        local.put_blob_verified(digest, &raw)?;
        blobs_transferred = blobs_transferred.saturating_add(1);
        bytes_transferred = bytes_transferred.saturating_add(raw.len());
    }

    let verified_after = load_world_root(local, remote_root)?;
    Ok(ReconcileReceipt {
        blobs_transferred,
        bytes_transferred,
        nodes_visited,
        subtrees_skipped,
        new_world_root: verified_after.world_root_blake3,
        new_generation: verified_after.generation,
    })
}
