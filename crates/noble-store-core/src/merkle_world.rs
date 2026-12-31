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

use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3Admitted, NpkgV3IntegrityAdmitted, NpkgV3ProofEntry,
    NpkgV3SpecVerifiedView, NpkgV3StructuralView,
};
use noble_verify_core::store_linked::StoreCasNode;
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

/// Maximum MVCC parent-chain ancestry steps traversed during reconciliation.
pub const MAX_MVCC_ANCESTRY_STEPS: usize = 1024;

/// Canonical 8-byte `.npkg` v3 executable container magic prefix (Gate 21).
pub const NPKG_V3_MAGIC: [u8; 8] = *b"NPKG\x03\x00\x00\x00";

/// Maximum valid constant-time security level (`0..=2`) for Pareto candidates.
pub const MAX_PARETO_CT_LEVEL: u8 = 2;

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
/// Fail-closed error code: Byzantine peer attempted MVCC generation downgrade or equal-gen swap.
pub const E_MERKLE_WORLD_MVCC_DOWNGRADE: &str = "E_MERKLE_WORLD_MVCC_DOWNGRADE";
/// Fail-closed error code: remote world root does not descend from the local MVCC world root.
pub const E_MERKLE_WORLD_MVCC_DIVERGED: &str = "E_MERKLE_WORLD_MVCC_DIVERGED";
/// Fail-closed error code: HAMT diff/traversal or ancestry walk exceeded hard bound.
pub const E_MERKLE_WORLD_LIMIT_EXCEEDED: &str = "E_MERKLE_WORLD_LIMIT_EXCEEDED";
/// Fail-closed error code: non-canonical, empty, unsorted, duplicate, or dominated Pareto blob.
pub const E_MERKLE_WORLD_CORRUPT_PARETO: &str = "E_MERKLE_WORLD_CORRUPT_PARETO";
/// Fail-closed error code: conflicting equivalence edge already recorded for a spec pair.
pub const E_MERKLE_WORLD_EQUIV_CONFLICT: &str = "E_MERKLE_WORLD_EQUIV_CONFLICT";
/// Fail-closed error code: HAMT leaf key disagrees with its nibble path or forms a diamond DAG.
pub const E_MERKLE_WORLD_INVALID_PATH: &str = "E_MERKLE_WORLD_INVALID_PATH";
/// Fail-closed error code: referenced executable artifact blob lacks valid `.npkg` v3 structure.
pub const E_MERKLE_WORLD_INVALID_NPKG: &str = "E_MERKLE_WORLD_INVALID_NPKG";
/// Fail-closed error code: `.npkg` v3 bytes disagree with the supplied [`NpkgV3Admitted`] or
/// [`StoreCasNode`] witness or stored proof table.
pub const E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH: &str = "E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH";
/// Fail-closed error code: candidate lacks proof-carrying [`NpkgV3Admitted`] provenance.
pub const E_MERKLE_WORLD_UNADMITTED_CANDIDATE: &str = "E_MERKLE_WORLD_UNADMITTED_CANDIDATE";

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

fn check_no_duplicate_children(children: &[Blake3Hex32]) -> Result<(), StoreError> {
    for (i, child) in children.iter().enumerate() {
        for other in &children[i.saturating_add(1)..] {
            if child == other {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_BITMAP,
                    "HAMT internal node contains duplicate child digest",
                ));
            }
        }
    }
    Ok(())
}

fn validate_leaf_path_prefix(key: &Blake3Hex32, path_nibbles: &[u8]) -> Result<(), StoreError> {
    for (depth, &expected_nib) in path_nibbles.iter().enumerate() {
        let actual_nib = nibble_at(key, depth);
        if actual_nib != expected_nib {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_PATH,
                format!(
                    "HAMT leaf key `{}` nibble 0x{actual_nib:x} at depth {depth} disagrees with path nibble 0x{expected_nib:x}",
                    key.to_hex()
                ),
            ));
        }
    }
    Ok(())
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
            check_no_duplicate_children(children)?;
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
            check_no_duplicate_children(&children)?;
            Ok(HamtNode::Internal { bitmap, children })
        }
        WorldNodeKind::SpecNfd1
        | WorldNodeKind::ProofNld1
        | WorldNodeKind::CodeNpkgV3
        | WorldNodeKind::EquivEdge
        | WorldNodeKind::WorldRoot => Err(world_err(
            E_MERKLE_WORLD_KIND,
            format!("expected HAMT node, got {}", kind.as_str()),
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
    if depth > MAX_HAMT_DEPTH {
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
            if depth >= MAX_HAMT_DEPTH {
                return Err(world_err(
                    E_MERKLE_WORLD_MAX_DEPTH,
                    format!("HAMT insert collision at MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
                ));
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
            if depth >= MAX_HAMT_DEPTH {
                return Err(world_err(
                    E_MERKLE_WORLD_MAX_DEPTH,
                    format!("HAMT internal node at MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
                ));
            }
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
    let mut path = [0u8; MAX_HAMT_DEPTH];
    for depth in 0..=MAX_HAMT_DEPTH {
        match load_hamt_node(storage, &cur)? {
            HamtNode::Leaf {
                key: leaf_key,
                val: leaf_val,
            } => {
                validate_leaf_path_prefix(&leaf_key, &path[..depth])?;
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
                path[depth] = nib;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WorldHamtDomain {
    SpecSubgraph,
    ParetoEgraph,
    EquivEdges,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TransitivePayloadKind {
    Nfd1Blob,
    NpkgV3Blob,
    ProofBlob,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct TransitivePayloadRef {
    digest: Blake3Hex32,
    kind: TransitivePayloadKind,
}

fn validate_transitive_payload_bytes(
    kind: TransitivePayloadKind,
    bytes: &[u8],
    digest: &Blake3Hex32,
) -> Result<(), StoreError> {
    match kind {
        TransitivePayloadKind::Nfd1Blob => {
            if bytes.is_empty() {
                return Err(world_err(
                    E_MERKLE_WORLD_TRUNCATED,
                    format!("NFD1 blob `{}` is empty", digest.to_hex()),
                ));
            }
            Ok(())
        }
        TransitivePayloadKind::NpkgV3Blob => {
            if !bytes.starts_with(&NPKG_V3_MAGIC) {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_NPKG,
                    format!(
                        "referenced npkg blob `{}` missing NPKG v3 magic prefix",
                        digest.to_hex()
                    ),
                ));
            }
            let _ = verify_npkg_v3_structural_bytes(bytes).map_err(|e| {
                world_err(
                    E_MERKLE_WORLD_INVALID_NPKG,
                    format!(
                        "referenced npkg blob `{}` failed Verus structural .npkg v3 check: {e}",
                        digest.to_hex()
                    ),
                )
            })?;
            Ok(())
        }
        TransitivePayloadKind::ProofBlob => {
            if bytes.is_empty() {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_CANDIDATE,
                    format!("referenced proof blob `{}` is empty", digest.to_hex()),
                ));
            }
            Ok(())
        }
    }
}

fn verify_transitive_payload_in_storage<S: SlotStoragePort>(
    storage: &S,
    payload_ref: &TransitivePayloadRef,
) -> Result<(), StoreError> {
    let label = match payload_ref.kind {
        TransitivePayloadKind::Nfd1Blob => "NFD1 arena",
        TransitivePayloadKind::NpkgV3Blob => "Pareto npkg v3",
        TransitivePayloadKind::ProofBlob => "proof",
    };
    let bytes = fetch_verified_blob(storage, &payload_ref.digest, label)?;
    validate_transitive_payload_bytes(payload_ref.kind, &bytes, &payload_ref.digest)
}

fn decode_spec_nfd1_blob(
    raw: &[u8],
) -> Result<(Blake3Hex32, Blake3Hex32, Blake3Hex32), StoreError> {
    let payload = decode_nmd1_node(raw, WorldNodeKind::SpecNfd1)?;
    let mut rd = WireReader::new(payload);
    let root_dag_digest = rd.read_digest()?;
    let nfd1_blob_blake3 = rd.read_digest()?;
    let proof_blob_blake3 = rd.read_digest()?;
    rd.ensure_eof()?;
    Ok((root_dag_digest, nfd1_blob_blake3, proof_blob_blake3))
}

fn decode_equiv_edge_for_key(
    raw: &[u8],
    expected_key: &Blake3Hex32,
    edge_blob_blake3: Blake3Hex32,
) -> Result<EquivEdgeRecord, StoreError> {
    let payload = decode_nmd1_node(raw, WorldNodeKind::EquivEdge)?;
    let mut rd = WireReader::new(payload);
    let dec_lhs = rd.read_digest()?;
    let dec_rhs = rd.read_digest()?;
    let proof_blob = rd.read_digest()?;
    let dep_cut_mask = rd.read_u64()?;
    rd.ensure_eof()?;
    if dec_lhs >= dec_rhs {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_CANDIDATE,
            "EquivEdge endpoints must be strictly ordered (lhs < rhs, no self-loops)",
        ));
    }
    if &equiv_edge_key(&dec_lhs, &dec_rhs) != expected_key {
        return Err(world_err(
            E_MERKLE_WORLD_KEY_MISMATCH,
            "EquivEdge endpoints disagree with HAMT leaf key",
        ));
    }
    Ok(EquivEdgeRecord {
        lhs_spec: dec_lhs,
        rhs_spec: dec_rhs,
        proof_blob,
        dep_cut_mask,
        edge_blob_blake3,
    })
}

fn extract_spec_subgraph_payloads(
    leaf_val_bytes: &[u8],
) -> Result<Vec<TransitivePayloadRef>, StoreError> {
    let (_root_dag, nfd1_blob, proof_blob) = decode_spec_nfd1_blob(leaf_val_bytes)?;
    Ok(vec![
        TransitivePayloadRef {
            digest: nfd1_blob,
            kind: TransitivePayloadKind::Nfd1Blob,
        },
        TransitivePayloadRef {
            digest: proof_blob,
            kind: TransitivePayloadKind::ProofBlob,
        },
    ])
}

fn extract_equiv_edge_payloads(
    leaf_key: &Blake3Hex32,
    leaf_val_digest: &Blake3Hex32,
    leaf_val_bytes: &[u8],
) -> Result<Vec<TransitivePayloadRef>, StoreError> {
    let edge = decode_equiv_edge_for_key(leaf_val_bytes, leaf_key, leaf_val_digest.clone())?;
    Ok(vec![TransitivePayloadRef {
        digest: edge.proof_blob,
        kind: TransitivePayloadKind::ProofBlob,
    }])
}

fn collect_hamt_reachable_inner<S: SlotStoragePort>(
    storage: &S,
    root: &Blake3Hex32,
    domain: Option<WorldHamtDomain>,
    out: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), StoreError> {
    let mut visited_nodes: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut stack: Vec<(Blake3Hex32, [u8; MAX_HAMT_DEPTH], usize)> =
        vec![(root.clone(), [0u8; MAX_HAMT_DEPTH], 0)];
    while let Some((cur, path, depth)) = stack.pop() {
        if depth > MAX_HAMT_DEPTH {
            return Err(world_err(
                E_MERKLE_WORLD_MAX_DEPTH,
                format!("HAMT reachable walk exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
            ));
        }
        if !visited_nodes.insert(cur.clone()) {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_PATH,
                format!(
                    "HAMT diamond-DAG shared node `{}` across distinct paths is forbidden",
                    cur.to_hex()
                ),
            ));
        }
        let _ = mark_reachable_digest(out, cur.clone())?;
        match load_hamt_node(storage, &cur)? {
            HamtNode::Leaf { key, val } => {
                validate_leaf_path_prefix(&key, &path[..depth])?;
                let _ = mark_reachable_digest(out, val.clone())?;
                if let Some(dom) = domain {
                    let val_bytes = fetch_verified_blob(storage, &val, "HAMT leaf value")?;
                    match dom {
                        WorldHamtDomain::ParetoEgraph => {
                            let frontier = decode_pareto_frontier_for_key(&val_bytes, &key)?;
                            for cand in frontier {
                                verify_pareto_candidate_blobs_in_storage(storage, &cand)?;
                                let _ = mark_reachable_digest(out, cand.npkg_blob_blake3)?;
                                let _ = mark_reachable_digest(out, cand.proof_blob_blake3)?;
                            }
                        }
                        WorldHamtDomain::SpecSubgraph => {
                            let transitive = extract_spec_subgraph_payloads(&val_bytes)?;
                            for dep in transitive {
                                verify_transitive_payload_in_storage(storage, &dep)?;
                                let _ = mark_reachable_digest(out, dep.digest)?;
                            }
                        }
                        WorldHamtDomain::EquivEdges => {
                            let transitive = extract_equiv_edge_payloads(&key, &val, &val_bytes)?;
                            for dep in transitive {
                                verify_transitive_payload_in_storage(storage, &dep)?;
                                let _ = mark_reachable_digest(out, dep.digest)?;
                            }
                        }
                    }
                }
            }
            HamtNode::Internal { bitmap, children } => {
                if depth >= MAX_HAMT_DEPTH {
                    return Err(world_err(
                        E_MERKLE_WORLD_MAX_DEPTH,
                        format!("HAMT internal node at MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
                    ));
                }
                let mut child_idx = 0usize;
                let mut pairs: Vec<(u8, Blake3Hex32)> = Vec::with_capacity(children.len());
                for nib in 0u8..16u8 {
                    let bit = 1u16 << u32::from(nib);
                    if (bitmap & bit) != 0 {
                        pairs.push((nib, children[child_idx].clone()));
                        child_idx = child_idx.saturating_add(1);
                    }
                }
                for (nib, child) in pairs.into_iter().rev() {
                    let mut next_path = path;
                    next_path[depth] = nib;
                    stack.push((child, next_path, depth.saturating_add(1)));
                }
            }
        }
    }
    Ok(())
}

/// Pure Merkle mark-and-sweep reachability traversal over a HAMT root (zero directory scans!).
///
/// Marks every reachable HAMT node blob AND every leaf value digest in `out`.
pub fn hamt_collect_reachable<S: SlotStoragePort>(
    storage: &S,
    root: &Blake3Hex32,
    out: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), StoreError> {
    collect_hamt_reachable_inner(storage, root, None, out)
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
        if generation.checked_add(1).is_none() {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_GENERATION,
                "MVCC world generation u64::MAX is forbidden (commit lockout protection)",
            ));
        }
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

    if generation.checked_add(1).is_none() {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_GENERATION,
            "world root generation u64::MAX is forbidden (commit lockout protection)",
        ));
    }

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
    if generation.checked_add(1).is_none() {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_GENERATION,
            "world root generation u64::MAX is forbidden (commit lockout protection)",
        ));
    }
    match &parent_world_root {
        None => {
            if generation != 1 {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_GENERATION,
                    format!(
                        "genesis world root (parent=None) requires generation 1, got {generation}"
                    ),
                ));
            }
        }
        Some(parent_hash) => {
            if generation < 2 {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_GENERATION,
                    format!(
                        "child world root (parent=Some) requires generation >= 2, got {generation}"
                    ),
                ));
            }
            if parent_hash == expected_root {
                return Err(world_err(
                    E_MERKLE_WORLD_INVALID_GENERATION,
                    "world root cannot reference itself as parent_world_root",
                ));
            }
        }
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

/// Collect all CAS blobs reachable from a [`WorldRootSnapshot`] (zero directory scans),
/// verifying transitive closure across HAMT nodes, leaf values, `.npkg` v3 artifacts,
/// proof blobs, `NFD1` arenas, and `vein_promotions_blob` fail-closed.
pub fn world_collect_reachable<S: SlotStoragePort>(
    storage: &S,
    world_root: &Blake3Hex32,
    out: &mut BTreeSet<Blake3Hex32>,
) -> Result<(), StoreError> {
    let snap = load_world_root(storage, world_root)?;
    let _ = mark_reachable_digest(out, snap.world_root_blake3.clone())?;
    if let Some(ref root) = snap.spec_subgraph_root {
        collect_hamt_reachable_inner(storage, root, Some(WorldHamtDomain::SpecSubgraph), out)?;
    }
    if let Some(ref root) = snap.pareto_egraph_root {
        collect_hamt_reachable_inner(storage, root, Some(WorldHamtDomain::ParetoEgraph), out)?;
    }
    if let Some(ref root) = snap.equiv_edges_root {
        collect_hamt_reachable_inner(storage, root, Some(WorldHamtDomain::EquivEdges), out)?;
    }
    if let Some(ref blob) = snap.vein_promotions_blob {
        verify_blob_exists(storage, blob, "vein_promotions_blob")?;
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
/// spec_node_blob_blake3` in the `spec_subgraph_root` HAMT (anchoring both `nfd1_blob_blake3`
/// and `proof_blob` in the transitive world closure).
pub fn index_flat_dag_subgraphs<S: SlotStoragePort>(
    storage: &mut S,
    hamt_root: Option<&Blake3Hex32>,
    arena: &FlatDagArena,
    proof_blob: &Blake3Hex32,
) -> Result<SubgraphIndexReceipt, StoreError> {
    let stored = put_flat_dag(storage, arena)?;
    let nfd1_blob_blake3 = stored.wire_blob_blake3().clone();
    let root_dag_digest = stored.root_digest();

    let proof_bytes = fetch_verified_blob(storage, proof_blob, "subgraph proof_blob")?;
    validate_transitive_payload_bytes(TransitivePayloadKind::ProofBlob, &proof_bytes, proof_blob)?;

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
            let next = hamt_insert(storage, cur_root.as_ref(), &key, &spec_node_blob_blake3)?;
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
    let Some(spec_node_blob) = hamt_get(storage, hamt_root, &key)? else {
        return Ok(None);
    };
    let raw = fetch_verified_blob(storage, &spec_node_blob, "SpecNfd1")?;
    let (_root_dag, _nfd1_blob, proof_blob) = decode_spec_nfd1_blob(&raw)?;
    Ok(Some(proof_blob))
}

// ---------------------------------------------------------------------------
// Tier 2B: Proof-Carrying E-Graph & Materialized Pareto Views
// ---------------------------------------------------------------------------

/// Closed admission provenance tier persisted on every [`ParetoCandidate`].
///
/// Strict provenance lattice (`StructuralUnadmitted < IntegrityAdmitted < ProofAdmitted`):
/// - [`Self::ProofAdmitted`] (wire tag `1`, rank `2`) is constructible ONLY via
///   [`AdmittedParetoCandidate::from_npkg_v3_admitted`] from a live [`NpkgV3Admitted`] witness
///   with genuine consumer-owned semantic policy.
/// - [`Self::IntegrityAdmitted`] (wire tag `2`, rank `1`) is constructible ONLY via
///   [`IntegrityAdmittedParetoCandidate::from_npkg_v3_admitted`] for code-binding-only witnesses
///   (such as `noble ucm prove --auto`). It strictly loses to [`Self::ProofAdmitted`] in Pareto
///   dominance and is NEVER returned by [`resolve_pareto_optimal`].
/// - [`Self::StructuralUnadmitted`] (wire tag `0`, rank `0`) is constructible ONLY via
///   [`ParetoCandidate::from_store_cas_node_unadmitted`] /
///   [`ParetoCandidate::from_npkg_v3_entry_unadmitted`] and is NEVER returned by
///   [`resolve_pareto_optimal`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ParetoAdmissionTier {
    StructuralUnadmitted = 0,
    ProofAdmitted = 1,
    IntegrityAdmitted = 2,
}

impl ParetoAdmissionTier {
    /// Canonical single-byte wire tag
    /// (`0 = StructuralUnadmitted`, `1 = ProofAdmitted`, `2 = IntegrityAdmitted`).
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    /// Strict provenance rank used for Pareto dominance ordering:
    /// `StructuralUnadmitted (0) < IntegrityAdmitted (1) < ProofAdmitted (2)`.
    #[must_use]
    pub const fn rank(self) -> u8 {
        match self {
            Self::StructuralUnadmitted => 0,
            Self::IntegrityAdmitted => 1,
            Self::ProofAdmitted => 2,
        }
    }

    /// Decode a canonical wire tag fail-closed.
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::StructuralUnadmitted),
            1 => Some(Self::ProofAdmitted),
            2 => Some(Self::IntegrityAdmitted),
            _ => None,
        }
    }

    /// Returns `true` iff this candidate carries full semantic [`ParetoAdmissionTier::ProofAdmitted`]
    /// provenance (`IntegrityAdmitted` code-binding-only entries return `false`).
    #[must_use]
    pub const fn is_proof_admitted(self) -> bool {
        matches!(self, Self::ProofAdmitted)
    }

    /// Returns `true` iff this candidate carries code-binding-only
    /// [`ParetoAdmissionTier::IntegrityAdmitted`] provenance.
    #[must_use]
    pub const fn is_integrity_admitted(self) -> bool {
        matches!(self, Self::IntegrityAdmitted)
    }

    /// Stable diagnostic label for receipts and CLI output.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StructuralUnadmitted => "structural_unadmitted",
            Self::IntegrityAdmitted => "integrity_admitted",
            Self::ProofAdmitted => "proof_admitted",
        }
    }
}

impl PartialOrd for ParetoAdmissionTier {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ParetoAdmissionTier {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.rank().cmp(&other.rank())
    }
}

/// Cost and security metrics supplied alongside a verified `.npkg` v3 witness when constructing a
/// [`ParetoCandidate`] or [`AdmittedParetoCandidate`].
///
/// Cryptographic identities (`spec_id`, `npkg_blob_blake3`, `proof_blob_blake3`) AND structural
/// artifact attributes (`isa_tag`, `code_bytes`, `stack_bytes`) are NEVER caller-supplied — they
/// are derived strictly from the verified `.npkg` v3 container so ISA, code-size, and stack-bound
/// spoofing are unrepresentable at compile time.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoCandidateMetrics {
    pub step_bound: u64,
    pub ct_level: u8,
    pub dep_cut_mask: u64,
}

/// Sealed, private-field implementation candidate for a `(spec_id, isa_tag)` Pareto frontier
/// (`ZERO` `pub` fields, `ZERO` `Deserialize`, `ZERO` `Default`, `ZERO` raw-hash constructors).
///
/// External callers cannot forge struct fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::{ParetoAdmissionTier, ParetoCandidate};
///
/// fn forge(h: Blake3Hex32) -> ParetoCandidate {
///     ParetoCandidate {
///         spec_id: h.clone(),
///         isa_tag: String::from("x86_64-baseline"),
///         npkg_blob_blake3: h.clone(),
///         proof_blob_blake3: h,
///         step_bound: 10,
///         stack_bytes: 0,
///         code_bytes: 32,
///         ct_level: 1,
///         dep_cut_mask: 0,
///         admission_tier: ParetoAdmissionTier::ProofAdmitted,
///     }
/// }
/// ```
///
/// External callers cannot call the private `validated` constructor directly (`E0624`):
/// ```compile_fail,E0624
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::{
///     ParetoAdmissionTier, ParetoCandidate, ParetoCandidateMetrics,
/// };
///
/// fn forge_via_validated(h: Blake3Hex32) {
///     let metrics = ParetoCandidateMetrics {
///         step_bound: 10,
///         ct_level: 1,
///         dep_cut_mask: 0,
///     };
///     let _ = ParetoCandidate::validated(
///         h.clone(),
///         h.clone(),
///         h,
///         todo!(),
///         metrics,
///         ParetoAdmissionTier::ProofAdmitted,
///     );
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoCandidate {
    spec_id: Blake3Hex32,
    isa_tag: String,
    npkg_blob_blake3: Blake3Hex32,
    proof_blob_blake3: Blake3Hex32,
    step_bound: u64,
    stack_bytes: u64,
    code_bytes: u64,
    ct_level: u8,
    dep_cut_mask: u64,
    admission_tier: ParetoAdmissionTier,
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

fn verify_npkg_bytes_match_admitted_view(
    npkg_bytes: &[u8],
    parsed: &NpkgV3StructuralView<'_>,
    expected: &NpkgV3StructuralView<'_>,
) -> Result<(), StoreError> {
    let matches = (npkg_bytes.len() as u64) == expected.total_file_len()
        && parsed.total_file_len() == expected.total_file_len()
        && parsed.header_blake3() == expected.header_blake3()
        && parsed.spec_id() == expected.spec_id()
        && parsed.contract_id() == expected.contract_id()
        && parsed.abi_id() == expected.abi_id()
        && parsed.artifact_blake3() == expected.artifact_blake3()
        && parsed.exec_text_blake3() == expected.exec_text_blake3()
        && parsed.proof_table_blake3() == expected.proof_table_blake3()
        && parsed.symtab_slice() == expected.symtab_slice()
        && parsed.metadata_slice() == expected.metadata_slice()
        && parsed.exec_text_slice() == expected.exec_text_slice()
        && parsed.payload_slice() == expected.payload_slice()
        && parsed.witness_slice() == expected.witness_slice()
        && parsed.approval_slice() == expected.approval_slice()
        && parsed.proof_table_slice() == expected.proof_table_slice();
    if !matches {
        return Err(world_err(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            "supplied .npkg v3 bytes do not match NpkgV3Admitted structural view",
        ));
    }
    if expected.proof_table_slice().is_empty() {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_NPKG,
            "NpkgV3Admitted container has empty embedded proof_table",
        ));
    }
    Ok(())
}

struct DerivedNpkgParetoAttrs {
    isa_tag: String,
    code_bytes: u64,
    stack_bytes: u64,
}

fn derive_npkg_v3_pareto_attrs(
    view: &NpkgV3StructuralView<'_>,
) -> Result<DerivedNpkgParetoAttrs, StoreError> {
    let proof_entries = view.proof_entries();
    if proof_entries.is_empty() {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_NPKG,
            ".npkg v3 container has zero proof_entries",
        ));
    }
    let first_isa = proof_entries[0].isa_profile();
    let mut stack_bytes = 0u64;
    for pe in proof_entries {
        if pe.isa_profile() != first_isa {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                "inconsistent isa_profile across .npkg v3 proof_entries",
            ));
        }
        stack_bytes = stack_bytes.max(u64::from(pe.stack_bound_bytes()));
    }
    let isa_tag = first_isa.as_str().to_string();
    validate_isa_tag(&isa_tag)?;
    let code_bytes = view.exec_text_len();
    if code_bytes == 0 || (view.exec_text_slice().len() as u64) != code_bytes {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_NPKG,
            ".npkg v3 container exec_text_len is zero or disagrees with exec_text_slice",
        ));
    }
    Ok(DerivedNpkgParetoAttrs {
        isa_tag,
        code_bytes,
        stack_bytes,
    })
}

fn derive_npkg_v3_entry_pareto_attrs(
    view: &NpkgV3StructuralView<'_>,
    pe: &NpkgV3ProofEntry<'_>,
) -> Result<DerivedNpkgParetoAttrs, StoreError> {
    let isa_tag = pe.isa_profile().as_str().to_string();
    validate_isa_tag(&isa_tag)?;
    let sym_size = view
        .symbols()
        .get(pe.symbol_index())
        .map_or(0u64, |sym| u64::from(sym.size_bytes()));
    let rx_len = pe.rx_bytes().len() as u64;
    let code_bytes = if sym_size > 0 {
        if rx_len > 0 && rx_len != sym_size {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                format!(
                    ".npkg v3 symbol size_bytes ({sym_size}) disagrees with entry rx_bytes ({rx_len})"
                ),
            ));
        }
        sym_size
    } else if rx_len > 0 {
        rx_len
    } else {
        view.exec_text_len()
    };
    if code_bytes == 0 {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_NPKG,
            ".npkg v3 proof entry derived code_bytes is zero",
        ));
    }
    Ok(DerivedNpkgParetoAttrs {
        isa_tag,
        code_bytes,
        stack_bytes: u64::from(pe.stack_bound_bytes()),
    })
}

impl ParetoCandidate {
    /// Private single minting helper for [`ParetoCandidate`].
    fn validated(
        spec_id: Blake3Hex32,
        npkg_blob_blake3: Blake3Hex32,
        proof_blob_blake3: Blake3Hex32,
        attrs: DerivedNpkgParetoAttrs,
        metrics: ParetoCandidateMetrics,
        admission_tier: ParetoAdmissionTier,
    ) -> Result<Self, StoreError> {
        let DerivedNpkgParetoAttrs {
            isa_tag,
            code_bytes,
            stack_bytes,
        } = attrs;
        let ParetoCandidateMetrics {
            step_bound,
            ct_level,
            dep_cut_mask,
        } = metrics;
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
        if ct_level > MAX_PARETO_CT_LEVEL {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_CANDIDATE,
                format!("ct_level {ct_level} exceeds maximum {MAX_PARETO_CT_LEVEL}"),
            ));
        }
        Ok(Self {
            spec_id,
            isa_tag,
            npkg_blob_blake3,
            proof_blob_blake3,
            step_bound,
            stack_bytes,
            code_bytes,
            ct_level,
            dep_cut_mask,
            admission_tier,
        })
    }

    /// Construct an explicitly **UNADMITTED** structural-only [`ParetoCandidate`] from a
    /// [`StoreCasNode`] and its matching `.npkg` v3 bytes.
    ///
    /// Hard-sets [`ParetoAdmissionTier::StructuralUnadmitted`] even if `cas_node.is_proof_admitted()`
    /// is `true`: proof-admitted candidates MUST be minted solely via
    /// [`AdmittedParetoCandidate::from_npkg_v3_admitted`]. Derives `spec_id`, `isa_tag`,
    /// `npkg_blob_blake3`, `proof_blob_blake3`, `code_bytes`, and `stack_bytes` strictly from the
    /// verified `.npkg` v3 container. Structural-unadmitted candidates CANNOT be passed to
    /// [`insert_pareto_candidate`], can NEVER dominate a `ProofAdmitted` candidate, and are NEVER
    /// returned by [`resolve_pareto_optimal`].
    pub fn from_store_cas_node_unadmitted(
        cas_node: &StoreCasNode,
        npkg_bytes: &[u8],
        metrics: ParetoCandidateMetrics,
    ) -> Result<Self, StoreError> {
        let parsed = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
            world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                format!("structural .npkg v3 verification failed: {e}"),
            )
        })?;
        let caps: Vec<u64> = cas_node.entries().iter().map(|e| e.cap_mask()).collect();
        let recomputed = StoreCasNode::from_npkg_v3_structural_unadmitted(
            npkg_bytes,
            cas_node.deps().to_vec(),
            &caps,
        )
        .map_err(|e| {
            world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                format!("StoreCasNode structural reconstruction failed: {e}"),
            )
        })?;
        if recomputed.artifact_blake3() != cas_node.artifact_blake3()
            || recomputed.code_blake3() != cas_node.code_blake3()
            || recomputed.code_len() != cas_node.code_len()
            || recomputed.isa() != cas_node.isa()
        {
            return Err(world_err(
                E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
                "supplied .npkg v3 bytes do not match StoreCasNode digest/length/ISA",
            ));
        }
        if parsed.proof_table_slice().is_empty() {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                "structural .npkg v3 container has empty embedded proof_table",
            ));
        }
        let attrs = derive_npkg_v3_pareto_attrs(&parsed)?;
        if cas_node.isa().as_str() != attrs.isa_tag {
            return Err(world_err(
                E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
                "StoreCasNode ISA disagrees with .npkg v3 proof_entries ISA",
            ));
        }
        let spec_id = Blake3Hex32::from_bytes(*parsed.spec_id());
        let npkg_blob_blake3 = Blake3Hex32::of_bytes(npkg_bytes);
        let proof_blob_blake3 = Blake3Hex32::from_bytes(*parsed.proof_table_blake3());
        Self::validated(
            spec_id,
            npkg_blob_blake3,
            proof_blob_blake3,
            attrs,
            metrics,
            ParetoAdmissionTier::StructuralUnadmitted,
        )
    }

    /// Construct an explicitly **UNADMITTED** structural-only [`ParetoCandidate`] from an exact
    /// verified proof entry inside a `.npkg` v3 container (supporting both multi-symbol containers
    /// with heterogeneous stack bounds and `FatMultiIsa` / non-host ISA entries without depending
    /// on host-native `native_exec_image()`).
    ///
    /// Hard-sets [`ParetoAdmissionTier::StructuralUnadmitted`]: proof-admitted candidates MUST be
    /// minted solely via [`AdmittedParetoCandidate::from_npkg_v3_admitted`].
    pub fn from_npkg_v3_entry_unadmitted(
        npkg_bytes: &[u8],
        target_isa: NpkgCoreIsaProfile,
        expected_spec_id: &Blake3Hex32,
        expected_abi_id: &Blake3Hex32,
        expected_nld1_blake3: &Blake3Hex32,
        metrics: ParetoCandidateMetrics,
    ) -> Result<Self, StoreError> {
        let view = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
            world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                format!("structural .npkg v3 verification failed: {e}"),
            )
        })?;
        if view.spec_id() != expected_spec_id.as_bytes() {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                "structural .npkg v3 header spec_id disagrees with expected_spec_id",
            ));
        }
        if view.abi_id() != expected_abi_id.as_bytes() {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                "structural .npkg v3 header abi_id disagrees with expected_abi_id",
            ));
        }
        let Some(pe) = view.proof_entries().iter().find(|pe| {
            pe.isa_profile() == target_isa
                && pe.spec_id() == expected_spec_id.as_bytes()
                && pe.abi_id() == expected_abi_id.as_bytes()
                && pe.nld1_blake3() == expected_nld1_blake3.as_bytes()
        }) else {
            return Err(world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                format!(
                    ".npkg v3 has no proof entry matching (isa=`{}`, spec_id=`{}`, abi_id=`{}`, \
                     nld1=`{}`)",
                    target_isa.as_str(),
                    expected_spec_id.to_hex(),
                    expected_abi_id.to_hex(),
                    expected_nld1_blake3.to_hex()
                ),
            ));
        };
        let attrs = derive_npkg_v3_entry_pareto_attrs(&view, pe)?;
        Self::validated(
            expected_spec_id.clone(),
            Blake3Hex32::of_bytes(npkg_bytes),
            expected_nld1_blake3.clone(),
            attrs,
            metrics,
            ParetoAdmissionTier::StructuralUnadmitted,
        )
    }

    #[must_use]
    pub const fn spec_id(&self) -> &Blake3Hex32 {
        &self.spec_id
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        &self.isa_tag
    }

    #[must_use]
    pub const fn npkg_blob_blake3(&self) -> &Blake3Hex32 {
        &self.npkg_blob_blake3
    }

    #[must_use]
    pub const fn proof_blob_blake3(&self) -> &Blake3Hex32 {
        &self.proof_blob_blake3
    }

    #[must_use]
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }

    #[must_use]
    pub const fn stack_bytes(&self) -> u64 {
        self.stack_bytes
    }

    #[must_use]
    pub const fn code_bytes(&self) -> u64 {
        self.code_bytes
    }

    #[must_use]
    pub const fn ct_level(&self) -> u8 {
        self.ct_level
    }

    #[must_use]
    pub const fn dep_cut_mask(&self) -> u64 {
        self.dep_cut_mask
    }

    #[must_use]
    pub const fn admission_tier(&self) -> ParetoAdmissionTier {
        self.admission_tier
    }

    #[must_use]
    pub const fn is_proof_admitted(&self) -> bool {
        self.admission_tier.is_proof_admitted()
    }

    /// Strict Pareto dominance predicate: `self` dominates `other` on the same `(spec_id, isa_tag)`.
    #[must_use]
    pub fn dominates(&self, other: &Self) -> bool {
        pareto_dominates(self, other)
    }
}

/// Sealed proof-carrying Pareto candidate witness constructible SOLELY from a live
/// [`NpkgV3Admitted`] via [`AdmittedParetoCandidate::from_npkg_v3_admitted`].
///
/// Private field prevents external forgery (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::merkle_world::{AdmittedParetoCandidate, ParetoCandidate};
///
/// fn forge(candidate: ParetoCandidate) -> AdmittedParetoCandidate {
///     AdmittedParetoCandidate { candidate }
/// }
/// ```
///
/// Rejects `&NpkgV3CodeBound` in place of `&NpkgV3Admitted` (`E0308`):
/// ```compile_fail,E0308
/// use noble_store_core::merkle_world::{AdmittedParetoCandidate, ParetoCandidateMetrics};
/// use noble_verify_core::npkg_v3_core::NpkgV3CodeBound;
///
/// fn reject_code_bound(cb: &NpkgV3CodeBound<'_>, raw: &[u8], m: ParetoCandidateMetrics) {
///     let _ = AdmittedParetoCandidate::from_npkg_v3_admitted(cb, raw, m);
/// }
/// ```
///
/// Rejects `&NpkgV3IntegrityAdmitted` in place of `&NpkgV3Admitted` (`E0308`):
/// ```compile_fail,E0308
/// use noble_store_core::merkle_world::{AdmittedParetoCandidate, ParetoCandidateMetrics};
/// use noble_verify_core::npkg_v3_core::NpkgV3IntegrityAdmitted;
///
/// fn reject_integrity_only(a: &NpkgV3IntegrityAdmitted<'_>, raw: &[u8], m: ParetoCandidateMetrics) {
///     let _ = AdmittedParetoCandidate::from_npkg_v3_admitted(a, raw, m);
/// }
/// ```
///
/// Rejects `&StoreCasNode` in place of `&NpkgV3Admitted` (`E0308`):
/// ```compile_fail,E0308
/// use noble_store_core::merkle_world::{AdmittedParetoCandidate, ParetoCandidateMetrics};
/// use noble_verify_core::store_linked::StoreCasNode;
///
/// fn reject_store_cas_node(n: &StoreCasNode, raw: &[u8], m: ParetoCandidateMetrics) {
///     let _ = AdmittedParetoCandidate::from_npkg_v3_admitted(n, raw, m);
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedParetoCandidate {
    candidate: ParetoCandidate,
}

impl AdmittedParetoCandidate {
    /// Mint a proof-admitted [`AdmittedParetoCandidate`] directly from a live [`NpkgV3Admitted`]
    /// witness and its exact `.npkg` v3 container bytes.
    ///
    /// Derives `spec_id`, `npkg_blob_blake3`, and `proof_blob_blake3` cryptographically from
    /// `admitted` + `npkg_bytes` after verifying exact structural and byte-slice equality.
    pub fn from_npkg_v3_admitted(
        admitted: &NpkgV3Admitted<'_>,
        npkg_bytes: &[u8],
        metrics: ParetoCandidateMetrics,
    ) -> Result<Self, StoreError> {
        let view = admitted.view();
        if !(view.admitted() && view.spec_verified() && view.code_bound() && view.authenticated()) {
            return Err(world_err(
                E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
                "NpkgV3Admitted witness lacks full code-bound spec-verified admission flags",
            ));
        }
        let parsed = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
            world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                format!("admitted .npkg v3 structural check failed: {e}"),
            )
        })?;
        let expected = view.structure();
        verify_npkg_bytes_match_admitted_view(npkg_bytes, &parsed, expected)?;
        let attrs = derive_npkg_v3_pareto_attrs(expected)?;
        let spec_id = Blake3Hex32::from_bytes(*expected.spec_id());
        let npkg_blob_blake3 = Blake3Hex32::of_bytes(npkg_bytes);
        let proof_blob_blake3 = Blake3Hex32::from_bytes(*expected.proof_table_blake3());
        let candidate = ParetoCandidate::validated(
            spec_id,
            npkg_blob_blake3,
            proof_blob_blake3,
            attrs,
            metrics,
            ParetoAdmissionTier::ProofAdmitted,
        )?;
        Ok(Self { candidate })
    }

    #[must_use]
    pub const fn candidate(&self) -> &ParetoCandidate {
        &self.candidate
    }

    #[must_use]
    pub fn into_candidate(self) -> ParetoCandidate {
        self.candidate
    }

    #[must_use]
    pub const fn spec_id(&self) -> &Blake3Hex32 {
        self.candidate.spec_id()
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        self.candidate.isa_tag()
    }

    #[must_use]
    pub const fn npkg_blob_blake3(&self) -> &Blake3Hex32 {
        self.candidate.npkg_blob_blake3()
    }

    #[must_use]
    pub const fn proof_blob_blake3(&self) -> &Blake3Hex32 {
        self.candidate.proof_blob_blake3()
    }

    #[must_use]
    pub const fn step_bound(&self) -> u64 {
        self.candidate.step_bound()
    }

    #[must_use]
    pub const fn stack_bytes(&self) -> u64 {
        self.candidate.stack_bytes()
    }

    #[must_use]
    pub const fn code_bytes(&self) -> u64 {
        self.candidate.code_bytes()
    }

    #[must_use]
    pub const fn ct_level(&self) -> u8 {
        self.candidate.ct_level()
    }

    #[must_use]
    pub const fn dep_cut_mask(&self) -> u64 {
        self.candidate.dep_cut_mask()
    }

    #[must_use]
    pub const fn admission_tier(&self) -> ParetoAdmissionTier {
        self.candidate.admission_tier()
    }
}

/// Sealed code-binding-only Pareto candidate (`ParetoAdmissionTier::IntegrityAdmitted`, strictly
/// weaker than [`AdmittedParetoCandidate`] / [`ParetoAdmissionTier::ProofAdmitted`]).
///
/// Constructible ONLY from a live [`NpkgV3Admitted`] (`from_npkg_v3_admitted`) or
/// [`NpkgV3IntegrityAdmitted`] (`from_npkg_v3_integrity_admitted`) witness; never returned by
/// [`resolve_pareto_optimal`] and can never dominate or evict a [`ParetoAdmissionTier::ProofAdmitted`]
/// incumbent.
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_store_core::merkle_world::{IntegrityAdmittedParetoCandidate, ParetoCandidate};
///
/// fn forge(candidate: ParetoCandidate) -> IntegrityAdmittedParetoCandidate {
///     IntegrityAdmittedParetoCandidate { candidate }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntegrityAdmittedParetoCandidate {
    candidate: ParetoCandidate,
}

impl IntegrityAdmittedParetoCandidate {
    fn from_verified_view(
        view: &NpkgV3SpecVerifiedView<'_>,
        npkg_bytes: &[u8],
        metrics: ParetoCandidateMetrics,
    ) -> Result<Self, StoreError> {
        if !(view.admitted() && view.spec_verified() && view.code_bound() && view.authenticated()) {
            return Err(world_err(
                E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
                "admitted witness lacks full code-bound admission flags",
            ));
        }
        let parsed = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
            world_err(
                E_MERKLE_WORLD_INVALID_NPKG,
                format!("integrity-admitted .npkg v3 structural check failed: {e}"),
            )
        })?;
        let expected = view.structure();
        verify_npkg_bytes_match_admitted_view(npkg_bytes, &parsed, expected)?;
        let attrs = derive_npkg_v3_pareto_attrs(expected)?;
        let spec_id = Blake3Hex32::from_bytes(*expected.spec_id());
        let npkg_blob_blake3 = Blake3Hex32::of_bytes(npkg_bytes);
        let proof_blob_blake3 = Blake3Hex32::from_bytes(*expected.proof_table_blake3());
        let candidate = ParetoCandidate::validated(
            spec_id,
            npkg_blob_blake3,
            proof_blob_blake3,
            attrs,
            metrics,
            ParetoAdmissionTier::IntegrityAdmitted,
        )?;
        Ok(Self { candidate })
    }

    /// Mint a code-binding-only [`IntegrityAdmittedParetoCandidate`] from a live [`NpkgV3Admitted`]
    /// witness and its exact `.npkg` v3 container bytes.
    pub fn from_npkg_v3_admitted(
        admitted: &NpkgV3Admitted<'_>,
        npkg_bytes: &[u8],
        metrics: ParetoCandidateMetrics,
    ) -> Result<Self, StoreError> {
        Self::from_verified_view(admitted.view(), npkg_bytes, metrics)
    }

    /// Mint a code-binding-only [`IntegrityAdmittedParetoCandidate`] from a live
    /// [`NpkgV3IntegrityAdmitted`] (`ProofSemanticsClass::IntegrityByteBindingOnly`) witness and
    /// its exact `.npkg` v3 container bytes.
    pub fn from_npkg_v3_integrity_admitted(
        admitted: &NpkgV3IntegrityAdmitted<'_>,
        npkg_bytes: &[u8],
        metrics: ParetoCandidateMetrics,
    ) -> Result<Self, StoreError> {
        Self::from_verified_view(admitted.view(), npkg_bytes, metrics)
    }

    #[must_use]
    pub const fn candidate(&self) -> &ParetoCandidate {
        &self.candidate
    }

    #[must_use]
    pub fn into_candidate(self) -> ParetoCandidate {
        self.candidate
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        self.candidate.isa_tag()
    }

    #[must_use]
    pub const fn stack_bytes(&self) -> u64 {
        self.candidate.stack_bytes()
    }

    #[must_use]
    pub const fn proof_blob_blake3(&self) -> &Blake3Hex32 {
        self.candidate.proof_blob_blake3()
    }

    #[must_use]
    pub const fn admission_tier(&self) -> ParetoAdmissionTier {
        self.candidate.admission_tier()
    }
}

/// Strict Pareto dominance relation: `a` dominates `b` on the same `(spec_id, isa_tag)` iff
/// `a` is `<=` in `(step_bound, stack_bytes, code_bytes)` and `>=` in `(ct_level, admission_tier)`
/// with at least one strict improvement.
///
/// Guarantees a [`ParetoAdmissionTier::StructuralUnadmitted`] or
/// [`ParetoAdmissionTier::IntegrityAdmitted`] candidate can NEVER dominate or evict a
/// [`ParetoAdmissionTier::ProofAdmitted`] candidate.
#[must_use]
pub fn pareto_dominates(a: &ParetoCandidate, b: &ParetoCandidate) -> bool {
    if a.spec_id != b.spec_id || a.isa_tag != b.isa_tag {
        return false;
    }
    let no_worse = a.step_bound <= b.step_bound
        && a.stack_bytes <= b.stack_bytes
        && a.code_bytes <= b.code_bytes
        && a.ct_level >= b.ct_level
        && a.admission_tier >= b.admission_tier;
    let strictly_better = a.step_bound < b.step_bound
        || a.stack_bytes < b.stack_bytes
        || a.code_bytes < b.code_bytes
        || a.ct_level > b.ct_level
        || a.admission_tier > b.admission_tier;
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
    if candidates.is_empty() {
        return Err(world_err(
            E_MERKLE_WORLD_CORRUPT_PARETO,
            "cannot encode empty Pareto frontier",
        ));
    }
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
            .saturating_add(candidates.len().saturating_mul(98)),
    );
    payload.extend_from_slice(spec_id.as_bytes());
    payload.extend_from_slice(&isa_len.to_le_bytes());
    payload.extend_from_slice(isa_bytes);
    payload.extend_from_slice(&count.to_le_bytes());
    for cand in candidates {
        let ParetoCandidate {
            spec_id: c_spec,
            isa_tag: c_isa,
            npkg_blob_blake3,
            proof_blob_blake3,
            step_bound,
            stack_bytes,
            code_bytes,
            ct_level,
            dep_cut_mask,
            admission_tier,
        } = cand;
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
        payload.push(admission_tier.tag());
    }
    Ok(payload)
}

fn cmp_pareto_candidates_canonical(
    a: &ParetoCandidate,
    b: &ParetoCandidate,
) -> core::cmp::Ordering {
    (
        a.step_bound,
        a.code_bytes,
        a.stack_bytes,
        Reverse(a.ct_level),
        Reverse(a.admission_tier),
        &a.npkg_blob_blake3,
        &a.proof_blob_blake3,
        a.dep_cut_mask,
    )
        .cmp(&(
            b.step_bound,
            b.code_bytes,
            b.stack_bytes,
            Reverse(b.ct_level),
            Reverse(b.admission_tier),
            &b.npkg_blob_blake3,
            &b.proof_blob_blake3,
            b.dep_cut_mask,
        ))
}

fn decode_pareto_frontier_canonical(
    raw: &[u8],
) -> Result<(Blake3Hex32, String, Vec<ParetoCandidate>), StoreError> {
    let payload = decode_nmd1_node(raw, WorldNodeKind::CodeNpkgV3)?;
    let mut rd = WireReader::new(payload);
    let spec_id = rd.read_digest()?;
    let isa_tag = rd.read_len_prefixed_str(MAX_ISA_TAG_BYTES)?;
    validate_isa_tag(&isa_tag)?;
    let count = rd.read_u32()? as usize;
    if count == 0 {
        return Err(world_err(
            E_MERKLE_WORLD_CORRUPT_PARETO,
            "empty Pareto frontier (count == 0) is forbidden",
        ));
    }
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
        let tier_byte = rd.read_u8()?;
        let admission_tier = ParetoAdmissionTier::from_tag(tier_byte).ok_or_else(|| {
            world_err(
                E_MERKLE_WORLD_CORRUPT_PARETO,
                format!("invalid Pareto admission_tier tag 0x{tier_byte:02x}"),
            )
        })?;
        out.push(ParetoCandidate::validated(
            spec_id.clone(),
            npkg_blob_blake3,
            proof_blob_blake3,
            DerivedNpkgParetoAttrs {
                isa_tag: isa_tag.clone(),
                code_bytes,
                stack_bytes,
            },
            ParetoCandidateMetrics {
                step_bound,
                ct_level,
                dep_cut_mask,
            },
            admission_tier,
        )?);
    }
    rd.ensure_eof()?;

    for pair in out.windows(2) {
        if cmp_pareto_candidates_canonical(&pair[0], &pair[1]) != core::cmp::Ordering::Less {
            return Err(world_err(
                E_MERKLE_WORLD_CORRUPT_PARETO,
                "Pareto frontier is not strictly sorted in canonical ascending order",
            ));
        }
    }
    for (i, a) in out.iter().enumerate() {
        for (j, b) in out.iter().enumerate() {
            if i != j && pareto_dominates(a, b) {
                return Err(world_err(
                    E_MERKLE_WORLD_CORRUPT_PARETO,
                    "Pareto frontier contains a strictly dominated candidate",
                ));
            }
        }
    }
    Ok((spec_id, isa_tag, out))
}

fn decode_pareto_frontier_for_key(
    raw: &[u8],
    expected_key: &Blake3Hex32,
) -> Result<Vec<ParetoCandidate>, StoreError> {
    let (spec_id, isa_tag, out) = decode_pareto_frontier_canonical(raw)?;
    if &pareto_frontier_key(&spec_id, &isa_tag) != expected_key {
        return Err(world_err(
            E_MERKLE_WORLD_KEY_MISMATCH,
            format!(
                "frontier header ({}, {}) disagrees with HAMT key {}",
                spec_id.to_hex(),
                isa_tag,
                expected_key.to_hex()
            ),
        ));
    }
    Ok(out)
}

fn decode_pareto_frontier(
    raw: &[u8],
    expected_spec_id: &Blake3Hex32,
    expected_isa_tag: &str,
) -> Result<Vec<ParetoCandidate>, StoreError> {
    let (spec_id, isa_tag, out) = decode_pareto_frontier_canonical(raw)?;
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
    Ok(out)
}

fn sort_pareto_frontier_canonical(candidates: &mut [ParetoCandidate]) {
    candidates.sort_by(cmp_pareto_candidates_canonical);
}

/// Sealed receipt proving a [`ParetoCandidate`] was evaluated against the non-dominated
/// frontier and persisted into `pareto_egraph_root`.
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::{ParetoAdmissionTier, ParetoCandidateReceipt};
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
///         admission_tier: ParetoAdmissionTier::ProofAdmitted,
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
    admission_tier: ParetoAdmissionTier,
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

    #[must_use]
    pub const fn admission_tier(&self) -> ParetoAdmissionTier {
        self.admission_tier
    }

    #[must_use]
    pub const fn is_proof_admitted(&self) -> bool {
        self.admission_tier.is_proof_admitted()
    }
}

fn verify_entry_pareto_candidate_against_view(
    candidate: &ParetoCandidate,
    parsed: &NpkgV3StructuralView<'_>,
    proof_bytes: &[u8],
) -> Result<(), StoreError> {
    for pe in parsed.proof_entries() {
        if pe.spec_id() != candidate.spec_id.as_bytes()
            || pe.nld1_blake3() != candidate.proof_blob_blake3.as_bytes()
            || pe.nld1_slice() != proof_bytes
        {
            continue;
        }
        let attrs = derive_npkg_v3_entry_pareto_attrs(parsed, pe)?;
        if attrs.isa_tag == candidate.isa_tag
            && attrs.code_bytes == candidate.code_bytes
            && attrs.stack_bytes == candidate.stack_bytes
        {
            return Ok(());
        }
    }
    Err(world_err(
        E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
        "stored .npkg v3 has no matching proof_entry agreeing with StructuralUnadmitted \
         ParetoCandidate proof/ISA/code_bytes/stack_bytes",
    ))
}

fn verify_pareto_attrs_match_candidate(
    candidate: &ParetoCandidate,
    derived: DerivedNpkgParetoAttrs,
) -> Result<(), StoreError> {
    let DerivedNpkgParetoAttrs {
        isa_tag: derived_isa,
        code_bytes: derived_code_bytes,
        stack_bytes: derived_stack_bytes,
    } = derived;
    if derived_isa != candidate.isa_tag {
        return Err(world_err(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            format!(
                "stored .npkg v3 ISA `{derived_isa}` disagrees with ParetoCandidate isa_tag `{}`",
                candidate.isa_tag
            ),
        ));
    }
    if derived_code_bytes != candidate.code_bytes {
        return Err(world_err(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            format!(
                "stored .npkg v3 exec_text_len ({derived_code_bytes}) disagrees with \
                 ParetoCandidate code_bytes ({})",
                candidate.code_bytes
            ),
        ));
    }
    if derived_stack_bytes != candidate.stack_bytes {
        return Err(world_err(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            format!(
                "stored .npkg v3 stack_bound_bytes ({derived_stack_bytes}) disagrees with \
                 ParetoCandidate stack_bytes ({})",
                candidate.stack_bytes
            ),
        ));
    }
    Ok(())
}

fn verify_pareto_candidate_against_npkg_and_proof_bytes(
    candidate: &ParetoCandidate,
    npkg_bytes: &[u8],
    proof_bytes: &[u8],
) -> Result<(), StoreError> {
    validate_transitive_payload_bytes(
        TransitivePayloadKind::NpkgV3Blob,
        npkg_bytes,
        &candidate.npkg_blob_blake3,
    )?;
    let parsed = verify_npkg_v3_structural_bytes(npkg_bytes).map_err(|e| {
        world_err(
            E_MERKLE_WORLD_INVALID_NPKG,
            format!("stored .npkg v3 failed structural verification: {e}"),
        )
    })?;
    if parsed.spec_id() != candidate.spec_id.as_bytes() {
        return Err(world_err(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            "stored .npkg v3 spec_id disagrees with ParetoCandidate spec_id",
        ));
    }
    if parsed.proof_table_slice().is_empty() {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_NPKG,
            "stored .npkg v3 container has empty embedded proof_table",
        ));
    }
    validate_transitive_payload_bytes(
        TransitivePayloadKind::ProofBlob,
        proof_bytes,
        &candidate.proof_blob_blake3,
    )?;
    if !candidate.is_proof_admitted()
        && parsed.proof_table_blake3() != candidate.proof_blob_blake3.as_bytes()
    {
        return verify_entry_pareto_candidate_against_view(candidate, &parsed, proof_bytes);
    }
    if parsed.proof_table_blake3() != candidate.proof_blob_blake3.as_bytes() {
        return Err(world_err(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            "stored .npkg v3 proof_table_blake3 disagrees with ParetoCandidate proof_blob_blake3",
        ));
    }
    if proof_bytes != parsed.proof_table_slice() {
        return Err(world_err(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            "stored proof blob bytes disagree with .npkg v3 embedded proof_table",
        ));
    }
    verify_pareto_attrs_match_candidate(candidate, derive_npkg_v3_pareto_attrs(&parsed)?)
}

fn verify_pareto_candidate_blobs_in_storage<S: SlotStoragePort>(
    storage: &S,
    candidate: &ParetoCandidate,
) -> Result<(), StoreError> {
    let npkg_bytes = fetch_verified_blob(storage, &candidate.npkg_blob_blake3, "Pareto npkg v3")?;
    let proof_bytes = fetch_verified_blob(storage, &candidate.proof_blob_blake3, "proof")?;
    verify_pareto_candidate_against_npkg_and_proof_bytes(candidate, &npkg_bytes, &proof_bytes)
}

fn insert_pareto_candidate_inner<S: SlotStoragePort>(
    storage: &mut S,
    pareto_root: Option<&Blake3Hex32>,
    candidate: ParetoCandidate,
) -> Result<ParetoCandidateReceipt, StoreError> {
    verify_pareto_candidate_blobs_in_storage(storage, &candidate)?;

    let frontier_key = pareto_frontier_key(&candidate.spec_id, &candidate.isa_tag);
    let candidate_npkg_blake3 = candidate.npkg_blob_blake3.clone();
    let admission_tier = candidate.admission_tier;

    let existing_blob_opt = hamt_get(storage, pareto_root, &frontier_key)?;
    let mut frontier = match &existing_blob_opt {
        None => Vec::new(),
        Some(blob_hash) => {
            let raw = fetch_verified_blob(storage, blob_hash, "Pareto frontier")?;
            decode_pareto_frontier(&raw, &candidate.spec_id, &candidate.isa_tag)?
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
            admission_tier,
        });
    }

    let before_len = frontier.len();
    frontier.retain(|inc| !pareto_dominates(&candidate, inc));
    let evicted_dominated_count = before_len.saturating_sub(frontier.len());
    if frontier.len() >= MAX_PARETO_FRONTIER_ENTRIES && candidate.is_proof_admitted() {
        sort_pareto_frontier_canonical(&mut frontier);
        while frontier.len() >= MAX_PARETO_FRONTIER_ENTRIES {
            let Some(evict_idx) = frontier.iter().rposition(|inc| !inc.is_proof_admitted()) else {
                break;
            };
            frontier.remove(evict_idx);
        }
    }
    if frontier.len() >= MAX_PARETO_FRONTIER_ENTRIES {
        return Err(StoreError::CapacityExceeded {
            kind: "pareto_frontier",
            max: MAX_PARETO_FRONTIER_ENTRIES,
        });
    }
    let spec_id = candidate.spec_id.clone();
    let isa_tag = candidate.isa_tag.clone();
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
        admission_tier,
    })
}

/// Insert a proof-carrying [`AdmittedParetoCandidate`] (minted exclusively from [`NpkgV3Admitted`])
/// into the materialized Pareto frontier for `(spec_id, isa_tag)`, pruning any strictly dominated
/// incumbents and updating `pareto_egraph_root`.
///
/// Rejects raw/unadmitted [`ParetoCandidate`] values at compile time (`E0308`):
/// ```compile_fail,E0308
/// use noble_store_core::merkle_world::{insert_pareto_candidate, ParetoCandidate};
/// use noble_store_core::storage_port::InMemorySlotStorage;
///
/// fn reject_unadmitted(storage: &mut InMemorySlotStorage, cand: ParetoCandidate) {
///     let _ = insert_pareto_candidate(storage, None, cand);
/// }
/// ```
pub fn insert_pareto_candidate<S: SlotStoragePort>(
    storage: &mut S,
    pareto_root: Option<&Blake3Hex32>,
    candidate: AdmittedParetoCandidate,
) -> Result<ParetoCandidateReceipt, StoreError> {
    insert_pareto_candidate_inner(storage, pareto_root, candidate.into_candidate())
}

/// Insert a code-binding-only [`IntegrityAdmittedParetoCandidate`]
/// (`ParetoAdmissionTier::IntegrityAdmitted`) into the Pareto frontier HAMT.
///
/// Strictly weaker than [`ParetoAdmissionTier::ProofAdmitted`]: can NEVER dominate or evict a
/// `ProofAdmitted` incumbent and is NEVER returned by [`resolve_pareto_optimal`].
pub fn insert_pareto_candidate_integrity_admitted<S: SlotStoragePort>(
    storage: &mut S,
    pareto_root: Option<&Blake3Hex32>,
    candidate: IntegrityAdmittedParetoCandidate,
) -> Result<ParetoCandidateReceipt, StoreError> {
    insert_pareto_candidate_inner(storage, pareto_root, candidate.into_candidate())
}

/// Insert an explicitly **UNADMITTED** structural-only [`ParetoCandidate`] into the Pareto
/// frontier HAMT (for offline structural indexing only).
///
/// Refuses any candidate claiming [`ParetoAdmissionTier::ProofAdmitted`] fail-closed
/// (`E_MERKLE_WORLD_UNADMITTED_CANDIDATE`). Structural-unadmitted candidates can NEVER dominate a
/// proof-admitted incumbent and are NEVER returned by [`resolve_pareto_optimal`].
pub fn insert_pareto_candidate_unadmitted<S: SlotStoragePort>(
    storage: &mut S,
    pareto_root: Option<&Blake3Hex32>,
    candidate: ParetoCandidate,
) -> Result<ParetoCandidateReceipt, StoreError> {
    if candidate.admission_tier != ParetoAdmissionTier::StructuralUnadmitted {
        return Err(world_err(
            E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
            "insert_pareto_candidate_unadmitted accepts StructuralUnadmitted candidates only; use insert_pareto_candidate with AdmittedParetoCandidate",
        ));
    }
    insert_pareto_candidate_inner(storage, pareto_root, candidate)
}

/// Single-read O(1) HAMT lookup returning the decoded canonical Pareto frontier for
/// `(spec_id, isa_tag)` from `pareto_root` (or an empty vector if no frontier exists).
///
/// Validates `isa_tag`, verifies the fetched blob's BLAKE3 digest, and enforces all
/// canonical frontier wire invariants in one pass.
pub fn load_pareto_frontier<S: SlotStoragePort>(
    storage: &S,
    pareto_root: Option<&Blake3Hex32>,
    spec_id: &Blake3Hex32,
    isa_tag: &str,
) -> Result<Vec<ParetoCandidate>, StoreError> {
    validate_isa_tag(isa_tag)?;
    let key = pareto_frontier_key(spec_id, isa_tag);
    let Some(blob_hash) = hamt_get(storage, pareto_root, &key)? else {
        return Ok(Vec::new());
    };
    let raw = fetch_verified_blob(storage, &blob_hash, "Pareto frontier")?;
    decode_pareto_frontier(&raw, spec_id, isa_tag)
}

/// O(1) HAMT lookup returning the minimum-`step_bound` (tie-break `code_bytes`, `stack_bytes`,
/// higher `ct_level`) **proof-admitted** candidate satisfying `stack_bytes <= max_stack_bytes`
/// and `ct_level >= min_ct_level`.
///
/// Structural-unadmitted candidates ([`ParetoAdmissionTier::StructuralUnadmitted`]) are NEVER
/// returned by this function.
pub fn resolve_pareto_optimal<S: SlotStoragePort>(
    storage: &S,
    pareto_root: Option<&Blake3Hex32>,
    spec_id: &Blake3Hex32,
    isa_tag: &str,
    max_stack_bytes: u64,
    min_ct_level: u8,
) -> Result<Option<ParetoCandidate>, StoreError> {
    let frontier = load_pareto_frontier(storage, pareto_root, spec_id, isa_tag)?;
    let best = frontier
        .into_iter()
        .filter(|c| {
            c.admission_tier.is_proof_admitted()
                && c.stack_bytes <= max_stack_bytes
                && c.ct_level >= min_ct_level
        })
        .min_by(cmp_pareto_candidates_canonical);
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

    /// Insert a proof-carrying [`AdmittedParetoCandidate`] into this Pareto frontier table.
    ///
    /// Rejects raw/unadmitted [`ParetoCandidate`] values at compile time (`E0308`):
    /// ```compile_fail,E0308
    /// use noble_store_core::merkle_world::{ParetoCandidate, ParetoFrontierTable};
    /// use noble_store_core::storage_port::InMemorySlotStorage;
    ///
    /// fn reject_table_unadmitted(
    ///     table: &mut ParetoFrontierTable,
    ///     storage: &mut InMemorySlotStorage,
    ///     cand: ParetoCandidate,
    /// ) {
    ///     let _ = table.insert_candidate(storage, cand);
    /// }
    /// ```
    pub fn insert_candidate<S: SlotStoragePort>(
        &mut self,
        storage: &mut S,
        candidate: AdmittedParetoCandidate,
    ) -> Result<ParetoCandidateReceipt, StoreError> {
        let receipt = insert_pareto_candidate(storage, self.root.as_ref(), candidate)?;
        self.root = Some(receipt.new_pareto_root.clone());
        Ok(receipt)
    }

    /// Insert an explicitly **UNADMITTED** structural-only [`ParetoCandidate`] into this table.
    ///
    /// Never dominates proof-admitted incumbents and is never returned by [`Self::resolve_optimal`].
    pub fn insert_candidate_unadmitted<S: SlotStoragePort>(
        &mut self,
        storage: &mut S,
        candidate: ParetoCandidate,
    ) -> Result<ParetoCandidateReceipt, StoreError> {
        let receipt = insert_pareto_candidate_unadmitted(storage, self.root.as_ref(), candidate)?;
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
///
/// Rejects self-loops (`lhs_spec == rhs_spec`), missing/empty `proof_blob`, and conflicting
/// overwrites of an already-recorded spec pair fail-closed.
pub fn record_equiv_edge<S: SlotStoragePort>(
    storage: &mut S,
    equiv_root: Option<&Blake3Hex32>,
    lhs_spec: &Blake3Hex32,
    rhs_spec: &Blake3Hex32,
    proof_blob: &Blake3Hex32,
    dep_cut_mask: u64,
) -> Result<EquivEdgeReceipt, StoreError> {
    if lhs_spec == rhs_spec {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_CANDIDATE,
            "EquivEdge self-loop (lhs_spec == rhs_spec) is forbidden",
        ));
    }
    verify_transitive_payload_in_storage(
        storage,
        &TransitivePayloadRef {
            digest: proof_blob.clone(),
            kind: TransitivePayloadKind::ProofBlob,
        },
    )?;

    let (canon_lhs, canon_rhs) = if lhs_spec <= rhs_spec {
        (lhs_spec.clone(), rhs_spec.clone())
    } else {
        (rhs_spec.clone(), lhs_spec.clone())
    };
    let edge_key = equiv_edge_key(&canon_lhs, &canon_rhs);
    if let Some(existing) = lookup_equiv_edge(storage, equiv_root, &canon_lhs, &canon_rhs)? {
        if existing.proof_blob() == proof_blob && existing.dep_cut_mask() == dep_cut_mask {
            let unchanged_root = equiv_root.cloned().ok_or_else(|| {
                world_err(
                    E_MERKLE_WORLD_BLOB_NOT_FOUND,
                    "existing EquivEdge cannot occur on empty equiv_root",
                )
            })?;
            return Ok(EquivEdgeReceipt {
                new_equiv_root: unchanged_root,
                edge_key,
                edge_blob_blake3: existing.edge_blob_blake3,
                lhs_spec: existing.lhs_spec,
                rhs_spec: existing.rhs_spec,
                proof_blob: existing.proof_blob,
                dep_cut_mask: existing.dep_cut_mask,
            });
        }
        return Err(world_err(
            E_MERKLE_WORLD_EQUIV_CONFLICT,
            format!(
                "conflicting EquivEdge already recorded for ({}, {})",
                canon_lhs.to_hex(),
                canon_rhs.to_hex()
            ),
        ));
    }

    let mut payload = Vec::with_capacity(104);
    payload.extend_from_slice(canon_lhs.as_bytes());
    payload.extend_from_slice(canon_rhs.as_bytes());
    payload.extend_from_slice(proof_blob.as_bytes());
    payload.extend_from_slice(&dep_cut_mask.to_le_bytes());

    let edge_blob_blake3 = store_nmd1_blob(storage, WorldNodeKind::EquivEdge, &payload)?;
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
    if lhs_spec == rhs_spec {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_CANDIDATE,
            "EquivEdge self-loop lookup (lhs_spec == rhs_spec) is invalid",
        ));
    }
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
    let record = decode_equiv_edge_for_key(&raw, &key, edge_blob_blake3)?;
    if &record.lhs_spec != canon_lhs || &record.rhs_spec != canon_rhs {
        return Err(world_err(
            E_MERKLE_WORLD_KEY_MISMATCH,
            "EquivEdge endpoints disagree with lookup key",
        ));
    }
    Ok(Some(record))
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
        if out.len() >= MAX_HAMT_REACHABLE_BLOBS {
            return Err(world_err(
                E_MERKLE_WORLD_LIMIT_EXCEEDED,
                format!(
                    "missing blob transfer plan exceeded MAX_HAMT_REACHABLE_BLOBS ({MAX_HAMT_REACHABLE_BLOBS})"
                ),
            ));
        }
        out.push(digest.clone());
    }
    Ok(())
}

struct DiffHamtState {
    visited_pairs: BTreeSet<(Option<Blake3Hex32>, Blake3Hex32)>,
    visited_remote_nodes: BTreeSet<Blake3Hex32>,
    seen_missing: BTreeSet<Blake3Hex32>,
    missing_blobs: Vec<Blake3Hex32>,
    nodes_visited: usize,
    subtrees_skipped: usize,
}

impl DiffHamtState {
    fn new() -> Self {
        Self {
            visited_pairs: BTreeSet::new(),
            visited_remote_nodes: BTreeSet::new(),
            seen_missing: BTreeSet::new(),
            missing_blobs: Vec::new(),
            nodes_visited: 0,
            subtrees_skipped: 0,
        }
    }
}

fn fetch_or_stage_remote_blob<L: SlotStoragePort, R: SlotStoragePort>(
    local_storage: &L,
    remote_storage: &R,
    digest: &Blake3Hex32,
    label: &str,
    state: &mut DiffHamtState,
) -> Result<Vec<u8>, StoreError> {
    match local_storage.get_blob(digest)? {
        Some(local_bytes) => {
            verify_blob_digest(digest, &local_bytes)?;
            Ok(local_bytes)
        }
        None => {
            let remote_bytes = fetch_verified_blob(remote_storage, digest, label)?;
            enqueue_if_missing_locally(
                local_storage,
                digest,
                &mut state.seen_missing,
                &mut state.missing_blobs,
            )?;
            Ok(remote_bytes)
        }
    }
}

fn diff_hamt_step<L, R, F>(
    local_storage: &L,
    local_node: Option<&Blake3Hex32>,
    remote_storage: &R,
    remote_node: &Blake3Hex32,
    domain: Option<WorldHamtDomain>,
    depth: usize,
    path: &mut [u8; MAX_HAMT_DEPTH],
    state: &mut DiffHamtState,
    verify_remote_npkg: &mut F,
) -> Result<(), StoreError>
where
    L: SlotStoragePort,
    R: SlotStoragePort,
    F: for<'a> FnMut(&'a [u8]) -> Result<NpkgV3Admitted<'a>, StoreError>,
{
    if depth > MAX_HAMT_DEPTH {
        return Err(world_err(
            E_MERKLE_WORLD_MAX_DEPTH,
            format!("HAMT diff exceeded MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
        ));
    }
    if local_node == Some(remote_node) {
        state.subtrees_skipped = state.subtrees_skipped.saturating_add(1);
        return Ok(());
    }
    if !state
        .visited_pairs
        .insert((local_node.cloned(), remote_node.clone()))
    {
        return Ok(());
    }
    if !state.visited_remote_nodes.insert(remote_node.clone()) {
        return Err(world_err(
            E_MERKLE_WORLD_INVALID_PATH,
            format!(
                "HAMT diamond-DAG shared node `{}` across distinct paths is forbidden",
                remote_node.to_hex()
            ),
        ));
    }
    if state.nodes_visited >= MAX_HAMT_REACHABLE_BLOBS {
        return Err(world_err(
            E_MERKLE_WORLD_LIMIT_EXCEEDED,
            format!(
                "HAMT diff nodes_visited exceeded MAX_HAMT_REACHABLE_BLOBS ({MAX_HAMT_REACHABLE_BLOBS})"
            ),
        ));
    }
    state.nodes_visited = state.nodes_visited.saturating_add(1);

    let remote_decoded = load_hamt_node(remote_storage, remote_node)?;
    enqueue_if_missing_locally(
        local_storage,
        remote_node,
        &mut state.seen_missing,
        &mut state.missing_blobs,
    )?;

    match remote_decoded {
        HamtNode::Leaf { key, val } => {
            validate_leaf_path_prefix(&key, &path[..depth])?;
            let val_bytes = fetch_or_stage_remote_blob(
                local_storage,
                remote_storage,
                &val,
                "HAMT leaf value",
                state,
            )?;
            if let Some(dom) = domain {
                match dom {
                    WorldHamtDomain::ParetoEgraph => {
                        let frontier = decode_pareto_frontier_for_key(&val_bytes, &key)?;
                        for cand in frontier {
                            let npkg_bytes = fetch_or_stage_remote_blob(
                                local_storage,
                                remote_storage,
                                &cand.npkg_blob_blake3,
                                "Pareto npkg v3",
                                state,
                            )?;
                            let proof_bytes = fetch_or_stage_remote_blob(
                                local_storage,
                                remote_storage,
                                &cand.proof_blob_blake3,
                                "proof",
                                state,
                            )?;
                            verify_pareto_candidate_against_npkg_and_proof_bytes(
                                &cand,
                                &npkg_bytes,
                                &proof_bytes,
                            )?;
                            if cand.is_proof_admitted()
                                || cand.admission_tier() == ParetoAdmissionTier::IntegrityAdmitted
                            {
                                let admitted = verify_remote_npkg(&npkg_bytes)?;
                                let metrics = ParetoCandidateMetrics {
                                    step_bound: cand.step_bound,
                                    ct_level: cand.ct_level,
                                    dep_cut_mask: cand.dep_cut_mask,
                                };
                                let local_candidate = if cand.is_proof_admitted() {
                                    AdmittedParetoCandidate::from_npkg_v3_admitted(
                                        &admitted,
                                        &npkg_bytes,
                                        metrics,
                                    )?
                                    .into_candidate()
                                } else {
                                    IntegrityAdmittedParetoCandidate::from_npkg_v3_admitted(
                                        &admitted,
                                        &npkg_bytes,
                                        metrics,
                                    )?
                                    .into_candidate()
                                };
                                if local_candidate != cand {
                                    return Err(world_err(
                                        E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
                                        "locally re-admitted Pareto candidate disagrees with remote Pareto frontier entry",
                                    ));
                                }
                            }
                        }
                    }
                    WorldHamtDomain::SpecSubgraph | WorldHamtDomain::EquivEdges => {
                        let transitive = match dom {
                            WorldHamtDomain::SpecSubgraph => {
                                extract_spec_subgraph_payloads(&val_bytes)?
                            }
                            WorldHamtDomain::EquivEdges => {
                                extract_equiv_edge_payloads(&key, &val, &val_bytes)?
                            }
                            WorldHamtDomain::ParetoEgraph => Vec::new(),
                        };
                        for dep in transitive {
                            match local_storage.get_blob(&dep.digest)? {
                                Some(local_bytes) => {
                                    verify_blob_digest(&dep.digest, &local_bytes)?;
                                    validate_transitive_payload_bytes(
                                        dep.kind,
                                        &local_bytes,
                                        &dep.digest,
                                    )?;
                                }
                                None => {
                                    verify_transitive_payload_in_storage(remote_storage, &dep)?;
                                    enqueue_if_missing_locally(
                                        local_storage,
                                        &dep.digest,
                                        &mut state.seen_missing,
                                        &mut state.missing_blobs,
                                    )?;
                                }
                            }
                        }
                    }
                }
            }
        }
        HamtNode::Internal {
            bitmap: r_bm,
            children: r_children,
        } => {
            if depth >= MAX_HAMT_DEPTH {
                return Err(world_err(
                    E_MERKLE_WORLD_MAX_DEPTH,
                    format!("HAMT internal node at MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
                ));
            }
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
                path[depth] = nib;
                diff_hamt_step(
                    local_storage,
                    l_child,
                    remote_storage,
                    r_child,
                    domain,
                    depth.saturating_add(1),
                    path,
                    state,
                    verify_remote_npkg,
                )?;
            }
        }
    }
    Ok(())
}

fn diff_hamt_roots_with_domain<L, R, F>(
    local_storage: &L,
    local_root: Option<&Blake3Hex32>,
    remote_storage: &R,
    remote_root: Option<&Blake3Hex32>,
    domain: Option<WorldHamtDomain>,
    verify_remote_npkg: &mut F,
) -> Result<MerkleDiffPlan, StoreError>
where
    L: SlotStoragePort,
    R: SlotStoragePort,
    F: for<'a> FnMut(&'a [u8]) -> Result<NpkgV3Admitted<'a>, StoreError>,
{
    let Some(r_root) = remote_root else {
        return Ok(MerkleDiffPlan {
            missing_blobs: Vec::new(),
            nodes_visited: 0,
            subtrees_skipped: 0,
        });
    };
    let mut state = DiffHamtState::new();
    let mut path = [0u8; MAX_HAMT_DEPTH];
    diff_hamt_step(
        local_storage,
        local_root,
        remote_storage,
        r_root,
        domain,
        0,
        &mut path,
        &mut state,
        verify_remote_npkg,
    )?;
    Ok(MerkleDiffPlan {
        missing_blobs: state.missing_blobs,
        nodes_visited: state.nodes_visited,
        subtrees_skipped: state.subtrees_skipped,
    })
}

fn reject_unadmitted_remote_npkg<'a>(
    _npkg_bytes: &'a [u8],
) -> Result<NpkgV3Admitted<'a>, StoreError> {
    Err(world_err(
        E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
        "remote peer cannot assert ProofAdmitted without local consumer NpkgV3Admitted re-admission",
    ))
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
    let mut reject = reject_unadmitted_remote_npkg;
    diff_hamt_roots_with_domain(
        local_storage,
        local_root,
        remote_storage,
        remote_root,
        None,
        &mut reject,
    )
}

/// Sealed receipt proving a peer world root was reconciled by transferring ONLY missing blobs
/// and verifying every blob's BLAKE3 digest via [`SlotStoragePort::put_blob_verified`].
///
/// ```compile_fail,E0451
/// use noble_store_core::core::Blake3Hex32;
/// use noble_store_core::merkle_world::{ReconcileReceipt, WorldRootSnapshot};
///
/// fn forge(h: Blake3Hex32, snap: WorldRootSnapshot) -> ReconcileReceipt {
///     ReconcileReceipt {
///         blobs_transferred: 0,
///         bytes_transferred: 0,
///         nodes_visited: 0,
///         subtrees_skipped: 1,
///         new_world_root: h,
///         new_generation: 1,
///         new_world_snapshot: snap,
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
    new_world_snapshot: WorldRootSnapshot,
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

    #[must_use]
    pub const fn new_world_snapshot(&self) -> &WorldRootSnapshot {
        &self.new_world_snapshot
    }
}

fn verify_mvcc_ancestry<L: SlotStoragePort, R: SlotStoragePort>(
    local: &L,
    local_snap: &WorldRootSnapshot,
    remote: &R,
    remote_snap: &WorldRootSnapshot,
) -> Result<Vec<Blake3Hex32>, StoreError> {
    if remote_snap.generation <= local_snap.generation {
        return Err(world_err(
            E_MERKLE_WORLD_MVCC_DOWNGRADE,
            format!(
                "refusing MVCC downgrade/equal generation: remote gen {} <= local gen {}",
                remote_snap.generation, local_snap.generation
            ),
        ));
    }
    let steps_needed = remote_snap.generation.saturating_sub(local_snap.generation);
    if steps_needed > (MAX_MVCC_ANCESTRY_STEPS as u64) {
        return Err(world_err(
            E_MERKLE_WORLD_LIMIT_EXCEEDED,
            format!(
                "MVCC ancestry gap ({steps_needed}) exceeds MAX_MVCC_ANCESTRY_STEPS ({MAX_MVCC_ANCESTRY_STEPS})"
            ),
        ));
    }

    let mut intermediate_parents: Vec<Blake3Hex32> = Vec::new();
    let mut visited: BTreeSet<Blake3Hex32> = BTreeSet::new();
    visited.insert(remote_snap.world_root_blake3.clone());
    let mut cur = remote_snap.clone();

    while cur.generation > local_snap.generation {
        let parent_hash = cur.parent_world_root.as_ref().ok_or_else(|| {
            world_err(
                E_MERKLE_WORLD_MVCC_DIVERGED,
                format!(
                    "remote world root {} (gen {}) terminated without anchoring to local root {} (gen {})",
                    remote_snap.world_root_blake3.to_hex(),
                    remote_snap.generation,
                    local_snap.world_root_blake3.to_hex(),
                    local_snap.generation
                ),
            )
        })?;
        if !visited.insert(parent_hash.clone()) {
            return Err(world_err(
                E_MERKLE_WORLD_MVCC_DIVERGED,
                "cycle detected in remote MVCC parent ancestry",
            ));
        }
        let expected_parent_gen = cur.generation.saturating_sub(1);
        if parent_hash == &local_snap.world_root_blake3 {
            if expected_parent_gen != local_snap.generation {
                return Err(world_err(
                    E_MERKLE_WORLD_MVCC_DIVERGED,
                    format!(
                        "parent generation discontinuity at local anchor: expected {}, got {}",
                        local_snap.generation, expected_parent_gen
                    ),
                ));
            }
            return Ok(intermediate_parents);
        }
        let parent_snap = if local.get_blob(parent_hash)?.is_some() {
            load_world_root(local, parent_hash)?
        } else {
            intermediate_parents.push(parent_hash.clone());
            load_world_root(remote, parent_hash)?
        };
        if parent_snap.generation != expected_parent_gen {
            return Err(world_err(
                E_MERKLE_WORLD_MVCC_DIVERGED,
                format!(
                    "non-contiguous MVCC parent generation: expected {}, got {}",
                    expected_parent_gen, parent_snap.generation
                ),
            ));
        }
        cur = parent_snap;
    }

    Err(world_err(
        E_MERKLE_WORLD_MVCC_DIVERGED,
        format!(
            "remote world root {} (gen {}) diverged from local root {} (gen {})",
            remote_snap.world_root_blake3.to_hex(),
            remote_snap.generation,
            local_snap.world_root_blake3.to_hex(),
            local_snap.generation
        ),
    ))
}

/// Reconcile `local` up to `remote_root` from `remote`, enforcing strict MVCC ancestry,
/// transferring ONLY missing blobs (including all transitive `.npkg` v3, proof, and `NFD1`
/// payloads), re-verifying every incoming `ProofAdmitted` Pareto candidate locally through the
/// consumer-owned `verify_remote_npkg` closure to obtain a live [`NpkgV3Admitted`] witness, and
/// verifying every blob fail-closed via [`SlotStoragePort::put_blob_verified`].
pub fn reconcile_world_from_peer_admitting<L, R, F>(
    local: &mut L,
    local_root: Option<&Blake3Hex32>,
    remote: &R,
    remote_root: &Blake3Hex32,
    mut verify_remote_npkg: F,
) -> Result<ReconcileReceipt, StoreError>
where
    L: SlotStoragePort,
    R: SlotStoragePort,
    F: for<'a> FnMut(&'a [u8]) -> Result<NpkgV3Admitted<'a>, StoreError>,
{
    let remote_snap = load_world_root(remote, remote_root)?;

    if local_root == Some(remote_root) && local.get_blob(remote_root)?.is_some() {
        let verified_local = load_world_root(local, remote_root)?;
        return Ok(ReconcileReceipt {
            blobs_transferred: 0,
            bytes_transferred: 0,
            nodes_visited: 0,
            subtrees_skipped: 1,
            new_world_root: verified_local.world_root_blake3.clone(),
            new_generation: verified_local.generation,
            new_world_snapshot: verified_local,
        });
    }

    let local_snap = match local_root {
        Some(lr) => Some(load_world_root(local, lr)?),
        None => None,
    };

    let intermediate_parents = match &local_snap {
        Some(ls) => verify_mvcc_ancestry(local, ls, remote, &remote_snap)?,
        None => Vec::new(),
    };

    let mut seen = BTreeSet::new();
    let mut transfer_order = Vec::new();
    let mut nodes_visited = 0usize;
    let mut subtrees_skipped = 0usize;

    let tree_specs = [
        (
            WorldHamtDomain::SpecSubgraph,
            local_snap
                .as_ref()
                .and_then(|s| s.spec_subgraph_root.as_ref()),
            remote_snap.spec_subgraph_root.as_ref(),
        ),
        (
            WorldHamtDomain::ParetoEgraph,
            local_snap
                .as_ref()
                .and_then(|s| s.pareto_egraph_root.as_ref()),
            remote_snap.pareto_egraph_root.as_ref(),
        ),
        (
            WorldHamtDomain::EquivEdges,
            local_snap
                .as_ref()
                .and_then(|s| s.equiv_edges_root.as_ref()),
            remote_snap.equiv_edges_root.as_ref(),
        ),
    ];

    for (domain, l_tree, r_tree) in tree_specs {
        let plan = diff_hamt_roots_with_domain(
            local,
            l_tree,
            remote,
            r_tree,
            Some(domain),
            &mut verify_remote_npkg,
        )?;
        nodes_visited = nodes_visited.saturating_add(plan.nodes_visited);
        subtrees_skipped = subtrees_skipped.saturating_add(plan.subtrees_skipped);
        for digest in plan.missing_blobs {
            if seen.insert(digest.clone()) {
                if transfer_order.len() >= MAX_HAMT_REACHABLE_BLOBS {
                    return Err(world_err(
                        E_MERKLE_WORLD_LIMIT_EXCEEDED,
                        format!(
                            "reconcile transfer set exceeded MAX_HAMT_REACHABLE_BLOBS ({MAX_HAMT_REACHABLE_BLOBS})"
                        ),
                    ));
                }
                transfer_order.push(digest);
            }
        }
    }

    if let Some(ref vein_blob) = remote_snap.vein_promotions_blob {
        if local.get_blob(vein_blob)?.is_none() {
            verify_blob_exists(remote, vein_blob, "vein_promotions_blob")?;
            enqueue_if_missing_locally(local, vein_blob, &mut seen, &mut transfer_order)?;
        }
    }

    for parent_digest in intermediate_parents.into_iter().rev() {
        enqueue_if_missing_locally(local, &parent_digest, &mut seen, &mut transfer_order)?;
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
        new_world_root: verified_after.world_root_blake3.clone(),
        new_generation: verified_after.generation,
        new_world_snapshot: verified_after,
    })
}

/// Reconcile `local` up to `remote_root` from `remote` without a local consumer admission policy.
///
/// Refuses fail-closed (`E_MERKLE_WORLD_UNADMITTED_CANDIDATE`) any differing remote Pareto
/// frontier containing a [`ParetoAdmissionTier::ProofAdmitted`] candidate: untrusted peers CANNOT
/// assert `ProofAdmitted` over wire bytes without local consumer [`NpkgV3Admitted`] re-admission
/// via [`reconcile_world_from_peer_admitting`].
pub fn reconcile_world_from_peer<L: SlotStoragePort, R: SlotStoragePort>(
    local: &mut L,
    local_root: Option<&Blake3Hex32>,
    remote: &R,
    remote_root: &Blake3Hex32,
) -> Result<ReconcileReceipt, StoreError> {
    reconcile_world_from_peer_admitting(
        local,
        local_root,
        remote,
        remote_root,
        reject_unadmitted_remote_npkg,
    )
}
