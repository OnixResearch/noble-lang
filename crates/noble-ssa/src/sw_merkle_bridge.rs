#![forbid(unsafe_code)]
//! Unified `StoreWorld` → `noble-merkle-ssa/v1` Hash-Graph Bridge (`sw_merkle_bridge`).
//!
//! Unifies `StoreWorldSsaProgram` into alpha-normalized, name-free, file-free canonical BLAKE3
//! Merkle DAG bytes (`noble-merkle-ssa/v1`, node tag `'W'` / `store_world_v2`):
//! - Function names, variable/parameter names, comments, source file paths, Lean module names,
//!   and raw target machine bytes are STRICTLY EXCLUDED from the canonical byte stream and
//!   `merkle_blake3`.
//! - `call` and `call_sw` targets hash strictly by callee `SwImportId` / canonical callee BLAKE3
//!   hash (ignoring any human diagnostic `@label`).
//! - All human-readable symbol names, export aliases, callee diagnostic labels, and optional
//!   source-path hints live strictly in [`ExportAliasSideTable`], outside the Merkle hash.
//!
//! TCB invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO subprocess spawning or compiler invocations.
//! - Exhaustive struct destructuring (ZERO `..` wildcards) across all digest/encoding functions.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::nssa_call_ir::{
    Blake3Hex, CallError, CalleeOrigin, ResolvedCallee,
};
use crate::nssa_merkle::{blake3_domain_raw, hex_encode, MERKLE_SCHEMA};
use crate::nssa_store_world_ir::{
    ResolvedStoreWorldCallee, ResolvedSwImport, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent,
};

/// Canonical node kind tag inside the unified `noble-merkle-ssa/v1` hash graph.
pub const SW_MERKLE_NODE_KIND: &str = "store_world_v2";

/// Domain separation tag for unified `StoreWorld` Merkle node digests.
pub const SW_MERKLE_V2_DOMAIN: &str = "noble-merkle-ssa/v1:store-world/v2";

/// Domain separation tag for canonical `StoreWorldEntryPre` sub-node digests.
pub const SW_MERKLE_ENTRY_PRE_DOMAIN: &str = "noble-merkle-ssa/v1:store-world-entry-pre/v2";

/// Domain separation tag for canonical `StoreWorldStmt` body sub-node digests.
pub const SW_MERKLE_BODY_DOMAIN: &str = "noble-merkle-ssa/v1:store-world-body/v2";

/// Schema tag for the outer human-name side-table (strictly outside the Merkle hash).
pub const EXPORT_ALIAS_SIDE_TABLE_SCHEMA: &str = "noble-export-alias-side-table/v1";

const MAGIC_HEADER: &[u8] = b"noble-merkle-ssa/v1\0";
const TAG_NODE_STORE_WORLD_V2: u8 = 0x57; // 'W' (distinct from 'S', 'E', 'C' in nssa_merkle)
const SW_MERKLE_FORMAT_VERSION: u16 = 2;

const TAG_EDGE_BUILTIN: u8 = 0x01;
const TAG_EDGE_SW_IMPORT: u8 = 0x02;
const TAG_EDGE_SW_CALLEE: u8 = 0x03;

const TAG_STMT_NOP: u8 = 0x00;
const TAG_STMT_SET_CONST: u8 = 0x01;
const TAG_STMT_COPY: u8 = 0x02;
const TAG_STMT_BIN_OP: u8 = 0x03;
const TAG_STMT_LOAD: u8 = 0x04;
const TAG_STMT_LOAD_BE: u8 = 0x05;
const TAG_STMT_STORE: u8 = 0x06;
const TAG_STMT_STORE_BE: u8 = 0x07;
const TAG_STMT_CALL: u8 = 0x08;
const TAG_STMT_IF_NZ: u8 = 0x09;
const TAG_STMT_FOR_LOOP: u8 = 0x0A;
const TAG_STMT_PAIR: u8 = 0x0B;
const TAG_STMT_CALL_SW: u8 = 0x0C;
const TAG_STMT_BREAK_IF: u8 = 0x0D;

/// Name-free, target-byte-free canonical callee edge committed into [`StoreWorldMerkleNode`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "edge_kind", rename_all = "snake_case")]
pub enum StoreWorldMerkleEdge {
    Builtin {
        callee_idx: usize,
        builtin_kind_tag: u8,
        callee_ssa_blake3: Blake3Hex,
    },
    SwImport {
        callee_idx: usize,
        depth: usize,
        arity: usize,
        import_id_blake3: Blake3Hex,
        entry_pre_blake3: Blake3Hex,
    },
    SwCallee {
        callee_idx: usize,
        depth: usize,
        arity: usize,
        callee_ssa_blake3: Blake3Hex,
        entry_pre_blake3: Blake3Hex,
    },
}

impl StoreWorldMerkleEdge {
    pub const fn callee_idx(&self) -> usize {
        match self {
            Self::Builtin { callee_idx, .. }
            | Self::SwImport { callee_idx, .. }
            | Self::SwCallee { callee_idx, .. } => *callee_idx,
        }
    }
}

/// Outer human-name & export-alias side-table — strictly EXCLUDED from the Merkle hash.
///
/// Maps human export names (e.g., C symbol aliases) to canonical `merkle_blake3` node hashes,
/// and preserves non-semantic diagnostic labels / optional source path hints for tooling only.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExportAliasSideTable {
    pub schema: String,
    pub root_export_alias: String,
    pub aliases: BTreeMap<String, Blake3Hex>,
    pub callee_diagnostic_labels: BTreeMap<usize, String>,
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub source_path_hint: Option<String>,
}

/// Unified `noble-merkle-ssa/v1` Merkle DAG node for a [`StoreWorldSsaProgram`].
///
/// `merkle_blake3` commits strictly to `canonical_bytes_hex` (alpha-normalized slots, preconditions,
/// hash-addressed callee edges, and statement tree — ZERO human names, ZERO comments, ZERO file
/// paths, ZERO target machine bytes). `export_alias_side_table` lives strictly outside the hash.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreWorldMerkleNode {
    pub schema: String,
    pub node_kind: String,
    pub merkle_blake3: Blake3Hex,
    pub entry_pre_blake3: Blake3Hex,
    pub body_blake3: Blake3Hex,
    pub arity: usize,
    pub num_slots: usize,
    pub ret_slot: usize,
    pub callee_edges: Vec<StoreWorldMerkleEdge>,
    pub canonical_bytes_hex: String,
    pub export_alias_side_table: ExportAliasSideTable,
}

impl StoreWorldMerkleNode {
    /// Recompute `merkle_blake3` strictly from `canonical_bytes_hex` AND verify that every
    /// structured header field (`arity`, `num_slots`, `ret_slot`, `entry_pre_blake3`,
    /// `callee_edges`, `body_blake3`) matches the exact canonical bytes and body hash.
    pub fn verify_digest(&self) -> Result<(), CallError> {
        let Self {
            schema,
            node_kind,
            merkle_blake3,
            entry_pre_blake3,
            body_blake3,
            arity,
            num_slots,
            ret_slot,
            callee_edges,
            canonical_bytes_hex,
            export_alias_side_table: _,
        } = self;

        if schema != MERKLE_SCHEMA {
            return Err(CallError::new(
                "E_SW_MERKLE_SCHEMA",
                format!("unexpected Merkle node schema `{schema}` (expected `{MERKLE_SCHEMA}`)"),
            ));
        }
        if node_kind != SW_MERKLE_NODE_KIND {
            return Err(CallError::new(
                "E_SW_MERKLE_KIND",
                format!(
                    "unexpected Merkle node_kind `{node_kind}` (expected `{SW_MERKLE_NODE_KIND}`)"
                ),
            ));
        }
        let raw = decode_hex_bytes(canonical_bytes_hex)?;

        // Re-encode the exact canonical header from the structured fields and verify `raw` starts
        // with it, then verify `body_blake3` matches the trailing body byte slice!
        let mut expected_header = Vec::with_capacity(128);
        expected_header.extend_from_slice(MAGIC_HEADER);
        expected_header.push(TAG_NODE_STORE_WORLD_V2);
        expected_header.extend_from_slice(&SW_MERKLE_FORMAT_VERSION.to_le_bytes());
        push_checked_u32(*arity, "arity", &mut expected_header)?;
        push_checked_u32(*num_slots, "num_slots", &mut expected_header)?;
        push_checked_u32(*ret_slot, "ret_slot", &mut expected_header)?;
        expected_header.extend_from_slice(&decode_blake3_32(entry_pre_blake3)?);
        push_checked_u32(callee_edges.len(), "callee_edges.len", &mut expected_header)?;
        for edge in callee_edges {
            encode_merkle_edge(edge, &mut expected_header)?;
        }
        let expected_body_raw = decode_blake3_32(body_blake3)?;
        expected_header.extend_from_slice(&expected_body_raw);

        if !raw.starts_with(&expected_header) {
            return Err(CallError::new(
                "E_SW_MERKLE_HEADER_MISMATCH",
                "StoreWorldMerkleNode structured header fields disagree with canonical_bytes_hex"
                    .to_string(),
            ));
        }
        let body_slice = &raw[expected_header.len()..];
        if body_slice.is_empty() {
            return Err(CallError::new(
                "E_SW_MERKLE_BODY_DIGEST_MISMATCH",
                "StoreWorldMerkleNode canonical_bytes_hex has empty body slice".to_string(),
            ));
        }
        let recomputed_body = blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, body_slice);
        if recomputed_body != expected_body_raw {
            return Err(CallError::new(
                "E_SW_MERKLE_BODY_DIGEST_MISMATCH",
                format!(
                    "StoreWorldMerkleNode body_blake3 mismatch (recorded={body_blake3}, recomputed={})",
                    hex_encode(&recomputed_body)
                ),
            ));
        }

        let expected = hex_encode(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &raw));
        if expected != merkle_blake3.as_str() {
            return Err(CallError::new(
                "E_SW_MERKLE_DIGEST_MISMATCH",
                format!(
                    "StoreWorldMerkleNode merkle_blake3 mismatch (recorded={merkle_blake3}, recomputed={expected})"
                ),
            ));
        }
        Ok(())
    }
}

fn push_checked_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), CallError> {
    let narrow = u32::try_from(val).map_err(|_| {
        CallError::new(
            "E_SW_MERKLE_OVERFLOW",
            format!("StoreWorld Merkle encoding `{label}`={val} exceeds u32::MAX"),
        )
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, CallError> {
    if !hex.len().is_multiple_of(2) {
        return Err(CallError::new(
            "E_SW_MERKLE_HEX",
            format!("odd hex string length {}", hex.len()),
        ));
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0usize;
    while i < bytes.len() {
        let hi = decode_nibble(bytes[i])?;
        let lo = decode_nibble(bytes[i.saturating_add(1)])?;
        out.push((hi << 4) | lo);
        i = i.saturating_add(2);
    }
    Ok(out)
}

fn decode_nibble(b: u8) -> Result<u8, CallError> {
    match b {
        b'0'..=b'9' => Ok(b.saturating_sub(b'0')),
        b'a'..=b'f' => Ok((b.saturating_sub(b'a')).saturating_add(10)),
        b'A'..=b'F' => Ok((b.saturating_sub(b'A')).saturating_add(10)),
        _ => Err(CallError::new(
            "E_SW_MERKLE_HEX",
            format!("non-hex byte 0x{b:02x}"),
        )),
    }
}

fn decode_blake3_32(hex: &Blake3Hex) -> Result<[u8; 32], CallError> {
    let raw = decode_hex_bytes(hex.as_str())?;
    let arr: [u8; 32] = raw.try_into().map_err(|_| {
        CallError::new(
            "E_SW_MERKLE_HEX",
            format!("expected 32-byte BLAKE3 digest, got `{hex}`"),
        )
    })?;
    Ok(arr)
}

fn encode_entry_pre_bytes(pre: &StoreWorldEntryPre) -> Result<Vec<u8>, CallError> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;

    let mut out = Vec::with_capacity(128);
    out.push(u8::from(*has_world_token));

    push_checked_u32(readable_const.len(), "readable_const.len", &mut out)?;
    for &(arg_idx, len) in readable_const {
        push_checked_u32(arg_idx, "readable_const.arg", &mut out)?;
        out.extend_from_slice(&len.to_le_bytes());
    }

    push_checked_u32(writable_const.len(), "writable_const.len", &mut out)?;
    for &(arg_idx, len) in writable_const {
        push_checked_u32(arg_idx, "writable_const.arg", &mut out)?;
        out.extend_from_slice(&len.to_le_bytes());
    }

    push_checked_u32(readable_slices.len(), "readable_slices.len", &mut out)?;
    for &(ptr_arg, len_arg, max_len) in readable_slices {
        push_checked_u32(ptr_arg, "readable_slices.ptr_arg", &mut out)?;
        push_checked_u32(len_arg, "readable_slices.len_arg", &mut out)?;
        out.extend_from_slice(&max_len.to_le_bytes());
    }

    push_checked_u32(writable_tables.len(), "writable_tables.len", &mut out)?;
    for table in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = table;
        push_checked_u32(*ptr_arg, "writable_tables.ptr_arg", &mut out)?;
        push_checked_u32(*cap_arg, "writable_tables.cap_arg", &mut out)?;
        out.extend_from_slice(&elem_stride.to_le_bytes());
        out.extend_from_slice(&max_cap.to_le_bytes());
    }

    push_checked_u32(arg_bounds.len(), "arg_bounds.len", &mut out)?;
    for &(arg_idx, lo, hi) in arg_bounds {
        push_checked_u32(arg_idx, "arg_bounds.arg", &mut out)?;
        out.extend_from_slice(&lo.to_le_bytes());
        out.extend_from_slice(&hi.to_le_bytes());
    }

    Ok(out)
}

fn hash_entry_pre(pre: &StoreWorldEntryPre) -> Result<([u8; 32], Blake3Hex), CallError> {
    let bytes = encode_entry_pre_bytes(pre)?;
    let raw = blake3_domain_raw(SW_MERKLE_ENTRY_PRE_DOMAIN, &bytes);
    let hex = Blake3Hex::parse(&hex_encode(&raw))?;
    Ok((raw, hex))
}

fn encode_merkle_edge(edge: &StoreWorldMerkleEdge, out: &mut Vec<u8>) -> Result<(), CallError> {
    match edge {
        StoreWorldMerkleEdge::Builtin {
            callee_idx,
            builtin_kind_tag,
            callee_ssa_blake3,
        } => {
            out.push(TAG_EDGE_BUILTIN);
            push_checked_u32(*callee_idx, "edge.builtin.callee_idx", out)?;
            out.push(*builtin_kind_tag);
            out.extend_from_slice(&decode_blake3_32(callee_ssa_blake3)?);
        }
        StoreWorldMerkleEdge::SwImport {
            callee_idx,
            depth,
            arity,
            import_id_blake3,
            entry_pre_blake3,
        } => {
            out.push(TAG_EDGE_SW_IMPORT);
            push_checked_u32(*callee_idx, "edge.sw_import.callee_idx", out)?;
            push_checked_u32(*depth, "edge.sw_import.depth", out)?;
            push_checked_u32(*arity, "edge.sw_import.arity", out)?;
            out.extend_from_slice(&decode_blake3_32(import_id_blake3)?);
            out.extend_from_slice(&decode_blake3_32(entry_pre_blake3)?);
        }
        StoreWorldMerkleEdge::SwCallee {
            callee_idx,
            depth,
            arity,
            callee_ssa_blake3,
            entry_pre_blake3,
        } => {
            out.push(TAG_EDGE_SW_CALLEE);
            push_checked_u32(*callee_idx, "edge.sw_callee.callee_idx", out)?;
            push_checked_u32(*depth, "edge.sw_callee.depth", out)?;
            push_checked_u32(*arity, "edge.sw_callee.arity", out)?;
            out.extend_from_slice(&decode_blake3_32(callee_ssa_blake3)?);
            out.extend_from_slice(&decode_blake3_32(entry_pre_blake3)?);
        }
    }
    Ok(())
}

fn encode_stmt_merkle_v2(
    stmt: &StoreWorldStmt,
    edges_by_idx: &BTreeMap<usize, StoreWorldMerkleEdge>,
    out: &mut Vec<u8>,
) -> Result<(), CallError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(TAG_STMT_NOP),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(TAG_STMT_SET_CONST);
            push_checked_u32(*dst, "set_const.dst", out)?;
            out.extend_from_slice(&imm.to_le_bytes());
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push(TAG_STMT_COPY);
            push_checked_u32(*dst, "copy.dst", out)?;
            push_checked_u32(*src, "copy.src", out)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(TAG_STMT_BIN_OP);
            out.push(op.canonical_tag());
            push_checked_u32(*dst, "bin_op.dst", out)?;
            push_checked_u32(*lhs, "bin_op.lhs", out)?;
            push_checked_u32(*rhs, "bin_op.rhs", out)?;
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(TAG_STMT_LOAD);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*dst, "load.dst", out)?;
            push_checked_u32(*base, "load.base", out)?;
            push_checked_u32(*idx, "load.idx", out)?;
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push(TAG_STMT_LOAD_BE);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*dst, "load_be.dst", out)?;
            push_checked_u32(*base, "load_be.base", out)?;
            push_checked_u32(*idx, "load_be.idx", out)?;
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(TAG_STMT_STORE);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*base, "store.base", out)?;
            push_checked_u32(*idx, "store.idx", out)?;
            push_checked_u32(*val, "store.val", out)?;
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push(TAG_STMT_STORE_BE);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*base, "store_be.base", out)?;
            push_checked_u32(*idx, "store_be.idx", out)?;
            push_checked_u32(*val, "store_be.val", out)?;
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash: _,
            args,
        } => {
            let Some(StoreWorldMerkleEdge::Builtin {
                callee_idx: edge_idx,
                builtin_kind_tag,
                callee_ssa_blake3,
            }) = edges_by_idx.get(callee_idx)
            else {
                return Err(CallError::new(
                    "E_SW_MERKLE_UNKNOWN_CALLEE",
                    format!("call references unknown or non-builtin callee_idx {callee_idx}"),
                ));
            };
            out.push(TAG_STMT_CALL);
            push_checked_u32(*dst, "call.dst", out)?;
            push_checked_u32(*edge_idx, "call.callee_idx", out)?;
            out.push(*builtin_kind_tag);
            out.extend_from_slice(&decode_blake3_32(callee_ssa_blake3)?);
            push_checked_u32(args.len(), "call.args.len", out)?;
            for &a in args {
                push_checked_u32(a, "call.arg", out)?;
            }
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push(TAG_STMT_CALL_SW);
            push_checked_u32(*dst, "call_sw.dst", out)?;
            push_checked_u32(*callee_idx, "call_sw.callee_idx", out)?;
            match edges_by_idx.get(callee_idx) {
                Some(StoreWorldMerkleEdge::SwImport {
                    callee_idx: _,
                    depth: _,
                    arity: _,
                    import_id_blake3,
                    entry_pre_blake3: _,
                }) => {
                    if callee_hash != import_id_blake3 {
                        return Err(CallError::new(
                            "E_SW_MERKLE_CALLEE_HASH_MISMATCH",
                            format!(
                                "call_sw callee_idx {callee_idx} callee_hash `{callee_hash}` != SwImportId `{import_id_blake3}`"
                            ),
                        ));
                    }
                    out.push(TAG_EDGE_SW_IMPORT);
                    out.extend_from_slice(&decode_blake3_32(import_id_blake3)?);
                }
                Some(StoreWorldMerkleEdge::SwCallee {
                    callee_idx: _,
                    depth: _,
                    arity: _,
                    callee_ssa_blake3,
                    entry_pre_blake3: _,
                }) => {
                    out.push(TAG_EDGE_SW_CALLEE);
                    out.extend_from_slice(&decode_blake3_32(callee_ssa_blake3)?);
                }
                Some(StoreWorldMerkleEdge::Builtin { .. }) | None => {
                    return Err(CallError::new(
                        "E_SW_MERKLE_UNKNOWN_CALLEE",
                        format!("call_sw references unknown StoreWorld callee_idx {callee_idx}"),
                    ));
                }
            }
            push_checked_u32(args.len(), "call_sw.args.len", out)?;
            for &a in args {
                push_checked_u32(a, "call_sw.arg", out)?;
            }
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(TAG_STMT_IF_NZ);
            push_checked_u32(*cond, "if_nz.cond", out)?;
            encode_stmt_merkle_v2(then_body, edges_by_idx, out)?;
            encode_stmt_merkle_v2(else_body, edges_by_idx, out)?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push(TAG_STMT_FOR_LOOP);
            push_checked_u32(*count_slot, "for_loop.count_slot", out)?;
            push_checked_u32(*iter_slot, "for_loop.iter_slot", out)?;
            encode_stmt_merkle_v2(body, edges_by_idx, out)?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push(TAG_STMT_BREAK_IF);
            push_checked_u32(*cond_slot, "break_if.cond_slot", out)?;
        }
        StoreWorldStmt::Pair(lhs, rhs) => {
            out.push(TAG_STMT_PAIR);
            encode_stmt_merkle_v2(lhs, edges_by_idx, out)?;
            encode_stmt_merkle_v2(rhs, edges_by_idx, out)?;
        }
    }
    Ok(())
}

/// Unify a [`StoreWorldSsaProgram`] into the canonical alpha-normalized, name-free, file-free
/// `noble-merkle-ssa/v1` hash graph, attaching human names strictly in [`ExportAliasSideTable`].
pub fn hash_store_world_as_merkle_v2(
    prog: &StoreWorldSsaProgram,
) -> Result<StoreWorldMerkleNode, CallError> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}

/// Same as [`hash_store_world_as_merkle_v2`], recording an optional non-hashed `source_path_hint`
/// strictly in [`ExportAliasSideTable`] (guaranteed zero effect on `merkle_blake3`).
pub fn hash_store_world_as_merkle_v2_with_alias(
    prog: &StoreWorldSsaProgram,
    source_path_hint: Option<&str>,
) -> Result<StoreWorldMerkleNode, CallError> {
    let (entry_pre_raw, entry_pre_blake3) = hash_entry_pre(prog.entry_pre())?;

    let mut edges_by_idx: BTreeMap<usize, StoreWorldMerkleEdge> = BTreeMap::new();
    for c in prog.callees() {
        let ResolvedCallee {
            callee_idx,
            origin,
            depth: _,
            canonical_name,
            ssa_blake3,
            raw_text_blake3: _,
            text_blake3: _,
            lean_contract_ident: _,
            arity: _,
            static_stack_bytes: _,
            text_bytes: _,
            body_subranges: _,
            contract_blake3: _,
            contract_max_stack_bytes: _,
            isa_required: _,
        } = c;

        let builtin_kind_tag = match origin {
            CalleeOrigin::Builtin { kind } => kind.canonical_tag(),
            CalleeOrigin::CertifiedCaller { .. } => {
                return Err(CallError::new(
                    "E_SW_MERKLE_CALLEE_ORIGIN",
                    format!(
                        "non-builtin callee `{canonical_name}` in StoreWorld built-in callees list"
                    ),
                ));
            }
        };
        let edge = StoreWorldMerkleEdge::Builtin {
            callee_idx: *callee_idx,
            builtin_kind_tag,
            callee_ssa_blake3: Blake3Hex::parse(ssa_blake3)?,
        };
        if edges_by_idx.insert(*callee_idx, edge).is_some() {
            return Err(CallError::new(
                "E_SW_MERKLE_DUPLICATE_CALLEE_IDX",
                format!("duplicate callee_idx {callee_idx} in StoreWorldMerkleNode"),
            ));
        }
    }

    for imp in prog.sw_imports() {
        let ResolvedSwImport {
            callee_idx,
            diagnostic_label: _,
            import_id_hex,
            depth,
            arity,
            static_stack_bytes: _,
            isa_required: _,
            entry_pre,
        } = imp;
        let (_, imp_pre_b3) = hash_entry_pre(entry_pre)?;
        let edge = StoreWorldMerkleEdge::SwImport {
            callee_idx: *callee_idx,
            depth: *depth,
            arity: *arity,
            import_id_blake3: import_id_hex.clone(),
            entry_pre_blake3: imp_pre_b3,
        };
        if edges_by_idx.insert(*callee_idx, edge).is_some() {
            return Err(CallError::new(
                "E_SW_MERKLE_DUPLICATE_CALLEE_IDX",
                format!("duplicate callee_idx {callee_idx} in StoreWorldMerkleNode"),
            ));
        }
    }

    for swc in prog.sw_callees() {
        let ResolvedStoreWorldCallee {
            callee_idx,
            canonical_name: _,
            depth,
            arity,
            frame_bytes: _,
            static_stack_bytes: _,
            isa_required: _,
            ssa_blake3,
            raw_text_blake3: _,
            text_blake3: _,
            text_bytes: _,
            entry_pre,
            lean_module: _,
            lean_callee_fn: _,
            lean_contract_theorem: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
        } = swc;
        let (_, swc_pre_b3) = hash_entry_pre(entry_pre)?;
        let edge = StoreWorldMerkleEdge::SwCallee {
            callee_idx: *callee_idx,
            depth: *depth,
            arity: *arity,
            callee_ssa_blake3: ssa_blake3.clone(),
            entry_pre_blake3: swc_pre_b3,
        };
        if edges_by_idx.insert(*callee_idx, edge).is_some() {
            return Err(CallError::new(
                "E_SW_MERKLE_DUPLICATE_CALLEE_IDX",
                format!("duplicate callee_idx {callee_idx} in StoreWorldMerkleNode"),
            ));
        }
    }

    let callee_diagnostic_labels: BTreeMap<usize, String> = prog
        .callees()
        .iter()
        .map(|c| (c.callee_idx, c.canonical_name.clone()))
        .chain(prog.sw_imports().iter().map(|imp| (imp.callee_idx, imp.diagnostic_label.clone())))
        .chain(prog.sw_callees().iter().map(|swc| (swc.callee_idx, swc.canonical_name.clone())))
        .collect();

    let callee_edges: Vec<StoreWorldMerkleEdge> = edges_by_idx.values().cloned().collect();

    let mut body_bytes = Vec::with_capacity(256);
    encode_stmt_merkle_v2(prog.body(), &edges_by_idx, &mut body_bytes)?;
    let body_raw = blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, &body_bytes);
    let body_blake3 = Blake3Hex::parse(&hex_encode(&body_raw))?;

    let mut canonical_bytes = Vec::with_capacity(usize::saturating_add(256, body_bytes.len()));
    canonical_bytes.extend_from_slice(MAGIC_HEADER);
    canonical_bytes.push(TAG_NODE_STORE_WORLD_V2);
    canonical_bytes.extend_from_slice(&SW_MERKLE_FORMAT_VERSION.to_le_bytes());
    push_checked_u32(prog.arity(), "arity", &mut canonical_bytes)?;
    push_checked_u32(prog.num_slots(), "num_slots", &mut canonical_bytes)?;
    push_checked_u32(prog.ret_slot(), "ret_slot", &mut canonical_bytes)?;
    canonical_bytes.extend_from_slice(&entry_pre_raw);
    push_checked_u32(callee_edges.len(), "callee_edges.len", &mut canonical_bytes)?;
    for edge in &callee_edges {
        encode_merkle_edge(edge, &mut canonical_bytes)?;
    }
    canonical_bytes.extend_from_slice(&body_raw);
    canonical_bytes.extend_from_slice(&body_bytes);

    let merkle_raw = blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &canonical_bytes);
    let merkle_blake3 = Blake3Hex::parse(&hex_encode(&merkle_raw))?;

    let mut aliases = BTreeMap::new();
    aliases.insert(prog.fn_name().to_string(), merkle_blake3.clone());
    let export_alias_side_table = ExportAliasSideTable {
        schema: EXPORT_ALIAS_SIDE_TABLE_SCHEMA.to_string(),
        root_export_alias: prog.fn_name().to_string(),
        aliases,
        callee_diagnostic_labels,
        source_path_hint: source_path_hint.map(ToString::to_string),
    };

    let node = StoreWorldMerkleNode {
        schema: MERKLE_SCHEMA.to_string(),
        node_kind: SW_MERKLE_NODE_KIND.to_string(),
        merkle_blake3,
        entry_pre_blake3,
        body_blake3,
        arity: prog.arity(),
        num_slots: prog.num_slots(),
        ret_slot: prog.ret_slot(),
        callee_edges,
        canonical_bytes_hex: hex_encode(&canonical_bytes),
        export_alias_side_table,
    };
    node.verify_digest()?;
    Ok(node)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nssa_call_ir::CalleeRegistry;
    use crate::nssa_store_world_ir::{
        parse_store_world_ssa, parse_store_world_ssa_with_exact_imports,
    };
    use crate::os_roles::{
        ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitProductionSpec,
        PortableSwContract,
    };

    fn test_contract(name: &str, prog: &StoreWorldSsaProgram) -> PortableSwContract {
        let spec_hex = blake3::hash(name.as_bytes()).to_hex().to_string();
        PortableSwContract {
            spec_id: Blake3Hex::parse(&spec_hex).expect("spec_id"),
            contract_name: name.to_string(),
            arity: prog.arity(),
            param_kinds: vec![
                ParamContractKind::WritableBuffer { byte_len: 16 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ],
            entry_pre: prog.entry_pre().clone(),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
        }
    }

    #[test]
    fn merkle_v2_invariant_under_fn_var_comment_and_path_renames() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src_a = r#"
// Original human-readable version
@pre readable_const 0 64
@pre writable_const 1 64
fn alpha_gate(buf.u8 %req, buf.u8 %out, %len: i64, %flags: i64) -> i64 {
  %c0 = const 0
  %c7 = const 7
  %b = buf.load.u8 %req, %c0
  %acc = i64.xor %b, %flags
  %res = i64.add %acc, %c7
  buf.store.u64 %out, %c0, %res
  ret %res
}
"#;
        let src_b = r#"
// Completely different comments, whitespace, function name, and variable names!
// Moved to another directory/file path as well.
@pre readable_const 0 64
@pre writable_const 1 64
fn renamed_symbol_xyz_999(buf.u8 %p0, buf.u8 %p1, %n2: i64, %f3: i64) -> i64 {
  %k_zero = const 0
  %k_seven = const 7
  %loaded_byte = buf.load.u8 %p0, %k_zero
  %xored_val = i64.xor %loaded_byte, %f3
  %final_answer = i64.add %xored_val, %k_seven
  buf.store.u64 %p1, %k_zero, %final_answer
  ret %final_answer
}
"#;

        let prog_a = parse_store_world_ssa(src_a, &reg).expect("parse src_a");
        let prog_b = parse_store_world_ssa(src_b, &reg).expect("parse src_b");

        let node_a = hash_store_world_as_merkle_v2_with_alias(
            &prog_a,
            Some("kernels/gatekeeper/alpha_gate.nssa"),
        )
        .expect("hash prog_a");
        let node_b = hash_store_world_as_merkle_v2_with_alias(
            &prog_b,
            Some("other/nested/path/renamed_symbol.nssa"),
        )
        .expect("hash prog_b");

        assert_eq!(node_a.merkle_blake3, node_b.merkle_blake3);
        assert_eq!(node_a.canonical_bytes_hex, node_b.canonical_bytes_hex);
        assert_eq!(node_a.entry_pre_blake3, node_b.entry_pre_blake3);
        assert_eq!(node_a.body_blake3, node_b.body_blake3);

        // Human names live strictly in ExportAliasSideTable outside the Merkle hash.
        assert_eq!(node_a.export_alias_side_table.root_export_alias, "alpha_gate");
        assert_eq!(
            node_b.export_alias_side_table.root_export_alias,
            "renamed_symbol_xyz_999"
        );
        assert_eq!(
            node_a.export_alias_side_table.aliases.get("alpha_gate"),
            Some(&node_a.merkle_blake3)
        );
        assert_eq!(
            node_b
                .export_alias_side_table
                .aliases
                .get("renamed_symbol_xyz_999"),
            Some(&node_b.merkle_blake3)
        );
    }

    #[test]
    fn merkle_v2_sensitive_to_stmt_const_width_and_precondition_changes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let base_src = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn f(buf.u8 %a, buf.u8 %b, %n: i64, %k: i64) -> i64 {
  %c0 = const 0
  %c7 = const 7
  %v = buf.load.u8 %a, %c0
  %r = i64.add %v, %c7
  buf.store.u64 %b, %c0, %r
  ret %r
}
"#;
        let diff_const_src = base_src.replace("const 7", "const 8");
        let diff_op_src = base_src.replace("i64.add %v, %c7", "i64.sub %v, %c7");
        let diff_load_width_src = base_src.replace("buf.load.u8", "buf.load.u16");
        let diff_store_width_src = base_src.replace("buf.store.u64", "buf.store.u32");
        let diff_pre_src = base_src.replace("readable_const 0 64", "readable_const 0 128");

        let base = hash_store_world_as_merkle_v2(
            &parse_store_world_ssa(base_src, &reg).expect("base"),
        )
        .expect("hash base");

        for (label, variant) in [
            ("const", diff_const_src),
            ("binop", diff_op_src),
            ("load_width", diff_load_width_src),
            ("store_width", diff_store_width_src),
            ("precondition", diff_pre_src),
        ] {
            let parsed = parse_store_world_ssa(&variant, &reg).expect(label);
            let node = hash_store_world_as_merkle_v2(&parsed).expect(label);
            assert_ne!(
                node.merkle_blake3, base.merkle_blake3,
                "changing {label} MUST change merkle_blake3"
            );
        }
    }

    #[test]
    fn merkle_v2_call_sw_hashes_strictly_by_sw_import_id_not_label() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let child_src_1 = r#"
@pre writable_const 0 16
fn child_one(buf.u8 %buf, %x: i64, %y: i64, %z: i64) -> i64 {
  %c0 = const 0
  %sum = i64.add %x, %y
  buf.store.u64 %buf, %c0, %sum
  ret %sum
}
"#;
        let child_src_2 = r#"
@pre writable_const 0 16
fn child_two(buf.u8 %buf, %x: i64, %y: i64, %z: i64) -> i64 {
  %c0 = const 0
  %sum = i64.xor %x, %y
  buf.store.u64 %buf, %c0, %sum
  ret %sum
}
"#;
        let child_1 = parse_store_world_ssa(child_src_1, &reg).expect("child_1");
        let child_2 = parse_store_world_ssa(child_src_2, &reg).expect("child_2");

        let mut catalog = ExactImportCatalog::new();
        let id_1 = catalog
            .register(
                "child_one",
                &child_1,
                test_contract("child_one", &child_1),
                OwnedEffectSet::default(),
            )
            .expect("reg child_1");
        let id_2 = catalog
            .register(
                "child_two",
                &child_2,
                test_contract("child_two", &child_2),
                OwnedEffectSet::default(),
            )
            .expect("reg child_2");

        let caller_a = format!(
            "@pre writable_const 0 16\n\
             fn caller_alpha(buf.u8 %b, %p: i64, %q: i64, %r: i64) -> i64 {{\n\
               %out = call_sw @human_alias_a#{id_1}(%b, %p, %q, %r)\n\
               ret %out\n\
             }}\n"
        );
        let caller_b = format!(
            "@pre writable_const 0 16\n\
             fn caller_beta(buf.u8 %buf, %x: i64, %y: i64, %z: i64) -> i64 {{\n\
               %res = call_sw @totally_different_label#{id_1}(%buf, %x, %y, %z)\n\
               ret %res\n\
             }}\n"
        );
        let caller_diff_callee = format!(
            "@pre writable_const 0 16\n\
             fn caller_alpha(buf.u8 %b, %p: i64, %q: i64, %r: i64) -> i64 {{\n\
               %out = call_sw @human_alias_a#{id_2}(%b, %p, %q, %r)\n\
               ret %out\n\
             }}\n"
        );

        let prog_a = parse_store_world_ssa_with_exact_imports(&caller_a, &reg, &catalog)
            .expect("parse caller_a");
        let prog_b = parse_store_world_ssa_with_exact_imports(&caller_b, &reg, &catalog)
            .expect("parse caller_b");
        let prog_c = parse_store_world_ssa_with_exact_imports(&caller_diff_callee, &reg, &catalog)
            .expect("parse caller_diff_callee");

        let node_a = hash_store_world_as_merkle_v2(&prog_a).expect("hash a");
        let node_b = hash_store_world_as_merkle_v2(&prog_b).expect("hash b");
        let node_c = hash_store_world_as_merkle_v2(&prog_c).expect("hash c");

        assert_eq!(node_a.merkle_blake3, node_b.merkle_blake3);
        assert_eq!(node_a.canonical_bytes_hex, node_b.canonical_bytes_hex);
        assert_ne!(node_a.merkle_blake3, node_c.merkle_blake3);
        assert_eq!(node_a.callee_edges.len(), 1);
        assert_eq!(node_a.callee_edges, node_b.callee_edges);
        assert_ne!(node_a.callee_edges, node_c.callee_edges);
    }

    #[test]
    fn merkle_v2_tampered_digest_fails_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_const 0 16
fn id_fn(buf.u8 %a, %b: i64, %c: i64, %d: i64) -> i64 {
  ret %b
}
"#;
        let prog = parse_store_world_ssa(src, &reg).expect("parse");
        let mut node = hash_store_world_as_merkle_v2(&prog).expect("hash");
        node.verify_digest().expect("clean node verifies");
        node.merkle_blake3 = Blake3Hex::parse(&"0".repeat(64)).expect("zero hex");
        let err = node.verify_digest().expect_err("tampered node MUST fail");
        assert_eq!(err.code, "E_SW_MERKLE_DIGEST_MISMATCH");
    }

    #[test]
    fn negative_p1_26a_spoofed_structured_fields_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_const 0 16
fn id_fn(buf.u8 %a, %b: i64, %c: i64, %d: i64) -> i64 {
  ret %b
}
"#;
        let prog = parse_store_world_ssa(src, &reg).expect("parse");
        let clean = hash_store_world_as_merkle_v2(&prog).expect("hash");
        clean.verify_digest().expect("clean verifies");

        let zero_b3 = Blake3Hex::parse(&"0".repeat(64)).expect("zero hex");

        // Spoof arity
        let mut n_arity = clean.clone();
        n_arity.arity = clean.arity.saturating_add(1);
        assert_eq!(
            n_arity.verify_digest().expect_err("spoofed arity").code,
            "E_SW_MERKLE_HEADER_MISMATCH"
        );

        // Spoof num_slots
        let mut n_slots = clean.clone();
        n_slots.num_slots = clean.num_slots.saturating_add(1);
        assert_eq!(
            n_slots.verify_digest().expect_err("spoofed num_slots").code,
            "E_SW_MERKLE_HEADER_MISMATCH"
        );

        // Spoof ret_slot
        let mut n_ret = clean.clone();
        n_ret.ret_slot = clean.ret_slot.saturating_add(1);
        assert_eq!(
            n_ret.verify_digest().expect_err("spoofed ret_slot").code,
            "E_SW_MERKLE_HEADER_MISMATCH"
        );

        // Spoof entry_pre_blake3
        let mut n_pre = clean.clone();
        n_pre.entry_pre_blake3 = zero_b3.clone();
        assert_eq!(
            n_pre.verify_digest().expect_err("spoofed entry_pre_blake3").code,
            "E_SW_MERKLE_HEADER_MISMATCH"
        );

        // Spoof body_blake3
        let mut n_body = clean.clone();
        n_body.body_blake3 = zero_b3.clone();
        assert_eq!(
            n_body.verify_digest().expect_err("spoofed body_blake3").code,
            "E_SW_MERKLE_HEADER_MISMATCH"
        );

        // Spoof callee_edges
        let mut n_edges = clean.clone();
        n_edges.callee_edges.push(StoreWorldMerkleEdge::Builtin {
            callee_idx: 0,
            builtin_kind_tag: 1,
            callee_ssa_blake3: zero_b3.clone(),
        });
        assert_eq!(
            n_edges.verify_digest().expect_err("spoofed callee_edges").code,
            "E_SW_MERKLE_HEADER_MISMATCH"
        );

        // Co-spoof body_blake3 AND canonical_bytes_hex header + merkle_blake3 with mismatched body bytes
        let mut raw = decode_hex_bytes(&clean.canonical_bytes_hex).expect("decode");
        // Flip last byte of body while keeping header's body_blake3 unchanged and recomputing merkle_blake3
        if let Some(last) = raw.last_mut() {
            *last ^= 0xFF;
        }
        let mut n_body_mismatch = clean.clone();
        n_body_mismatch.canonical_bytes_hex = hex_encode(&raw);
        n_body_mismatch.merkle_blake3 =
            Blake3Hex::parse(&hex_encode(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &raw)))
                .expect("rehash");
        assert_eq!(
            n_body_mismatch
                .verify_digest()
                .expect_err("body hash mismatch")
                .code,
            "E_SW_MERKLE_BODY_DIGEST_MISMATCH"
        );
    }
}
