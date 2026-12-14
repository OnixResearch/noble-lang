#![forbid(unsafe_code)]
//! Alpha-normalized canonical BLAKE3 identity (`noble-pcc-store-world-ssa/v1`,
//! `noble-sw-portable-prog/v2`) and unified `noble-merkle-ssa/v1` Merkle DAG hashing.
//!
//! Exhaustive struct destructuring (ZERO `..` wildcards) across all digest and encoding functions.

use alloc::{borrow::ToOwned, collections::BTreeMap, format, string::{String, ToString}, vec::Vec};

use crate::ast::{
    AstError, Blake3Hex, LoopInvariant, PostAnnotation, ResolvedBuiltinCallee, ResolvedSwCallee,
    ResolvedSwImport, SpecExpr, SpecPred, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    WritableTableExtent,
};

pub const STORE_WORLD_SSA_DOMAIN: &str = "noble-pcc-store-world-ssa/v1";
pub const SW_PORTABLE_PROG_DOMAIN: &str = "noble-sw-portable-prog/v2";
pub const SPEC_ANNOTATIONS_DOMAIN: &str = "noble-spec-annotations/v1";
pub const MERKLE_SCHEMA: &str = "noble-merkle-ssa/v1";
pub const SW_MERKLE_NODE_KIND: &str = "store_world_v2";
pub const SW_MERKLE_V2_DOMAIN: &str = "noble-merkle-ssa/v1:store-world/v2";
pub const SW_MERKLE_ENTRY_PRE_DOMAIN: &str = "noble-merkle-ssa/v1:store-world-entry-pre/v2";
pub const SW_MERKLE_BODY_DOMAIN: &str = "noble-merkle-ssa/v1:store-world-body/v2";
pub const EXPORT_ALIAS_SIDE_TABLE_SCHEMA: &str = "noble-export-alias-side-table/v1";

const MAGIC_HEADER: &[u8] = b"noble-merkle-ssa/v1\0";
const TAG_NODE_STORE_WORLD_V2: u8 = 0x57;
const SW_MERKLE_FORMAT_VERSION: u16 = 2;
const TAG_EDGE_BUILTIN: u8 = 0x01;
const TAG_EDGE_SW_IMPORT: u8 = 0x02;
const TAG_EDGE_SW_CALLEE: u8 = 0x03;

/// Compute raw 32-byte domain-separated BLAKE3 digest `BLAKE3(domain || 0x00 || data)`.
pub fn blake3_domain_raw(domain: &str, data: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(data);
    *h.finalize().as_bytes()
}

/// Compute lowercase 64-hex domain-separated BLAKE3 digest `BLAKE3(domain || 0x00 || data)`.
pub fn blake3_domain(domain: &str, data: &[u8]) -> String {
    encode_hex_bytes(&blake3_domain_raw(domain, data))
}

/// Encode raw bytes into lowercase hexadecimal.
pub fn encode_hex_bytes(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(char::from(LUT[usize::from(b >> 4)]));
        out.push(char::from(LUT[usize::from(b & 0x0f)]));
    }
    out
}

fn decode_nibble(b: u8) -> Result<u8, AstError> {
    match b {
        b'0'..=b'9' => Ok(b.saturating_sub(b'0')),
        b'a'..=b'f' => Ok(b.saturating_sub(b'a').saturating_add(10)),
        b'A'..=b'F' => Ok(b.saturating_sub(b'A').saturating_add(10)),
        _ => Err(AstError::new("E_SW_MERKLE_HEX", format!("non-hex byte 0x{b:02x}"))),
    }
}

/// Decode a hexadecimal string into raw bytes (fail-closed on odd length or invalid digits).
pub fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, AstError> {
    if !hex.len().is_multiple_of(2) {
        return Err(AstError::new("E_SW_MERKLE_HEX", format!("odd hex string length {}", hex.len())));
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for chunk in bytes.chunks_exact(2) {
        out.push((decode_nibble(chunk[0])? << 4) | decode_nibble(chunk[1])?);
    }
    Ok(out)
}

fn push_checked_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), AstError> {
    let narrow = u32::try_from(val).map_err(|_| {
        AstError::new("E_SW_PARSE", format!("StoreWorld canonical encoding `{label}`={val} exceeds u32::MAX"))
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

/// Name-free, target-byte-free canonical callee edge committed into [`StoreWorldMerkleNode`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreWorldMerkleEdge {
    Builtin { callee_idx: usize, builtin_kind_tag: u8, callee_ssa_blake3: Blake3Hex },
    SwImport { callee_idx: usize, depth: usize, arity: usize, import_id_blake3: Blake3Hex, entry_pre_blake3: Blake3Hex },
    SwCallee { callee_idx: usize, depth: usize, arity: usize, callee_ssa_blake3: Blake3Hex, entry_pre_blake3: Blake3Hex },
}

impl StoreWorldMerkleEdge {
    pub const fn callee_idx(&self) -> usize {
        match self {
            Self::Builtin { callee_idx, builtin_kind_tag: _, callee_ssa_blake3: _ }
            | Self::SwImport { callee_idx, depth: _, arity: _, import_id_blake3: _, entry_pre_blake3: _ }
            | Self::SwCallee { callee_idx, depth: _, arity: _, callee_ssa_blake3: _, entry_pre_blake3: _ } => *callee_idx,
        }
    }
}

/// Outer human-name & export-alias side-table — strictly EXCLUDED from the Merkle hash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportAliasSideTable {
    pub schema: String,
    pub root_export_alias: String,
    pub aliases: BTreeMap<String, Blake3Hex>,
    pub callee_diagnostic_labels: BTreeMap<usize, String>,
    pub source_path_hint: Option<String>,
}

/// Unified `noble-merkle-ssa/v1` Merkle DAG node for a [`StoreWorldSsaProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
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
    pub fn verify_digest(&self) -> Result<(), AstError> {
        let Self {
            schema, node_kind, merkle_blake3, entry_pre_blake3: _, body_blake3: _,
            arity: _, num_slots: _, ret_slot: _, callee_edges: _, canonical_bytes_hex,
            export_alias_side_table: _,
        } = self;
        if schema != MERKLE_SCHEMA {
            return Err(AstError::new("E_SW_MERKLE_SCHEMA", format!("unexpected schema `{schema}` (expected `{MERKLE_SCHEMA}`)")));
        }
        if node_kind != SW_MERKLE_NODE_KIND {
            return Err(AstError::new("E_SW_MERKLE_KIND", format!("unexpected node_kind `{node_kind}` (expected `{SW_MERKLE_NODE_KIND}`)")));
        }
        let raw = decode_hex_bytes(canonical_bytes_hex)?;
        let expected = encode_hex_bytes(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &raw));
        if expected != merkle_blake3.as_str() {
            return Err(AstError::new(
                "E_SW_MERKLE_DIGEST_MISMATCH",
                format!("merkle_blake3 mismatch (recorded={merkle_blake3}, recomputed={expected})"),
            ));
        }
        Ok(())
    }
}

fn encode_entry_pre_canonical(entry_pre: &StoreWorldEntryPre, buf: &mut Vec<u8>) -> Result<(), AstError> {
    let StoreWorldEntryPre {
        readable_const, writable_const, readable_slices, writable_tables, arg_bounds, has_world_token,
    } = entry_pre;
    buf.push(u8::from(*has_world_token));
    push_checked_u32(readable_const.len(), "readable_const.len", buf)?;
    for &(a, n) in readable_const {
        push_checked_u32(a, "readable_const.arg", buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32(writable_const.len(), "writable_const.len", buf)?;
    for &(a, n) in writable_const {
        push_checked_u32(a, "writable_const.arg", buf)?;
        buf.extend_from_slice(&n.to_le_bytes());
    }
    push_checked_u32(readable_slices.len(), "readable_slices.len", buf)?;
    for &(p, l, m) in readable_slices {
        push_checked_u32(p, "readable_slices.ptr", buf)?;
        push_checked_u32(l, "readable_slices.len_arg", buf)?;
        buf.extend_from_slice(&m.to_le_bytes());
    }
    push_checked_u32(writable_tables.len(), "writable_tables.len", buf)?;
    for t in writable_tables {
        let WritableTableExtent { ptr_arg, cap_arg, elem_stride, max_cap } = t;
        push_checked_u32(*ptr_arg, "writable_tables.ptr_arg", buf)?;
        push_checked_u32(*cap_arg, "writable_tables.cap_arg", buf)?;
        buf.extend_from_slice(&elem_stride.to_le_bytes());
        buf.extend_from_slice(&max_cap.to_le_bytes());
    }
    push_checked_u32(arg_bounds.len(), "arg_bounds.len", buf)?;
    for &(a, lo, hi) in arg_bounds {
        push_checked_u32(a, "arg_bounds.arg", buf)?;
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }
    Ok(())
}

enum StmtCallMode<'a> {
    Canonical,
    Portable {
        callees: &'a [ResolvedBuiltinCallee],
        sw_callees: &'a [ResolvedSwCallee],
        sw_imports: &'a [ResolvedSwImport],
    },
    MerkleV2 {
        edges_by_idx: &'a BTreeMap<usize, StoreWorldMerkleEdge>,
    },
}

fn encode_call_args(args: &[usize], out: &mut Vec<u8>) -> Result<(), AstError> {
    push_checked_u32(args.len(), "args.len", out)?;
    for &a in args {
        push_checked_u32(a, "arg", out)?;
    }
    Ok(())
}

fn encode_stmt_call(
    dst: usize,
    callee_idx: usize,
    callee_hash: &Blake3Hex,
    args: &[usize],
    mode: &StmtCallMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), AstError> {
    out.push(8);
    push_checked_u32(dst, "call.dst", out)?;
    match mode {
        StmtCallMode::Canonical => {
            push_checked_u32(callee_idx, "call.callee_idx", out)?;
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
        }
        StmtCallMode::Portable { callees, sw_callees: _, sw_imports: _ } => {
            let resolved = callees.iter().find(|c| c.callee_idx == callee_idx).ok_or_else(|| {
                AstError::new("E_SW_PARSE", format!("portable encoding: unknown builtin callee_idx {callee_idx}"))
            })?;
            push_checked_u32(callee_idx, "call.callee_idx", out)?;
            out.push(resolved.builtin_kind.canonical_tag());
            out.extend_from_slice(resolved.ssa_blake3.as_bytes());
            out.push(0);
        }
        StmtCallMode::MerkleV2 { edges_by_idx } => {
            let Some(StoreWorldMerkleEdge::Builtin {
                callee_idx: edge_idx, builtin_kind_tag, callee_ssa_blake3,
            }) = edges_by_idx.get(&callee_idx) else {
                return Err(AstError::new("E_SW_MERKLE_UNKNOWN_CALLEE", format!("call references unknown callee_idx {callee_idx}")));
            };
            push_checked_u32(*edge_idx, "call.callee_idx", out)?;
            out.push(*builtin_kind_tag);
            out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
        }
    }
    encode_call_args(args, out)
}

fn encode_stmt_call_sw(
    dst: usize,
    callee_idx: usize,
    callee_hash: &Blake3Hex,
    args: &[usize],
    mode: &StmtCallMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), AstError> {
    out.push(12);
    push_checked_u32(dst, "call_sw.dst", out)?;
    push_checked_u32(callee_idx, "call_sw.callee_idx", out)?;
    match mode {
        StmtCallMode::Canonical => {
            out.extend_from_slice(callee_hash.as_bytes());
            out.push(0);
        }
        StmtCallMode::Portable { callees: _, sw_callees, sw_imports } => {
            if let Some(imp) = sw_imports.iter().find(|c| c.callee_idx == callee_idx) {
                out.push(0x02);
                out.extend_from_slice(imp.import_id_hex.as_bytes());
                out.push(0);
            } else if let Some(c) = sw_callees.iter().find(|c| c.callee_idx == callee_idx) {
                out.push(0x01);
                out.extend_from_slice(c.ssa_blake3.as_bytes());
                out.push(0);
            } else {
                return Err(AstError::new("E_SW_PARSE", format!("portable encoding: unknown CallSW callee_idx {callee_idx}")));
            }
        }
        StmtCallMode::MerkleV2 { edges_by_idx } => match edges_by_idx.get(&callee_idx) {
            Some(StoreWorldMerkleEdge::SwImport {
                callee_idx: _, depth: _, arity: _, import_id_blake3, entry_pre_blake3: _,
            }) => {
                if callee_hash != import_id_blake3 {
                    return Err(AstError::new(
                        "E_SW_MERKLE_CALLEE_HASH_MISMATCH",
                        format!("call_sw callee_idx {callee_idx} hash `{callee_hash}` != SwImportId `{import_id_blake3}`"),
                    ));
                }
                out.push(TAG_EDGE_SW_IMPORT);
                out.extend_from_slice(&import_id_blake3.to_bytes_32()?);
            }
            Some(StoreWorldMerkleEdge::SwCallee {
                callee_idx: _, depth: _, arity: _, callee_ssa_blake3, entry_pre_blake3: _,
            }) => {
                out.push(TAG_EDGE_SW_CALLEE);
                out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
            }
            Some(StoreWorldMerkleEdge::Builtin { callee_idx: _, builtin_kind_tag: _, callee_ssa_blake3: _ })
            | None => {
                return Err(AstError::new("E_SW_MERKLE_UNKNOWN_CALLEE", format!("call_sw references unknown callee_idx {callee_idx}")));
            }
        },
    }
    encode_call_args(args, out)
}

fn encode_stmt(stmt: &StoreWorldStmt, mode: &StmtCallMode<'_>, out: &mut Vec<u8>) -> Result<(), AstError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push(1);
            push_checked_u32(*dst, "dst", out)?;
            out.extend_from_slice(&imm.to_le_bytes());
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push(2);
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*src, "src", out)?;
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(3);
            out.push(op.canonical_tag());
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*lhs, "lhs", out)?;
            push_checked_u32(*rhs, "rhs", out)?;
        }
        StoreWorldStmt::Load { rc, width, dst, base, idx } => {
            out.push(4);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
        }
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => {
            out.push(5);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*dst, "dst", out)?;
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
        }
        StoreWorldStmt::Store { rc, width, base, idx, val } => {
            out.push(6);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
            push_checked_u32(*val, "val", out)?;
        }
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => {
            out.push(7);
            out.push(rc.canonical_tag());
            out.push(width.canonical_tag());
            push_checked_u32(*base, "base", out)?;
            push_checked_u32(*idx, "idx", out)?;
            push_checked_u32(*val, "val", out)?;
        }
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => {
            encode_stmt_call(*dst, *callee_idx, callee_hash, args, mode, out)?;
        }
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => {
            encode_stmt_call_sw(*dst, *callee_idx, callee_hash, args, mode, out)?;
        }
        StoreWorldStmt::IfNz { cond, then_body, else_body } => {
            out.push(9);
            push_checked_u32(*cond, "cond", out)?;
            encode_stmt(then_body, mode, out)?;
            encode_stmt(else_body, mode, out)?;
        }
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
            out.push(10);
            push_checked_u32(*count_slot, "count_slot", out)?;
            push_checked_u32(*iter_slot, "iter_slot", out)?;
            encode_stmt(body, mode, out)?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push(13);
            push_checked_u32(*cond_slot, "cond_slot", out)?;
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push(11);
            encode_stmt(a, mode, out)?;
            encode_stmt(b, mode, out)?;
        }
    }
    Ok(())
}

/// Inputs for computing canonical `noble-pcc-store-world-ssa/v1` BLAKE3 identity.
pub struct StoreWorldHashInputs<'a> {
    pub arity: usize,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub ret_slot: usize,
    pub body: &'a StoreWorldStmt,
    pub entry_pre: &'a StoreWorldEntryPre,
    pub callees: &'a [ResolvedBuiltinCallee],
    pub sw_callees: &'a [ResolvedSwCallee],
    pub sw_imports: &'a [ResolvedSwImport],
}

/// Compute canonical alpha-normalized BLAKE3 (`noble-pcc-store-world-ssa/v1`).
pub fn compute_store_world_ssa_blake3(inputs: StoreWorldHashInputs<'_>) -> Result<Blake3Hex, AstError> {
    let StoreWorldHashInputs {
        arity, num_slots, frame_bytes, ret_slot, body, entry_pre, callees, sw_callees, sw_imports,
    } = inputs;
    let mut buf = Vec::with_capacity(512);
    push_checked_u32(arity, "arity", &mut buf)?;
    push_checked_u32(num_slots, "num_slots", &mut buf)?;
    push_checked_u32(frame_bytes, "frame_bytes", &mut buf)?;
    push_checked_u32(ret_slot, "ret_slot", &mut buf)?;
    encode_entry_pre_canonical(entry_pre, &mut buf)?;

    push_checked_u32(callees.len(), "callees.len", &mut buf)?;
    for c in callees {
        let ResolvedBuiltinCallee {
            callee_idx: _, builtin_kind, canonical_name: _, arity: _, static_stack_bytes: _,
            ssa_blake3, raw_text_blake3,
        } = c;
        buf.push(builtin_kind.canonical_tag());
        buf.extend_from_slice(ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(raw_text_blake3.as_bytes());
        buf.push(0);
    }
    if !sw_callees.is_empty() {
        buf.push(0xFE);
        push_checked_u32(sw_callees.len(), "sw_callees.len", &mut buf)?;
        for c in sw_callees {
            let ResolvedSwCallee {
                callee_idx, canonical_name: _, depth: _, arity: _, static_stack_bytes: _,
                ssa_blake3, raw_text_blake3, entry_pre: _,
            } = c;
            push_checked_u32(*callee_idx, "sw_callees.callee_idx", &mut buf)?;
            buf.extend_from_slice(ssa_blake3.as_bytes());
            buf.push(0);
            buf.extend_from_slice(raw_text_blake3.as_bytes());
            buf.push(0);
        }
    }
    if !sw_imports.is_empty() {
        buf.push(0xFD);
        push_checked_u32(sw_imports.len(), "sw_imports.len", &mut buf)?;
        for imp in sw_imports {
            let ResolvedSwImport {
                callee_idx, diagnostic_label: _, import_id_hex, depth: _, arity,
                static_stack_bytes: _, entry_pre: _,
            } = imp;
            push_checked_u32(*callee_idx, "sw_imports.callee_idx", &mut buf)?;
            push_checked_u32(*arity, "sw_imports.arity", &mut buf)?;
            buf.extend_from_slice(import_id_hex.as_bytes());
            buf.push(0);
        }
    }
    encode_stmt(body, &StmtCallMode::Canonical, &mut buf)?;
    Blake3Hex::parse(&blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf))
}

/// Compute target-byte-independent canonical BLAKE3 digest (`noble-sw-portable-prog/v2`).
pub fn compute_portable_store_world_prog_blake3(prog: &StoreWorldSsaProgram) -> Result<[u8; 32], AstError> {
    let StoreWorldSsaProgram {
        fn_name: _, arity, num_slots, frame_bytes: _, body, ret_slot, entry_pre,
        postconditions: _, loop_invariants: _,
        callees, sw_callees, sw_imports, ssa_blake3: _, _def_init_checked: _,
    } = prog;
    let mut buf = Vec::with_capacity(512);
    push_checked_u32(*arity, "arity", &mut buf)?;
    push_checked_u32(*num_slots, "num_slots", &mut buf)?;
    push_checked_u32(*ret_slot, "ret_slot", &mut buf)?;
    encode_entry_pre_canonical(entry_pre, &mut buf)?;

    push_checked_u32(callees.len(), "callees.len", &mut buf)?;
    for c in callees {
        let ResolvedBuiltinCallee {
            callee_idx, builtin_kind, canonical_name: _, arity: _, static_stack_bytes: _,
            ssa_blake3, raw_text_blake3: _,
        } = c;
        push_checked_u32(*callee_idx, "callees.callee_idx", &mut buf)?;
        buf.push(builtin_kind.canonical_tag());
        buf.extend_from_slice(ssa_blake3.as_bytes());
        buf.push(0);
    }
    push_checked_u32(sw_imports.len(), "sw_imports.len", &mut buf)?;
    for imp in sw_imports {
        let ResolvedSwImport {
            callee_idx, diagnostic_label: _, import_id_hex, depth, arity: imp_arity,
            static_stack_bytes: _, entry_pre: imp_pre,
        } = imp;
        push_checked_u32(*callee_idx, "sw_imports.callee_idx", &mut buf)?;
        push_checked_u32(*depth, "sw_imports.depth", &mut buf)?;
        push_checked_u32(*imp_arity, "sw_imports.arity", &mut buf)?;
        buf.extend_from_slice(import_id_hex.as_bytes());
        buf.push(0);
        encode_entry_pre_canonical(imp_pre, &mut buf)?;
    }
    push_checked_u32(sw_callees.len(), "sw_callees.len", &mut buf)?;
    for c in sw_callees {
        let ResolvedSwCallee {
            callee_idx, canonical_name: _, depth, arity: swc_arity, static_stack_bytes: _,
            ssa_blake3, raw_text_blake3: _, entry_pre: swc_pre,
        } = c;
        push_checked_u32(*callee_idx, "sw_callees.callee_idx", &mut buf)?;
        push_checked_u32(*depth, "sw_callees.depth", &mut buf)?;
        push_checked_u32(*swc_arity, "sw_callees.arity", &mut buf)?;
        buf.extend_from_slice(ssa_blake3.as_bytes());
        buf.push(0);
        encode_entry_pre_canonical(swc_pre, &mut buf)?;
    }
    let mode = StmtCallMode::Portable { callees, sw_callees, sw_imports };
    encode_stmt(body, &mode, &mut buf)?;
    Ok(blake3_domain_raw(SW_PORTABLE_PROG_DOMAIN, &buf))
}

fn hash_entry_pre_v2(pre: &StoreWorldEntryPre) -> Result<([u8; 32], Blake3Hex), AstError> {
    let mut bytes = Vec::with_capacity(128);
    encode_entry_pre_canonical(pre, &mut bytes)?;
    let raw = blake3_domain_raw(SW_MERKLE_ENTRY_PRE_DOMAIN, &bytes);
    Ok((raw, Blake3Hex::from_digest_bytes(&raw)))
}

fn encode_merkle_edge(edge: &StoreWorldMerkleEdge, out: &mut Vec<u8>) -> Result<(), AstError> {
    match edge {
        StoreWorldMerkleEdge::Builtin { callee_idx, builtin_kind_tag, callee_ssa_blake3 } => {
            out.push(TAG_EDGE_BUILTIN);
            push_checked_u32(*callee_idx, "edge.builtin.callee_idx", out)?;
            out.push(*builtin_kind_tag);
            out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
        }
        StoreWorldMerkleEdge::SwImport { callee_idx, depth, arity, import_id_blake3, entry_pre_blake3 } => {
            out.push(TAG_EDGE_SW_IMPORT);
            push_checked_u32(*callee_idx, "edge.sw_import.callee_idx", out)?;
            push_checked_u32(*depth, "edge.sw_import.depth", out)?;
            push_checked_u32(*arity, "edge.sw_import.arity", out)?;
            out.extend_from_slice(&import_id_blake3.to_bytes_32()?);
            out.extend_from_slice(&entry_pre_blake3.to_bytes_32()?);
        }
        StoreWorldMerkleEdge::SwCallee { callee_idx, depth, arity, callee_ssa_blake3, entry_pre_blake3 } => {
            out.push(TAG_EDGE_SW_CALLEE);
            push_checked_u32(*callee_idx, "edge.sw_callee.callee_idx", out)?;
            push_checked_u32(*depth, "edge.sw_callee.depth", out)?;
            push_checked_u32(*arity, "edge.sw_callee.arity", out)?;
            out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
            out.extend_from_slice(&entry_pre_blake3.to_bytes_32()?);
        }
    }
    Ok(())
}

/// Unify a [`StoreWorldSsaProgram`] into the canonical alpha-normalized `noble-merkle-ssa/v1` graph.
pub fn hash_store_world_as_merkle_v2(prog: &StoreWorldSsaProgram) -> Result<StoreWorldMerkleNode, AstError> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}

/// Same as [`hash_store_world_as_merkle_v2`], recording an optional non-hashed `source_path_hint`.
pub fn hash_store_world_as_merkle_v2_with_alias(
    prog: &StoreWorldSsaProgram,
    source_path_hint: Option<&str>,
) -> Result<StoreWorldMerkleNode, AstError> {
    let StoreWorldSsaProgram {
        fn_name, arity, num_slots, frame_bytes: _, body, ret_slot, entry_pre,
        postconditions: _, loop_invariants: _,
        callees, sw_callees, sw_imports, ssa_blake3: _, _def_init_checked: _,
    } = prog;

    let (entry_pre_raw, entry_pre_blake3) = hash_entry_pre_v2(entry_pre)?;
    let mut edges_by_idx: BTreeMap<usize, StoreWorldMerkleEdge> = BTreeMap::new();
    for c in callees {
        let ResolvedBuiltinCallee {
            callee_idx, builtin_kind, canonical_name: _, arity: _, static_stack_bytes: _,
            ssa_blake3, raw_text_blake3: _,
        } = c;
        let edge = StoreWorldMerkleEdge::Builtin {
            callee_idx: *callee_idx,
            builtin_kind_tag: builtin_kind.canonical_tag(),
            callee_ssa_blake3: ssa_blake3.clone(),
        };
        if edges_by_idx.insert(*callee_idx, edge).is_some() {
            return Err(AstError::new("E_SW_MERKLE_DUPLICATE_CALLEE_IDX", format!("duplicate callee_idx {callee_idx}")));
        }
    }
    for imp in sw_imports {
        let ResolvedSwImport {
            callee_idx, diagnostic_label: _, import_id_hex, depth, arity: imp_arity,
            static_stack_bytes: _, entry_pre: imp_pre,
        } = imp;
        let (_, imp_pre_b3) = hash_entry_pre_v2(imp_pre)?;
        let edge = StoreWorldMerkleEdge::SwImport {
            callee_idx: *callee_idx, depth: *depth, arity: *imp_arity,
            import_id_blake3: import_id_hex.clone(), entry_pre_blake3: imp_pre_b3,
        };
        if edges_by_idx.insert(*callee_idx, edge).is_some() {
            return Err(AstError::new("E_SW_MERKLE_DUPLICATE_CALLEE_IDX", format!("duplicate callee_idx {callee_idx}")));
        }
    }
    for swc in sw_callees {
        let ResolvedSwCallee {
            callee_idx, canonical_name: _, depth, arity: swc_arity, static_stack_bytes: _,
            ssa_blake3, raw_text_blake3: _, entry_pre: swc_pre,
        } = swc;
        let (_, swc_pre_b3) = hash_entry_pre_v2(swc_pre)?;
        let edge = StoreWorldMerkleEdge::SwCallee {
            callee_idx: *callee_idx, depth: *depth, arity: *swc_arity,
            callee_ssa_blake3: ssa_blake3.clone(), entry_pre_blake3: swc_pre_b3,
        };
        if edges_by_idx.insert(*callee_idx, edge).is_some() {
            return Err(AstError::new("E_SW_MERKLE_DUPLICATE_CALLEE_IDX", format!("duplicate callee_idx {callee_idx}")));
        }
    }

    let callee_diagnostic_labels: BTreeMap<usize, String> = callees
        .iter().map(|c| (c.callee_idx, c.canonical_name.clone()))
        .chain(sw_imports.iter().map(|imp| (imp.callee_idx, imp.diagnostic_label.clone())))
        .chain(sw_callees.iter().map(|swc| (swc.callee_idx, swc.canonical_name.clone())))
        .collect();
    let callee_edges: Vec<StoreWorldMerkleEdge> = edges_by_idx.values().cloned().collect();

    let mut body_bytes = Vec::with_capacity(256);
    encode_stmt(body, &StmtCallMode::MerkleV2 { edges_by_idx: &edges_by_idx }, &mut body_bytes)?;
    let body_raw = blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, &body_bytes);
    let body_blake3 = Blake3Hex::from_digest_bytes(&body_raw);

    let mut canonical_bytes = Vec::with_capacity(256usize.saturating_add(body_bytes.len()));
    canonical_bytes.extend_from_slice(MAGIC_HEADER);
    canonical_bytes.push(TAG_NODE_STORE_WORLD_V2);
    canonical_bytes.extend_from_slice(&SW_MERKLE_FORMAT_VERSION.to_le_bytes());
    push_checked_u32(*arity, "arity", &mut canonical_bytes)?;
    push_checked_u32(*num_slots, "num_slots", &mut canonical_bytes)?;
    push_checked_u32(*ret_slot, "ret_slot", &mut canonical_bytes)?;
    canonical_bytes.extend_from_slice(&entry_pre_raw);
    push_checked_u32(callee_edges.len(), "callee_edges.len", &mut canonical_bytes)?;
    for edge in &callee_edges {
        encode_merkle_edge(edge, &mut canonical_bytes)?;
    }
    canonical_bytes.extend_from_slice(&body_raw);
    canonical_bytes.extend_from_slice(&body_bytes);

    let merkle_raw = blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &canonical_bytes);
    let merkle_blake3 = Blake3Hex::from_digest_bytes(&merkle_raw);
    let mut aliases = BTreeMap::new();
    aliases.insert(fn_name.clone(), merkle_blake3.clone());

    Ok(StoreWorldMerkleNode {
        schema: MERKLE_SCHEMA.to_string(),
        node_kind: SW_MERKLE_NODE_KIND.to_string(),
        merkle_blake3,
        entry_pre_blake3,
        body_blake3,
        arity: *arity,
        num_slots: *num_slots,
        ret_slot: *ret_slot,
        callee_edges,
        canonical_bytes_hex: encode_hex_bytes(&canonical_bytes),
        export_alias_side_table: ExportAliasSideTable {
            schema: EXPORT_ALIAS_SIDE_TABLE_SCHEMA.to_string(),
            root_export_alias: fn_name.clone(),
            aliases,
            callee_diagnostic_labels,
            source_path_hint: source_path_hint.map(ToOwned::to_owned),
        },
    })
}

fn encode_spec_expr(expr: &SpecExpr, out: &mut Vec<u8>) -> Result<(), AstError> {
    match expr {
        SpecExpr::Slot(slot) => {
            out.push(0x01);
            push_checked_u32(*slot, "spec.slot", out)?;
        }
        SpecExpr::BoundVar(idx) => {
            out.push(0x02);
            push_checked_u32(*idx, "spec.bound_var", out)?;
        }
        SpecExpr::Ret => {
            out.push(0x03);
        }
        SpecExpr::Imm(imm) => {
            out.push(0x04);
            out.extend_from_slice(&imm.to_le_bytes());
        }
        SpecExpr::BinOp { op, lhs, rhs } => {
            out.push(0x05);
            out.push(op.canonical_tag());
            encode_spec_expr(lhs, out)?;
            encode_spec_expr(rhs, out)?;
        }
        SpecExpr::MemLoad { snapshot, width, base, offset } => {
            out.push(0x06);
            out.push(snapshot.canonical_tag());
            out.push(width.canonical_tag());
            encode_spec_expr(base, out)?;
            encode_spec_expr(offset, out)?;
        }
    }
    Ok(())
}

fn encode_spec_pred(pred: &SpecPred, out: &mut Vec<u8>) -> Result<(), AstError> {
    match pred {
        SpecPred::Cmp { op, lhs, rhs } => {
            out.push(0x11);
            out.push(op.canonical_tag());
            encode_spec_expr(lhs, out)?;
            encode_spec_expr(rhs, out)?;
        }
        SpecPred::And(lhs, rhs) => {
            out.push(0x12);
            encode_spec_pred(lhs, out)?;
            encode_spec_pred(rhs, out)?;
        }
        SpecPred::Implies(lhs, rhs) => {
            out.push(0x13);
            encode_spec_pred(lhs, out)?;
            encode_spec_pred(rhs, out)?;
        }
        SpecPred::ForallRange { lo, hi, body } => {
            out.push(0x14);
            encode_spec_expr(lo, out)?;
            encode_spec_expr(hi, out)?;
            encode_spec_pred(body, out)?;
        }
        SpecPred::WritesOnly { base, lo, hi } => {
            out.push(0x15);
            encode_spec_expr(base, out)?;
            encode_spec_expr(lo, out)?;
            encode_spec_expr(hi, out)?;
        }
        SpecPred::Preserved { base, lo, hi } => {
            out.push(0x16);
            encode_spec_expr(base, out)?;
            encode_spec_expr(lo, out)?;
            encode_spec_expr(hi, out)?;
        }
    }
    Ok(())
}

/// Compute an alpha-normalized BLAKE3 digest over optional `@post` and `@inv` annotations
/// (`noble-spec-annotations/v1`). Independent of executable `ssa_blake3`.
pub fn compute_spec_annotations_blake3(
    postconditions: &[PostAnnotation],
    loop_invariants: &[LoopInvariant],
) -> Result<Blake3Hex, AstError> {
    let mut buf = Vec::with_capacity(256);
    push_checked_u32(postconditions.len(), "postconditions.len", &mut buf)?;
    for post in postconditions {
        let PostAnnotation { pred } = post;
        encode_spec_pred(pred, &mut buf)?;
    }
    push_checked_u32(loop_invariants.len(), "loop_invariants.len", &mut buf)?;
    for inv in loop_invariants {
        let LoopInvariant { loop_idx, iter_slot, count_slot, pred } = inv;
        push_checked_u32(*loop_idx, "loop_inv.loop_idx", &mut buf)?;
        push_checked_u32(*iter_slot, "loop_inv.iter_slot", &mut buf)?;
        push_checked_u32(*count_slot, "loop_inv.count_slot", &mut buf)?;
        encode_spec_pred(pred, &mut buf)?;
    }
    Blake3Hex::parse(&blake3_domain(SPEC_ANNOTATIONS_DOMAIN, &buf))
}
