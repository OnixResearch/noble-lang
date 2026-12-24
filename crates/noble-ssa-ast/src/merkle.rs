#![forbid(unsafe_code)]
//! Alpha-normalized canonical BLAKE3 identity (`noble-pcc-store-world-ssa/v1`,
//! `noble-sw-portable-prog/v2`) and unified `noble-merkle-ssa/v1` Merkle DAG hashing.

use alloc::{borrow::ToOwned, collections::BTreeMap, format, string::{String, ToString}, vec::Vec};
use noble_pcc_elf_core::nssa_merkle_core::{
    self, NssaMerkleCoreError, NssaMerkleHeaderV2, NSSA_TAG_EDGE_SW_CALLEE, NSSA_TAG_EDGE_SW_IMPORT,
};
pub use noble_pcc_elf_core::nssa_merkle_core::checked_usize_to_u32;
use noble_pcc_elf_core::tcb_parsers::strict_json_core::decode_hex_nibble;

use crate::ast::{
    AstError, Blake3Hex, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport,
    StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent,
};

pub const STORE_WORLD_SSA_DOMAIN: &str = "noble-pcc-store-world-ssa/v1";
pub const SW_PORTABLE_PROG_DOMAIN: &str = "noble-sw-portable-prog/v2";
pub const MERKLE_SCHEMA: &str = "noble-merkle-ssa/v1";
pub const SW_MERKLE_NODE_KIND: &str = "store_world_v2";
pub const SW_MERKLE_V2_DOMAIN: &str = "noble-merkle-ssa/v1:store-world/v2";
pub const SW_MERKLE_ENTRY_PRE_DOMAIN: &str = "noble-merkle-ssa/v1:store-world-entry-pre/v2";
pub const SW_MERKLE_BODY_DOMAIN: &str = "noble-merkle-ssa/v1:store-world-body/v2";
pub const EXPORT_ALIAS_SIDE_TABLE_SCHEMA: &str = "noble-export-alias-side-table/v1";

pub fn blake3_domain_raw(domain: &str, data: &[u8]) -> [u8; 32] {
    nssa_merkle_core::blake3_domain_hash_nostd(domain.as_bytes(), data)
}
pub fn blake3_domain(domain: &str, data: &[u8]) -> String { encode_hex_bytes(&blake3_domain_raw(domain, data)) }

pub fn encode_hex_bytes(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes { out.push(char::from(LUT[usize::from(b >> 4)])); out.push(char::from(LUT[usize::from(b & 0x0f)])); }
    out
}

pub fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, AstError> {
    if !hex.len().is_multiple_of(2) {
        return Err(AstError::new("E_SW_MERKLE_HEX", format!("odd hex string length {}", hex.len())));
    }
    hex.as_bytes().chunks_exact(2).map(|c| {
        let hi = decode_hex_nibble(c[0]).map_err(|_| AstError::new("E_SW_MERKLE_HEX", format!("non-hex byte 0x{:02x}", c[0])))?;
        let lo = decode_hex_nibble(c[1]).map_err(|_| AstError::new("E_SW_MERKLE_HEX", format!("non-hex byte 0x{:02x}", c[1])))?;
        Ok((hi << 4) | lo)
    }).collect()
}

fn checked_u32(val: usize, label: &str) -> Result<u32, AstError> {
    nssa_merkle_core::checked_usize_to_u32(val)
        .map_err(|_| AstError::new("E_SW_PARSE", format!("StoreWorld canonical encoding `{label}`={val} exceeds u32::MAX")))
}
fn push_checked_u32(val: usize, label: &str, out: &mut Vec<u8>) -> Result<(), AstError> {
    out.extend_from_slice(&checked_u32(val, label)?.to_le_bytes()); Ok(())
}
fn push_cstr_bytes(bytes: &[u8], out: &mut Vec<u8>) { out.extend_from_slice(bytes); out.push(0); }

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportAliasSideTable {
    pub schema: String, pub root_export_alias: String, pub aliases: BTreeMap<String, Blake3Hex>,
    pub callee_diagnostic_labels: BTreeMap<usize, String>, pub source_path_hint: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldMerkleNode {
    pub schema: String, pub node_kind: String, pub merkle_blake3: Blake3Hex, pub entry_pre_blake3: Blake3Hex,
    pub body_blake3: Blake3Hex, pub arity: usize, pub num_slots: usize, pub ret_slot: usize,
    pub callee_edges: Vec<StoreWorldMerkleEdge>, pub canonical_bytes_hex: String,
    pub export_alias_side_table: ExportAliasSideTable,
}

impl StoreWorldMerkleNode {
    pub fn verify_digest(&self) -> Result<(), AstError> {
        let Self {
            schema, node_kind, merkle_blake3, entry_pre_blake3, body_blake3, arity, num_slots,
            ret_slot, callee_edges, canonical_bytes_hex, export_alias_side_table: _,
        } = self;
        if schema != MERKLE_SCHEMA { return Err(AstError::new("E_SW_MERKLE_SCHEMA", format!("unexpected schema `{schema}` (expected `{MERKLE_SCHEMA}`)"))); }
        if node_kind != SW_MERKLE_NODE_KIND { return Err(AstError::new("E_SW_MERKLE_KIND", format!("unexpected node_kind `{node_kind}` (expected `{SW_MERKLE_NODE_KIND}`)"))); }
        let raw = decode_hex_bytes(canonical_bytes_hex)?;
        let expected_body_raw = body_blake3.to_bytes_32()?;
        let expected_header = build_merkle_v2_header(*arity, *num_slots, *ret_slot, entry_pre_blake3.to_bytes_32()?, callee_edges, &expected_body_raw)?;
        let body_start = nssa_merkle_core::verify_merkle_v2_header_prefix_and_body(&raw, &expected_header).map_err(|err| match err {
            NssaMerkleCoreError::EmptyBodySlice => AstError::new("E_SW_MERKLE_BODY_DIGEST_MISMATCH", "StoreWorldMerkleNode canonical_bytes_hex has empty body slice"),
            NssaMerkleCoreError::HeaderPrefixMismatch | NssaMerkleCoreError::TruncatedHeader
            | NssaMerkleCoreError::BadMagicHeader | NssaMerkleCoreError::BadNodeTag
            | NssaMerkleCoreError::BadFormatVersion | NssaMerkleCoreError::BadEdgeTag
            | NssaMerkleCoreError::NestingDepthExceeded | NssaMerkleCoreError::InvalidArity
            | NssaMerkleCoreError::SlotOutOfRange | NssaMerkleCoreError::UnassignedSlotRead
            | NssaMerkleCoreError::TrailingSourceForbidden | NssaMerkleCoreError::UnreachableAfterRet
            | NssaMerkleCoreError::CountExceedsU32 => AstError::new("E_SW_MERKLE_HEADER_MISMATCH", "StoreWorldMerkleNode structured header fields disagree with canonical_bytes_hex"),
        })?;
        let recomputed_body = blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, &raw[body_start..]);
        if recomputed_body != expected_body_raw {
            return Err(AstError::new("E_SW_MERKLE_BODY_DIGEST_MISMATCH", format!("body_blake3 mismatch (recorded={body_blake3}, recomputed={})", encode_hex_bytes(&recomputed_body))));
        }
        let expected = encode_hex_bytes(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &raw));
        if expected != merkle_blake3.as_str() {
            return Err(AstError::new("E_SW_MERKLE_DIGEST_MISMATCH", format!("merkle_blake3 mismatch (recorded={merkle_blake3}, recomputed={expected})")));
        }
        Ok(())
    }
}

fn build_merkle_v2_header(
    arity: usize, num_slots: usize, ret_slot: usize, entry_pre_blake3: [u8; 32],
    callee_edges: &[StoreWorldMerkleEdge], body_raw: &[u8; 32],
) -> Result<Vec<u8>, AstError> {
    let fixed_hdr = NssaMerkleHeaderV2 {
        arity: checked_u32(arity, "arity")?, num_slots: checked_u32(num_slots, "num_slots")?,
        ret_slot: checked_u32(ret_slot, "ret_slot")?, entry_pre_blake3,
        edge_count: checked_u32(callee_edges.len(), "callee_edges.len")?,
    };
    let mut out = Vec::with_capacity(128);
    out.extend_from_slice(&nssa_merkle_core::encode_merkle_v2_header(&fixed_hdr));
    for edge in callee_edges { encode_merkle_edge(edge, &mut out)?; }
    out.extend_from_slice(body_raw);
    Ok(out)
}

fn push_const_extents(items: &[(usize, u64)], label: &str, buf: &mut Vec<u8>) -> Result<(), AstError> {
    push_checked_u32(items.len(), label, buf)?;
    for &(a, n) in items { push_checked_u32(a, label, buf)?; buf.extend_from_slice(&n.to_le_bytes()); }
    Ok(())
}

pub(crate) fn encode_entry_pre_canonical(entry_pre: &StoreWorldEntryPre, buf: &mut Vec<u8>) -> Result<(), AstError> {
    let StoreWorldEntryPre { readable_const, writable_const, readable_slices, writable_tables, arg_bounds, has_world_token } = entry_pre;
    buf.push(u8::from(*has_world_token));
    push_const_extents(readable_const, "readable_const", buf)?;
    push_const_extents(writable_const, "writable_const", buf)?;
    push_checked_u32(readable_slices.len(), "readable_slices.len", buf)?;
    for &(p, l, m) in readable_slices {
        push_checked_u32(p, "readable_slices.ptr", buf)?;
        push_checked_u32(l, "readable_slices.len_arg", buf)?;
        buf.extend_from_slice(&m.to_le_bytes());
    }
    push_checked_u32(writable_tables.len(), "writable_tables.len", buf)?;
    for &WritableTableExtent { ptr_arg, cap_arg, elem_stride, max_cap } in writable_tables {
        push_checked_u32(ptr_arg, "writable_tables.ptr_arg", buf)?;
        push_checked_u32(cap_arg, "writable_tables.cap_arg", buf)?;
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
    Portable { callees: &'a [ResolvedBuiltinCallee], sw_callees: &'a [ResolvedSwCallee], sw_imports: &'a [ResolvedSwImport] },
    MerkleV2 { edges_by_idx: &'a BTreeMap<usize, StoreWorldMerkleEdge> },
}

fn encode_call_args(args: &[usize], out: &mut Vec<u8>) -> Result<(), AstError> {
    push_checked_u32(args.len(), "args.len", out)?;
    for &a in args { push_checked_u32(a, "arg", out)?; }
    Ok(())
}

fn encode_stmt_call(dst: usize, callee_idx: usize, callee_hash: &Blake3Hex, args: &[usize], mode: &StmtCallMode<'_>, out: &mut Vec<u8>) -> Result<(), AstError> {
    out.push(8);
    push_checked_u32(dst, "call.dst", out)?;
    match mode {
        StmtCallMode::Canonical => { push_checked_u32(callee_idx, "call.callee_idx", out)?; push_cstr_bytes(callee_hash.as_bytes(), out); }
        StmtCallMode::Portable { callees, sw_callees: _, sw_imports: _ } => {
            let resolved = callees.iter().find(|c| c.callee_idx == callee_idx)
                .ok_or_else(|| AstError::new("E_SW_PARSE", format!("portable encoding: unknown builtin callee_idx {callee_idx}")))?;
            push_checked_u32(callee_idx, "call.callee_idx", out)?;
            out.push(resolved.builtin_kind.canonical_tag());
            push_cstr_bytes(resolved.ssa_blake3.as_bytes(), out);
        }
        StmtCallMode::MerkleV2 { edges_by_idx } => {
            let Some(StoreWorldMerkleEdge::Builtin { callee_idx: edge_idx, builtin_kind_tag, callee_ssa_blake3 }) = edges_by_idx.get(&callee_idx) else {
                return Err(AstError::new("E_SW_MERKLE_UNKNOWN_CALLEE", format!("call references unknown callee_idx {callee_idx}")));
            };
            push_checked_u32(*edge_idx, "call.callee_idx", out)?;
            out.push(*builtin_kind_tag);
            out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
        }
    }
    encode_call_args(args, out)
}

fn encode_stmt_call_sw(dst: usize, callee_idx: usize, callee_hash: &Blake3Hex, args: &[usize], mode: &StmtCallMode<'_>, out: &mut Vec<u8>) -> Result<(), AstError> {
    out.push(12);
    push_checked_u32(dst, "call_sw.dst", out)?;
    push_checked_u32(callee_idx, "call_sw.callee_idx", out)?;
    match mode {
        StmtCallMode::Canonical => push_cstr_bytes(callee_hash.as_bytes(), out),
        StmtCallMode::Portable { callees: _, sw_callees, sw_imports } => {
            let (tag, hex) = if let Some(imp) = sw_imports.iter().find(|c| c.callee_idx == callee_idx) { (0x02u8, &imp.import_id_hex) }
            else if let Some(c) = sw_callees.iter().find(|c| c.callee_idx == callee_idx) { (0x01u8, &c.ssa_blake3) }
            else { return Err(AstError::new("E_SW_PARSE", format!("portable encoding: unknown CallSW callee_idx {callee_idx}"))); };
            out.push(tag); push_cstr_bytes(hex.as_bytes(), out);
        }
        StmtCallMode::MerkleV2 { edges_by_idx } => match edges_by_idx.get(&callee_idx) {
            Some(StoreWorldMerkleEdge::SwImport { callee_idx: _, depth: _, arity: _, import_id_blake3, entry_pre_blake3: _ }) => {
                if callee_hash != import_id_blake3 {
                    return Err(AstError::new("E_SW_MERKLE_CALLEE_HASH_MISMATCH", format!("call_sw callee_idx {callee_idx} hash `{callee_hash}` != SwImportId `{import_id_blake3}`")));
                }
                out.push(NSSA_TAG_EDGE_SW_IMPORT); out.extend_from_slice(&import_id_blake3.to_bytes_32()?);
            }
            Some(StoreWorldMerkleEdge::SwCallee { callee_idx: _, depth: _, arity: _, callee_ssa_blake3, entry_pre_blake3: _ }) => {
                out.push(NSSA_TAG_EDGE_SW_CALLEE); out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
            }
            Some(StoreWorldMerkleEdge::Builtin { callee_idx: _, builtin_kind_tag: _, callee_ssa_blake3: _ }) | None => {
                return Err(AstError::new("E_SW_MERKLE_UNKNOWN_CALLEE", format!("call_sw references unknown callee_idx {callee_idx}")));
            }
        },
    }
    encode_call_args(args, out)
}

fn push_tags_and_u32s(tags: &[u8], vals: &[usize], out: &mut Vec<u8>) -> Result<(), AstError> {
    out.extend_from_slice(tags);
    for &v in vals { push_checked_u32(v, "stmt.slot", out)?; }
    Ok(())
}

fn encode_stmt(stmt: &StoreWorldStmt, mode: &StmtCallMode<'_>, out: &mut Vec<u8>) -> Result<(), AstError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => { push_tags_and_u32s(&[1], &[*dst], out)?; out.extend_from_slice(&imm.to_le_bytes()); }
        StoreWorldStmt::Copy { dst, src } => push_tags_and_u32s(&[2], &[*dst, *src], out)?,
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => push_tags_and_u32s(&[3, op.canonical_tag()], &[*dst, *lhs, *rhs], out)?,
        StoreWorldStmt::Load { rc, width, dst, base, idx } => push_tags_and_u32s(&[4, rc.canonical_tag(), width.canonical_tag()], &[*dst, *base, *idx], out)?,
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => push_tags_and_u32s(&[5, rc.canonical_tag(), width.canonical_tag()], &[*dst, *base, *idx], out)?,
        StoreWorldStmt::Store { rc, width, base, idx, val } => push_tags_and_u32s(&[6, rc.canonical_tag(), width.canonical_tag()], &[*base, *idx, *val], out)?,
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => push_tags_and_u32s(&[7, rc.canonical_tag(), width.canonical_tag()], &[*base, *idx, *val], out)?,
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => encode_stmt_call(*dst, *callee_idx, callee_hash, args, mode, out)?,
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => encode_stmt_call_sw(*dst, *callee_idx, callee_hash, args, mode, out)?,
        StoreWorldStmt::IfNz { cond, then_body, else_body } => { push_tags_and_u32s(&[9], &[*cond], out)?; encode_stmt(then_body, mode, out)?; encode_stmt(else_body, mode, out)?; }
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => { push_tags_and_u32s(&[10], &[*count_slot, *iter_slot], out)?; encode_stmt(body, mode, out)?; }
        StoreWorldStmt::BreakIf { cond_slot } => push_tags_and_u32s(&[13], &[*cond_slot], out)?,
        StoreWorldStmt::Pair(a, b) => { out.push(11); encode_stmt(a, mode, out)?; encode_stmt(b, mode, out)?; }
    }
    Ok(())
}

pub struct StoreWorldHashInputs<'a> {
    pub arity: usize, pub num_slots: usize, pub frame_bytes: usize, pub ret_slot: usize,
    pub body: &'a StoreWorldStmt, pub entry_pre: &'a StoreWorldEntryPre,
    pub callees: &'a [ResolvedBuiltinCallee], pub sw_callees: &'a [ResolvedSwCallee], pub sw_imports: &'a [ResolvedSwImport],
}

pub fn compute_store_world_ssa_blake3(inputs: StoreWorldHashInputs<'_>) -> Result<Blake3Hex, AstError> {
    let StoreWorldHashInputs { arity, num_slots, frame_bytes, ret_slot, body, entry_pre, callees, sw_callees, sw_imports } = inputs;
    let mut buf = Vec::with_capacity(512);
    for (v, l) in [(arity, "arity"), (num_slots, "num_slots"), (frame_bytes, "frame_bytes"), (ret_slot, "ret_slot")] { push_checked_u32(v, l, &mut buf)?; }
    encode_entry_pre_canonical(entry_pre, &mut buf)?;
    push_checked_u32(callees.len(), "callees.len", &mut buf)?;
    for ResolvedBuiltinCallee { callee_idx: _, builtin_kind, canonical_name: _, arity: _, static_stack_bytes: _, ssa_blake3, raw_text_blake3 } in callees {
        buf.push(builtin_kind.canonical_tag()); push_cstr_bytes(ssa_blake3.as_bytes(), &mut buf); push_cstr_bytes(raw_text_blake3.as_bytes(), &mut buf);
    }
    if !sw_callees.is_empty() {
        buf.push(0xFE); push_checked_u32(sw_callees.len(), "sw_callees.len", &mut buf)?;
        for ResolvedSwCallee { callee_idx, canonical_name: _, depth: _, arity: _, static_stack_bytes: _, ssa_blake3, raw_text_blake3, entry_pre: _ } in sw_callees {
            push_checked_u32(*callee_idx, "sw_callees.callee_idx", &mut buf)?; push_cstr_bytes(ssa_blake3.as_bytes(), &mut buf); push_cstr_bytes(raw_text_blake3.as_bytes(), &mut buf);
        }
    }
    if !sw_imports.is_empty() {
        buf.push(0xFD); push_checked_u32(sw_imports.len(), "sw_imports.len", &mut buf)?;
        for ResolvedSwImport { callee_idx, diagnostic_label: _, import_id_hex, depth: _, arity, static_stack_bytes: _, entry_pre: _ } in sw_imports {
            push_checked_u32(*callee_idx, "sw_imports.callee_idx", &mut buf)?; push_checked_u32(*arity, "sw_imports.arity", &mut buf)?; push_cstr_bytes(import_id_hex.as_bytes(), &mut buf);
        }
    }
    encode_stmt(body, &StmtCallMode::Canonical, &mut buf)?;
    Blake3Hex::parse(&blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf))
}

fn push_portable_sw_entry(callee_idx: usize, depth: usize, arity: usize, id: &Blake3Hex, pre: &StoreWorldEntryPre, buf: &mut Vec<u8>) -> Result<(), AstError> {
    push_checked_u32(callee_idx, "sw.callee_idx", buf)?;
    push_checked_u32(depth, "sw.depth", buf)?;
    push_checked_u32(arity, "sw.arity", buf)?;
    push_cstr_bytes(id.as_bytes(), buf);
    encode_entry_pre_canonical(pre, buf)
}

pub fn compute_portable_store_world_prog_blake3(prog: &StoreWorldSsaProgram) -> Result<[u8; 32], AstError> {
    let StoreWorldSsaProgram { fn_name: _, arity, num_slots, frame_bytes: _, body, ret_slot, entry_pre, callees, sw_callees, sw_imports, ssa_blake3: _, _def_init_checked: _ } = prog;
    let mut buf = Vec::with_capacity(512);
    for (v, l) in [(*arity, "arity"), (*num_slots, "num_slots"), (*ret_slot, "ret_slot")] { push_checked_u32(v, l, &mut buf)?; }
    encode_entry_pre_canonical(entry_pre, &mut buf)?;
    push_checked_u32(callees.len(), "callees.len", &mut buf)?;
    for ResolvedBuiltinCallee { callee_idx, builtin_kind, canonical_name: _, arity: _, static_stack_bytes: _, ssa_blake3, raw_text_blake3: _ } in callees {
        push_checked_u32(*callee_idx, "callees.callee_idx", &mut buf)?; buf.push(builtin_kind.canonical_tag()); push_cstr_bytes(ssa_blake3.as_bytes(), &mut buf);
    }
    push_checked_u32(sw_imports.len(), "sw_imports.len", &mut buf)?;
    for ResolvedSwImport { callee_idx, diagnostic_label: _, import_id_hex, depth, arity: imp_arity, static_stack_bytes: _, entry_pre: imp_pre } in sw_imports {
        push_portable_sw_entry(*callee_idx, *depth, *imp_arity, import_id_hex, imp_pre, &mut buf)?;
    }
    push_checked_u32(sw_callees.len(), "sw_callees.len", &mut buf)?;
    for ResolvedSwCallee { callee_idx, canonical_name: _, depth, arity: swc_arity, static_stack_bytes: _, ssa_blake3, raw_text_blake3: _, entry_pre: swc_pre } in sw_callees {
        push_portable_sw_entry(*callee_idx, *depth, *swc_arity, ssa_blake3, swc_pre, &mut buf)?;
    }
    encode_stmt(body, &StmtCallMode::Portable { callees, sw_callees, sw_imports }, &mut buf)?;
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
            out.extend_from_slice(&nssa_merkle_core::encode_merkle_edge_builtin(
                checked_u32(*callee_idx, "edge.builtin.callee_idx")?, *builtin_kind_tag, &callee_ssa_blake3.to_bytes_32()?,
            ));
        }
        StoreWorldMerkleEdge::SwImport { callee_idx, depth, arity, import_id_blake3: target, entry_pre_blake3 }
        | StoreWorldMerkleEdge::SwCallee { callee_idx, depth, arity, callee_ssa_blake3: target, entry_pre_blake3 } => {
            let tag = match edge { StoreWorldMerkleEdge::SwImport { callee_idx: _, depth: _, arity: _, import_id_blake3: _, entry_pre_blake3: _ } => NSSA_TAG_EDGE_SW_IMPORT, _ => NSSA_TAG_EDGE_SW_CALLEE };
            let encoded = nssa_merkle_core::encode_merkle_edge_sw(
                tag, checked_u32(*callee_idx, "edge.sw.callee_idx")?, checked_u32(*depth, "edge.sw.depth")?,
                checked_u32(*arity, "edge.sw.arity")?, &target.to_bytes_32()?, &entry_pre_blake3.to_bytes_32()?,
            ).map_err(|e| AstError::new("E_SW_PARSE", format!("merkle edge encode failed: {e:?}")))?;
            out.extend_from_slice(&encoded);
        }
    }
    Ok(())
}

pub fn hash_store_world_as_merkle_v2(prog: &StoreWorldSsaProgram) -> Result<StoreWorldMerkleNode, AstError> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}

pub fn hash_store_world_as_merkle_v2_with_alias(prog: &StoreWorldSsaProgram, source_path_hint: Option<&str>) -> Result<StoreWorldMerkleNode, AstError> {
    let StoreWorldSsaProgram { fn_name, arity, num_slots, frame_bytes: _, body, ret_slot, entry_pre, callees, sw_callees, sw_imports, ssa_blake3: _, _def_init_checked: _ } = prog;
    let (entry_pre_raw, entry_pre_blake3) = hash_entry_pre_v2(entry_pre)?;
    let mut edges_by_idx = BTreeMap::new();
    let mut push_edge = |idx: usize, edge: StoreWorldMerkleEdge| -> Result<(), AstError> {
        if edges_by_idx.insert(idx, edge).is_some() {
            return Err(AstError::new("E_SW_MERKLE_DUPLICATE_CALLEE_IDX", format!("duplicate callee_idx {idx}")));
        }
        Ok(())
    };
    for ResolvedBuiltinCallee { callee_idx, builtin_kind, canonical_name: _, arity: _, static_stack_bytes: _, ssa_blake3, raw_text_blake3: _ } in callees {
        push_edge(*callee_idx, StoreWorldMerkleEdge::Builtin { callee_idx: *callee_idx, builtin_kind_tag: builtin_kind.canonical_tag(), callee_ssa_blake3: ssa_blake3.clone() })?;
    }
    for ResolvedSwImport { callee_idx, diagnostic_label: _, import_id_hex, depth, arity: imp_arity, static_stack_bytes: _, entry_pre: imp_pre } in sw_imports {
        let (_, imp_pre_b3) = hash_entry_pre_v2(imp_pre)?;
        push_edge(*callee_idx, StoreWorldMerkleEdge::SwImport { callee_idx: *callee_idx, depth: *depth, arity: *imp_arity, import_id_blake3: import_id_hex.clone(), entry_pre_blake3: imp_pre_b3 })?;
    }
    for ResolvedSwCallee { callee_idx, canonical_name: _, depth, arity: swc_arity, static_stack_bytes: _, ssa_blake3, raw_text_blake3: _, entry_pre: swc_pre } in sw_callees {
        let (_, swc_pre_b3) = hash_entry_pre_v2(swc_pre)?;
        push_edge(*callee_idx, StoreWorldMerkleEdge::SwCallee { callee_idx: *callee_idx, depth: *depth, arity: *swc_arity, callee_ssa_blake3: ssa_blake3.clone(), entry_pre_blake3: swc_pre_b3 })?;
    }

    let callee_diagnostic_labels: BTreeMap<usize, String> = callees.iter().map(|c| (c.callee_idx, c.canonical_name.clone()))
        .chain(sw_imports.iter().map(|i| (i.callee_idx, i.diagnostic_label.clone())))
        .chain(sw_callees.iter().map(|c| (c.callee_idx, c.canonical_name.clone()))).collect();
    let callee_edges: Vec<StoreWorldMerkleEdge> = edges_by_idx.values().cloned().collect();

    let mut body_bytes = Vec::with_capacity(256);
    encode_stmt(body, &StmtCallMode::MerkleV2 { edges_by_idx: &edges_by_idx }, &mut body_bytes)?;
    let body_raw = blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, &body_bytes);
    let mut canonical_bytes = build_merkle_v2_header(*arity, *num_slots, *ret_slot, entry_pre_raw, &callee_edges, &body_raw)?;
    canonical_bytes.extend_from_slice(&body_bytes);

    let merkle_blake3 = Blake3Hex::from_digest_bytes(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &canonical_bytes));
    let mut aliases = BTreeMap::new();
    aliases.insert(fn_name.clone(), merkle_blake3.clone());
    let node = StoreWorldMerkleNode {
        schema: MERKLE_SCHEMA.to_string(), node_kind: SW_MERKLE_NODE_KIND.to_string(),
        merkle_blake3, entry_pre_blake3, body_blake3: Blake3Hex::from_digest_bytes(&body_raw),
        arity: *arity, num_slots: *num_slots, ret_slot: *ret_slot, callee_edges,
        canonical_bytes_hex: encode_hex_bytes(&canonical_bytes),
        export_alias_side_table: ExportAliasSideTable {
            schema: EXPORT_ALIAS_SIDE_TABLE_SCHEMA.to_string(), root_export_alias: fn_name.clone(),
            aliases, callee_diagnostic_labels, source_path_hint: source_path_hint.map(ToOwned::to_owned),
        },
    };
    node.verify_digest()?;
    Ok(node)
}
