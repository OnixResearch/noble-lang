#![forbid(unsafe_code)]
use crate::ast::{
    ensure, AstError, Blake3Hex, CallKind, ResolvedBuiltinCallee, ResolvedSwCallee,
    ResolvedSwImport, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    WritableTableExtent,
};
use alloc::{
    borrow::ToOwned,
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
pub use noble_pcc_elf_core::nssa_merkle_core::checked_usize_to_u32;
use noble_pcc_elf_core::{
    nssa_merkle_core::{
        self, NssaMerkleCoreError, NssaMerkleHeaderV2, NSSA_TAG_EDGE_SW_CALLEE,
        NSSA_TAG_EDGE_SW_IMPORT,
    },
    tcb_parsers::strict_json_core::decode_hex_nibble,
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
pub fn blake3_domain(domain: &str, data: &[u8]) -> String {
    encode_hex_bytes(&blake3_domain_raw(domain, data))
}
pub fn encode_hex_bytes(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    bytes
        .iter()
        .flat_map(|&b| {
            [
                char::from(LUT[usize::from(b >> 4)]),
                char::from(LUT[usize::from(b & 0xf)]),
            ]
        })
        .collect()
}
pub fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, AstError> {
    ensure!(
        hex.len().is_multiple_of(2),
        AstError::new("E_SW_MERKLE_HEX", format!("odd hex len {}", hex.len()))
    );
    let nib = |c: u8| {
        decode_hex_nibble(c)
            .map_err(|_| AstError::new("E_SW_MERKLE_HEX", format!("non-hex 0x{c:02x}")))
    };
    hex.as_bytes()
        .chunks_exact(2)
        .map(|c| Ok((nib(c[0])? << 4) | nib(c[1])?))
        .collect()
}
pub(crate) fn checked_u32(val: usize, label: &str) -> Result<u32, AstError> {
    checked_usize_to_u32(val)
        .map_err(|_| AstError::new("E_SW_PARSE", format!("`{label}`={val} > u32::MAX")))
}
fn push_u32s(vals: &[usize], label: &str, out: &mut Vec<u8>) -> Result<(), AstError> {
    vals.iter().try_for_each(|&v| {
        out.extend_from_slice(&checked_u32(v, label)?.to_le_bytes());
        Ok(())
    })
}
pub(crate) fn push_u64s(vals: &[u64], out: &mut Vec<u8>) {
    vals.iter()
        .for_each(|&v| out.extend_from_slice(&v.to_le_bytes()));
}
pub(crate) fn push_cstr(bytes: &[u8], out: &mut Vec<u8>) {
    out.extend_from_slice(bytes);
    out.push(0);
}
fn push_tags_u32s(tags: &[u8], vals: &[usize], out: &mut Vec<u8>) -> Result<(), AstError> {
    out.extend_from_slice(tags);
    push_u32s(vals, "stmt.slot", out)
}
pub(crate) fn push_list_with<T, E>(
    items: &[T],
    label: &str,
    out: &mut Vec<u8>,
    map_err: impl Fn(AstError) -> E,
    f: impl Fn(&T, &mut Vec<u8>) -> Result<(), E>,
) -> Result<(), E> {
    out.extend_from_slice(
        &checked_u32(items.len(), label)
            .map_err(map_err)?
            .to_le_bytes(),
    );
    items.iter().try_for_each(|x| f(x, out))
}
fn push_list<T>(
    items: &[T],
    label: &str,
    out: &mut Vec<u8>,
    f: impl Fn(&T, &mut Vec<u8>) -> Result<(), AstError>,
) -> Result<(), AstError> {
    push_list_with(items, label, out, |e| e, f)
}
#[derive(Clone, Debug, PartialEq, Eq)]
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
            Self::Builtin {
                callee_idx,
                builtin_kind_tag: _,
                callee_ssa_blake3: _,
            }
            | Self::SwImport {
                callee_idx,
                depth: _,
                arity: _,
                import_id_blake3: _,
                entry_pre_blake3: _,
            }
            | Self::SwCallee {
                callee_idx,
                depth: _,
                arity: _,
                callee_ssa_blake3: _,
                entry_pre_blake3: _,
            } => *callee_idx,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportAliasSideTable {
    pub schema: String,
    pub root_export_alias: String,
    pub aliases: BTreeMap<String, Blake3Hex>,
    pub callee_diagnostic_labels: BTreeMap<usize, String>,
    pub source_path_hint: Option<String>,
}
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
        ensure!(
            schema == MERKLE_SCHEMA,
            AstError::new("E_SW_MERKLE_SCHEMA", format!("bad schema `{schema}`"))
        );
        ensure!(
            node_kind == SW_MERKLE_NODE_KIND,
            AstError::new("E_SW_MERKLE_KIND", format!("bad node_kind `{node_kind}`"))
        );
        let (raw, exp_body) = (
            decode_hex_bytes(canonical_bytes_hex)?,
            body_blake3.to_bytes_32()?,
        );
        let exp_hdr = build_merkle_v2_header(
            *arity,
            *num_slots,
            *ret_slot,
            entry_pre_blake3.to_bytes_32()?,
            callee_edges,
            &exp_body,
        )?;
        let body_start = nssa_merkle_core::verify_merkle_v2_header_prefix_and_body(&raw, &exp_hdr)
            .map_err(|e| {
                AstError::new(
                    if matches!(e, NssaMerkleCoreError::EmptyBodySlice) {
                        "E_SW_MERKLE_BODY_DIGEST_MISMATCH"
                    } else {
                        "E_SW_MERKLE_HEADER_MISMATCH"
                    },
                    "header/body mismatch",
                )
            })?;
        ensure!(
            blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, &raw[body_start..]) == exp_body,
            AstError::new("E_SW_MERKLE_BODY_DIGEST_MISMATCH", "body_blake3 mismatch")
        );
        ensure!(
            encode_hex_bytes(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &raw))
                == merkle_blake3.as_str(),
            AstError::new("E_SW_MERKLE_DIGEST_MISMATCH", "merkle_blake3 mismatch")
        );
        Ok(())
    }
}
fn build_merkle_v2_header(
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
    entry_pre_blake3: [u8; 32],
    edges: &[StoreWorldMerkleEdge],
    body_raw: &[u8; 32],
) -> Result<Vec<u8>, AstError> {
    let mut out = Vec::with_capacity(128);
    out.extend_from_slice(&nssa_merkle_core::encode_merkle_v2_header(
        &NssaMerkleHeaderV2 {
            arity: checked_u32(arity, "arity")?,
            num_slots: checked_u32(num_slots, "num_slots")?,
            ret_slot: checked_u32(ret_slot, "ret_slot")?,
            entry_pre_blake3,
            edge_count: checked_u32(edges.len(), "edges")?,
        },
    ));
    for e in edges {
        encode_merkle_edge(e, &mut out)?;
    }
    out.extend_from_slice(body_raw);
    Ok(out)
}
pub(crate) fn encode_entry_pre_canonical(
    entry_pre: &StoreWorldEntryPre,
    buf: &mut Vec<u8>,
) -> Result<(), AstError> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = entry_pre;
    buf.push(u8::from(*has_world_token));
    for (items, lbl) in [
        (readable_const, "readable_const"),
        (writable_const, "writable_const"),
    ] {
        push_list(items, lbl, buf, |&(a, n), o| {
            push_u32s(&[a], lbl, o)?;
            push_u64s(&[n], o);
            Ok(())
        })?;
    }
    push_list(readable_slices, "readable_slices", buf, |&(p, l, m), o| {
        push_u32s(&[p, l], "readable_slices", o)?;
        push_u64s(&[m], o);
        Ok(())
    })?;
    push_list(
        writable_tables,
        "writable_tables",
        buf,
        |&WritableTableExtent {
             ptr_arg,
             cap_arg,
             elem_stride,
             max_cap,
         },
         o| {
            push_u32s(&[ptr_arg, cap_arg], "writable_tables", o)?;
            push_u64s(&[elem_stride, max_cap], o);
            Ok(())
        },
    )?;
    push_list(arg_bounds, "arg_bounds", buf, |&(a, lo, hi), o| {
        push_u32s(&[a], "arg_bounds", o)?;
        push_u64s(&[lo, hi], o);
        Ok(())
    })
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
fn encode_call_site(
    kind: CallKind,
    dst: usize,
    idx: usize,
    hash: &Blake3Hex,
    args: &[usize],
    mode: &StmtCallMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), AstError> {
    match kind {
        CallKind::Builtin => {
            push_tags_u32s(&[8], &[dst], out)?;
            match mode {
                StmtCallMode::Canonical => {
                    push_u32s(&[idx], "call", out)?;
                    push_cstr(hash.as_bytes(), out);
                }
                StmtCallMode::Portable {
                    callees,
                    sw_callees: _,
                    sw_imports: _,
                } => {
                    let r = callees
                        .iter()
                        .find(|c| c.callee_idx == idx)
                        .ok_or_else(|| {
                            AstError::new("E_SW_PARSE", format!("unknown callee {idx}"))
                        })?;
                    push_u32s(&[idx], "call", out)?;
                    out.push(r.builtin_kind.canonical_tag());
                    push_cstr(r.ssa_blake3.as_bytes(), out);
                }
                StmtCallMode::MerkleV2 { edges_by_idx } => {
                    let Some(StoreWorldMerkleEdge::Builtin {
                        callee_idx: ei,
                        builtin_kind_tag,
                        callee_ssa_blake3,
                    }) = edges_by_idx.get(&idx)
                    else {
                        return Err(AstError::new(
                            "E_SW_MERKLE_UNKNOWN_CALLEE",
                            format!("unknown callee {idx}"),
                        ));
                    };
                    push_u32s(&[*ei], "call", out)?;
                    out.push(*builtin_kind_tag);
                    out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
                }
            }
        }
        CallKind::StoreWorld => {
            push_tags_u32s(&[12], &[dst, idx], out)?;
            match mode {
                StmtCallMode::Canonical => push_cstr(hash.as_bytes(), out),
                StmtCallMode::Portable {
                    callees: _,
                    sw_callees,
                    sw_imports,
                } => {
                    let (t, h) = sw_imports
                        .iter()
                        .find(|c| c.callee_idx == idx)
                        .map(|i| (2u8, &i.import_id_hex))
                        .or_else(|| {
                            sw_callees
                                .iter()
                                .find(|c| c.callee_idx == idx)
                                .map(|c| (1u8, &c.ssa_blake3))
                        })
                        .ok_or_else(|| {
                            AstError::new("E_SW_PARSE", format!("unknown call_sw {idx}"))
                        })?;
                    out.push(t);
                    push_cstr(h.as_bytes(), out);
                }
                StmtCallMode::MerkleV2 { edges_by_idx } => match edges_by_idx.get(&idx) {
                    Some(StoreWorldMerkleEdge::SwImport {
                        callee_idx: _,
                        depth: _,
                        arity: _,
                        import_id_blake3,
                        entry_pre_blake3: _,
                    }) => {
                        ensure!(
                            hash == import_id_blake3,
                            AstError::new(
                                "E_SW_MERKLE_CALLEE_HASH_MISMATCH",
                                "call_sw hash mismatch"
                            )
                        );
                        out.push(NSSA_TAG_EDGE_SW_IMPORT);
                        out.extend_from_slice(&import_id_blake3.to_bytes_32()?);
                    }
                    Some(StoreWorldMerkleEdge::SwCallee {
                        callee_idx: _,
                        depth: _,
                        arity: _,
                        callee_ssa_blake3,
                        entry_pre_blake3: _,
                    }) => {
                        out.push(NSSA_TAG_EDGE_SW_CALLEE);
                        out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
                    }
                    _ => {
                        return Err(AstError::new(
                            "E_SW_MERKLE_UNKNOWN_CALLEE",
                            format!("unknown call_sw {idx}"),
                        ))
                    }
                },
            }
        }
    }
    push_list(args, "args", out, |&a, o| push_u32s(&[a], "arg", o))
}
fn encode_stmt(
    stmt: &StoreWorldStmt,
    mode: &StmtCallMode<'_>,
    out: &mut Vec<u8>,
) -> Result<(), AstError> {
    match stmt {
        StoreWorldStmt::Nop => out.push(0),
        StoreWorldStmt::SetConst { dst, imm } => {
            push_tags_u32s(&[1], &[*dst], out)?;
            push_u64s(&[*imm], out);
        }
        StoreWorldStmt::Copy { dst, src } => push_tags_u32s(&[2], &[*dst, *src], out)?,
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            push_tags_u32s(&[3, op.canonical_tag()], &[*dst, *lhs, *rhs], out)?
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst: a,
            base: b,
            idx: c,
        } => push_tags_u32s(
            &[4, rc.canonical_tag(), width.canonical_tag()],
            &[*a, *b, *c],
            out,
        )?,
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst: a,
            base: b,
            idx: c,
        } => push_tags_u32s(
            &[5, rc.canonical_tag(), width.canonical_tag()],
            &[*a, *b, *c],
            out,
        )?,
        StoreWorldStmt::Store {
            rc,
            width,
            base: a,
            idx: b,
            val: c,
        } => push_tags_u32s(
            &[6, rc.canonical_tag(), width.canonical_tag()],
            &[*a, *b, *c],
            out,
        )?,
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base: a,
            idx: b,
            val: c,
        } => push_tags_u32s(
            &[7, rc.canonical_tag(), width.canonical_tag()],
            &[*a, *b, *c],
            out,
        )?,
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => encode_call_site(
            CallKind::Builtin,
            *dst,
            *callee_idx,
            callee_hash,
            args,
            mode,
            out,
        )?,
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => encode_call_site(
            CallKind::StoreWorld,
            *dst,
            *callee_idx,
            callee_hash,
            args,
            mode,
            out,
        )?,
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            push_tags_u32s(&[9], &[*cond], out)?;
            encode_stmt(then_body, mode, out)?;
            encode_stmt(else_body, mode, out)?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            push_tags_u32s(&[10], &[*count_slot, *iter_slot], out)?;
            encode_stmt(body, mode, out)?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => push_tags_u32s(&[13], &[*cond_slot], out)?,
        StoreWorldStmt::Pair(a, b) => {
            out.push(11);
            encode_stmt(a, mode, out)?;
            encode_stmt(b, mode, out)?;
        }
    }
    Ok(())
}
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
pub fn compute_store_world_ssa_blake3(
    inputs: StoreWorldHashInputs<'_>,
) -> Result<Blake3Hex, AstError> {
    let StoreWorldHashInputs {
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        body,
        entry_pre,
        callees,
        sw_callees,
        sw_imports,
    } = inputs;
    let mut buf = Vec::with_capacity(512);
    push_u32s(
        &[arity, num_slots, frame_bytes, ret_slot],
        "header",
        &mut buf,
    )?;
    encode_entry_pre_canonical(entry_pre, &mut buf)?;
    push_list(
        callees,
        "callees",
        &mut buf,
        |ResolvedBuiltinCallee {
             callee_idx: _,
             builtin_kind,
             canonical_name: _,
             arity: _,
             static_stack_bytes: _,
             ssa_blake3,
             raw_text_blake3,
         },
         o| {
            o.push(builtin_kind.canonical_tag());
            push_cstr(ssa_blake3.as_bytes(), o);
            push_cstr(raw_text_blake3.as_bytes(), o);
            Ok(())
        },
    )?;
    if !sw_callees.is_empty() {
        buf.push(0xFE);
        push_list(
            sw_callees,
            "sw_callees",
            &mut buf,
            |ResolvedSwCallee {
                 callee_idx,
                 canonical_name: _,
                 depth: _,
                 arity: _,
                 static_stack_bytes: _,
                 ssa_blake3,
                 raw_text_blake3,
                 entry_pre: _,
             },
             o| {
                push_u32s(&[*callee_idx], "sw_callees", o)?;
                push_cstr(ssa_blake3.as_bytes(), o);
                push_cstr(raw_text_blake3.as_bytes(), o);
                Ok(())
            },
        )?;
    }
    if !sw_imports.is_empty() {
        buf.push(0xFD);
        push_list(
            sw_imports,
            "sw_imports",
            &mut buf,
            |ResolvedSwImport {
                 callee_idx,
                 diagnostic_label: _,
                 import_id_hex,
                 depth: _,
                 arity,
                 static_stack_bytes: _,
                 entry_pre: _,
             },
             o| {
                push_u32s(&[*callee_idx, *arity], "sw_imports", o)?;
                push_cstr(import_id_hex.as_bytes(), o);
                Ok(())
            },
        )?;
    }
    encode_stmt(body, &StmtCallMode::Canonical, &mut buf)?;
    Blake3Hex::parse(&blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf))
}
fn push_portable_sw_entry(
    callee_idx: usize,
    depth: usize,
    arity: usize,
    id: &Blake3Hex,
    pre: &StoreWorldEntryPre,
    buf: &mut Vec<u8>,
) -> Result<(), AstError> {
    push_u32s(&[callee_idx, depth, arity], "sw", buf)?;
    push_cstr(id.as_bytes(), buf);
    encode_entry_pre_canonical(pre, buf)
}
pub fn compute_portable_store_world_prog_blake3(
    prog: &StoreWorldSsaProgram,
) -> Result<[u8; 32], AstError> {
    let StoreWorldSsaProgram {
        fn_name: _,
        arity,
        num_slots,
        frame_bytes: _,
        body,
        ret_slot,
        entry_pre,
        callees,
        sw_callees,
        sw_imports,
        ssa_blake3: _,
        _def_init_checked: _,
    } = prog;
    let mut buf = Vec::with_capacity(512);
    push_u32s(&[*arity, *num_slots, *ret_slot], "header", &mut buf)?;
    encode_entry_pre_canonical(entry_pre, &mut buf)?;
    push_list(
        callees,
        "callees",
        &mut buf,
        |ResolvedBuiltinCallee {
             callee_idx,
             builtin_kind,
             canonical_name: _,
             arity: _,
             static_stack_bytes: _,
             ssa_blake3,
             raw_text_blake3: _,
         },
         o| {
            push_u32s(&[*callee_idx], "callees", o)?;
            o.push(builtin_kind.canonical_tag());
            push_cstr(ssa_blake3.as_bytes(), o);
            Ok(())
        },
    )?;
    push_list(
        sw_imports,
        "sw_imports",
        &mut buf,
        |ResolvedSwImport {
             callee_idx,
             diagnostic_label: _,
             import_id_hex,
             depth,
             arity: a,
             static_stack_bytes: _,
             entry_pre: p,
         },
         o| push_portable_sw_entry(*callee_idx, *depth, *a, import_id_hex, p, o),
    )?;
    push_list(
        sw_callees,
        "sw_callees",
        &mut buf,
        |ResolvedSwCallee {
             callee_idx,
             canonical_name: _,
             depth,
             arity: a,
             static_stack_bytes: _,
             ssa_blake3,
             raw_text_blake3: _,
             entry_pre: p,
         },
         o| push_portable_sw_entry(*callee_idx, *depth, *a, ssa_blake3, p, o),
    )?;
    encode_stmt(
        body,
        &StmtCallMode::Portable {
            callees,
            sw_callees,
            sw_imports,
        },
        &mut buf,
    )?;
    Ok(blake3_domain_raw(SW_PORTABLE_PROG_DOMAIN, &buf))
}
fn hash_entry_pre_v2(pre: &StoreWorldEntryPre) -> Result<([u8; 32], Blake3Hex), AstError> {
    let mut b = Vec::with_capacity(128);
    encode_entry_pre_canonical(pre, &mut b)?;
    let r = blake3_domain_raw(SW_MERKLE_ENTRY_PRE_DOMAIN, &b);
    Ok((r, Blake3Hex::from_digest_bytes(&r)))
}
fn encode_merkle_edge(edge: &StoreWorldMerkleEdge, out: &mut Vec<u8>) -> Result<(), AstError> {
    match edge {
        StoreWorldMerkleEdge::Builtin {
            callee_idx,
            builtin_kind_tag,
            callee_ssa_blake3,
        } => out.extend_from_slice(&nssa_merkle_core::encode_merkle_edge_builtin(
            checked_u32(*callee_idx, "edge")?,
            *builtin_kind_tag,
            &callee_ssa_blake3.to_bytes_32()?,
        )),
        StoreWorldMerkleEdge::SwImport {
            callee_idx,
            depth,
            arity,
            import_id_blake3: t,
            entry_pre_blake3: p,
        }
        | StoreWorldMerkleEdge::SwCallee {
            callee_idx,
            depth,
            arity,
            callee_ssa_blake3: t,
            entry_pre_blake3: p,
        } => out.extend_from_slice(
            &nssa_merkle_core::encode_merkle_edge_sw(
                if matches!(
                    edge,
                    StoreWorldMerkleEdge::SwImport {
                        callee_idx: _,
                        depth: _,
                        arity: _,
                        import_id_blake3: _,
                        entry_pre_blake3: _
                    }
                ) {
                    NSSA_TAG_EDGE_SW_IMPORT
                } else {
                    NSSA_TAG_EDGE_SW_CALLEE
                },
                checked_u32(*callee_idx, "edge")?,
                checked_u32(*depth, "edge")?,
                checked_u32(*arity, "edge")?,
                &t.to_bytes_32()?,
                &p.to_bytes_32()?,
            )
            .map_err(|e| AstError::new("E_SW_PARSE", format!("merkle edge: {e:?}")))?,
        ),
    }
    Ok(())
}
pub fn hash_store_world_as_merkle_v2(
    prog: &StoreWorldSsaProgram,
) -> Result<StoreWorldMerkleNode, AstError> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}
pub fn hash_store_world_as_merkle_v2_with_alias(
    prog: &StoreWorldSsaProgram,
    source_path_hint: Option<&str>,
) -> Result<StoreWorldMerkleNode, AstError> {
    let StoreWorldSsaProgram {
        fn_name,
        arity,
        num_slots,
        frame_bytes: _,
        body,
        ret_slot,
        entry_pre,
        callees,
        sw_callees,
        sw_imports,
        ssa_blake3: _,
        _def_init_checked: _,
    } = prog;
    let ((entry_pre_raw, entry_pre_blake3), mut edges_by_idx) =
        (hash_entry_pre_v2(entry_pre)?, BTreeMap::new());
    let mut push_edge = |idx: usize, edge: StoreWorldMerkleEdge| {
        ensure!(
            edges_by_idx.insert(idx, edge).is_none(),
            AstError::new(
                "E_SW_MERKLE_DUPLICATE_CALLEE_IDX",
                format!("dup callee_idx {idx}")
            )
        );
        Ok(())
    };
    for ResolvedBuiltinCallee {
        callee_idx,
        builtin_kind,
        canonical_name: _,
        arity: _,
        static_stack_bytes: _,
        ssa_blake3,
        raw_text_blake3: _,
    } in callees
    {
        push_edge(
            *callee_idx,
            StoreWorldMerkleEdge::Builtin {
                callee_idx: *callee_idx,
                builtin_kind_tag: builtin_kind.canonical_tag(),
                callee_ssa_blake3: ssa_blake3.clone(),
            },
        )?;
    }
    for ResolvedSwImport {
        callee_idx,
        diagnostic_label: _,
        import_id_hex,
        depth,
        arity: a,
        static_stack_bytes: _,
        entry_pre: p,
    } in sw_imports
    {
        push_edge(
            *callee_idx,
            StoreWorldMerkleEdge::SwImport {
                callee_idx: *callee_idx,
                depth: *depth,
                arity: *a,
                import_id_blake3: import_id_hex.clone(),
                entry_pre_blake3: hash_entry_pre_v2(p)?.1,
            },
        )?;
    }
    for ResolvedSwCallee {
        callee_idx,
        canonical_name: _,
        depth,
        arity: a,
        static_stack_bytes: _,
        ssa_blake3,
        raw_text_blake3: _,
        entry_pre: p,
    } in sw_callees
    {
        push_edge(
            *callee_idx,
            StoreWorldMerkleEdge::SwCallee {
                callee_idx: *callee_idx,
                depth: *depth,
                arity: *a,
                callee_ssa_blake3: ssa_blake3.clone(),
                entry_pre_blake3: hash_entry_pre_v2(p)?.1,
            },
        )?;
    }
    let (callee_diagnostic_labels, callee_edges, mut body_bytes): (_, Vec<_>, Vec<u8>) = (
        callees
            .iter()
            .map(|c| (c.callee_idx, c.canonical_name.clone()))
            .chain(
                sw_imports
                    .iter()
                    .map(|i| (i.callee_idx, i.diagnostic_label.clone())),
            )
            .chain(
                sw_callees
                    .iter()
                    .map(|c| (c.callee_idx, c.canonical_name.clone())),
            )
            .collect(),
        edges_by_idx.values().cloned().collect(),
        Vec::with_capacity(256),
    );
    encode_stmt(
        body,
        &StmtCallMode::MerkleV2 {
            edges_by_idx: &edges_by_idx,
        },
        &mut body_bytes,
    )?;
    let body_raw = blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, &body_bytes);
    let mut canonical_bytes = build_merkle_v2_header(
        *arity,
        *num_slots,
        *ret_slot,
        entry_pre_raw,
        &callee_edges,
        &body_raw,
    )?;
    canonical_bytes.extend_from_slice(&body_bytes);
    let merkle_blake3 =
        Blake3Hex::from_digest_bytes(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &canonical_bytes));
    let node = StoreWorldMerkleNode {
        schema: MERKLE_SCHEMA.to_string(),
        node_kind: SW_MERKLE_NODE_KIND.to_string(),
        merkle_blake3: merkle_blake3.clone(),
        entry_pre_blake3,
        body_blake3: Blake3Hex::from_digest_bytes(&body_raw),
        arity: *arity,
        num_slots: *num_slots,
        ret_slot: *ret_slot,
        callee_edges,
        canonical_bytes_hex: encode_hex_bytes(&canonical_bytes),
        export_alias_side_table: ExportAliasSideTable {
            schema: EXPORT_ALIAS_SIDE_TABLE_SCHEMA.to_string(),
            root_export_alias: fn_name.clone(),
            aliases: BTreeMap::from([(fn_name.clone(), merkle_blake3)]),
            callee_diagnostic_labels,
            source_path_hint: source_path_hint.map(ToOwned::to_owned),
        },
    };
    node.verify_digest()?;
    Ok(node)
}
