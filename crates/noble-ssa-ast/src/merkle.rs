#![forbid(unsafe_code)]
use crate::ast::*;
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
type ARes<T = ()> = Result<T, AstError>;
fn merr(c: &str, m: impl Into<String>) -> AstError {
    AstError::new(c, m)
}
pub fn blake3_domain_raw(domain: &str, data: &[u8]) -> [u8; 32] {
    nssa_merkle_core::blake3_domain_hash_nostd(domain.as_bytes(), data)
}
pub fn blake3_domain(domain: &str, data: &[u8]) -> String {
    encode_hex_bytes(&blake3_domain_raw(domain, data))
}
pub fn encode_hex_bytes(bytes: &[u8]) -> String {
    const H: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(H[usize::from(b >> 4)] as char);
        s.push(H[usize::from(b & 0xf)] as char);
    }
    s
}
pub fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, AstError> {
    ensure!(
        hex.len().is_multiple_of(2),
        merr("E_SW_MERKLE_HEX", format!("odd hex len {}", hex.len()))
    );
    let nib = |c: u8| {
        decode_hex_nibble(c).map_err(|_| merr("E_SW_MERKLE_HEX", format!("non-hex 0x{c:02x}")))
    };
    hex.as_bytes()
        .chunks_exact(2)
        .map(|c| Ok((nib(c[0])? << 4) | nib(c[1])?))
        .collect()
}
pub(crate) fn checked_u32(val: usize, label: &str) -> ARes<u32> {
    checked_usize_to_u32(val).map_err(|_| merr("E_SW_PARSE", format!("`{label}`={val} > u32::MAX")))
}
pub(crate) fn push_u32_e<E: FromAstErr>(
    vals: &[usize],
    lbl: &str,
    out: &mut Vec<u8>,
) -> Result<(), E> {
    for &v in vals {
        out.extend_from_slice(&checked_u32(v, lbl).map_err(E::from_ast)?.to_le_bytes());
    }
    Ok(())
}
pub(crate) fn push_u64s(vals: &[u64], out: &mut Vec<u8>) {
    for &v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
}
pub(crate) fn push_cstr(bytes: &[u8], out: &mut Vec<u8>) {
    out.extend_from_slice(bytes);
    out.push(0);
}
fn push_tags_u32s(tags: &[u8], vals: &[usize], out: &mut Vec<u8>) -> ARes {
    out.extend_from_slice(tags);
    push_u32_e(vals, "stmt.slot", out)
}
pub(crate) fn push_list<T, E: FromAstErr>(
    items: &[T],
    lbl: &str,
    out: &mut Vec<u8>,
    f: impl Fn(&T, &mut Vec<u8>) -> Result<(), E>,
) -> Result<(), E> {
    push_u32_e(&[items.len()], lbl, out)?;
    items.iter().try_for_each(|x| f(x, out))
}
pub(crate) fn push_u32_list<E: FromAstErr>(
    vals: &[usize],
    lbl: &str,
    out: &mut Vec<u8>,
) -> Result<(), E> {
    push_u32_e(&[vals.len()], lbl, out)?;
    push_u32_e(vals, lbl, out)
}
fn push_u32_u64(us: &[usize], xs: &[u64], lbl: &str, o: &mut Vec<u8>) -> ARes {
    push_u32_e(us, lbl, o)?;
    push_u64s(xs, o);
    Ok(())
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
            merr("E_SW_MERKLE_SCHEMA", format!("bad schema `{schema}`"))
        );
        ensure!(
            node_kind == SW_MERKLE_NODE_KIND,
            merr("E_SW_MERKLE_KIND", format!("bad node_kind `{node_kind}`"))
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
                merr(
                    match e {
                        NssaMerkleCoreError::EmptyBodySlice => "E_SW_MERKLE_BODY_DIGEST_MISMATCH",
                        _ => "E_SW_MERKLE_HEADER_MISMATCH",
                    },
                    "header/body mismatch",
                )
            })?;
        ensure!(
            blake3_domain_raw(SW_MERKLE_BODY_DOMAIN, &raw[body_start..]) == exp_body,
            merr("E_SW_MERKLE_BODY_DIGEST_MISMATCH", "body_blake3 mismatch")
        );
        ensure!(
            encode_hex_bytes(&blake3_domain_raw(SW_MERKLE_V2_DOMAIN, &raw))
                == merkle_blake3.as_str(),
            merr("E_SW_MERKLE_DIGEST_MISMATCH", "merkle_blake3 mismatch")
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
) -> ARes<Vec<u8>> {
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
) -> ARes {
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
            push_u32_u64(&[a], &[n], lbl, o)
        })?;
    }
    push_list(readable_slices, "readable_slices", buf, |&(p, l, m), o| {
        push_u32_u64(&[p, l], &[m], "readable_slices", o)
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
            push_u32_u64(
                &[ptr_arg, cap_arg],
                &[elem_stride, max_cap],
                "writable_tables",
                o,
            )
        },
    )?;
    push_list(arg_bounds, "arg_bounds", buf, |&(a, lo, hi), o| {
        push_u32_u64(&[a], &[lo, hi], "arg_bounds", o)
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
) -> ARes {
    use {StmtCallMode as M, StoreWorldMerkleEdge as E};
    match kind {
        CallKind::Builtin => {
            push_tags_u32s(&[8], &[dst, idx], out)?;
            match mode {
                M::Canonical => push_cstr(hash.as_bytes(), out),
                M::Portable {
                    callees,
                    sw_callees: _,
                    sw_imports: _,
                } => {
                    let r = callees
                        .iter()
                        .find(|c| c.callee_idx == idx)
                        .ok_or_else(|| merr("E_SW_PARSE", format!("unknown callee {idx}")))?;
                    out.push(r.builtin_kind.canonical_tag());
                    push_cstr(r.ssa_blake3.as_bytes(), out);
                }
                M::MerkleV2 { edges_by_idx } => {
                    let Some(E::Builtin {
                        callee_idx: _,
                        builtin_kind_tag,
                        callee_ssa_blake3,
                    }) = edges_by_idx.get(&idx)
                    else {
                        return Err(merr(
                            "E_SW_MERKLE_UNKNOWN_CALLEE",
                            format!("unknown callee {idx}"),
                        ));
                    };
                    out.push(*builtin_kind_tag);
                    out.extend_from_slice(&callee_ssa_blake3.to_bytes_32()?);
                }
            }
        }
        CallKind::StoreWorld => {
            push_tags_u32s(&[12], &[dst, idx], out)?;
            match mode {
                M::Canonical => push_cstr(hash.as_bytes(), out),
                M::Portable {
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
                        .ok_or_else(|| merr("E_SW_PARSE", format!("unknown call_sw {idx}")))?;
                    out.push(t);
                    push_cstr(h.as_bytes(), out);
                }
                M::MerkleV2 { edges_by_idx } => {
                    let (tag, id) = match edges_by_idx.get(&idx) {
                        Some(E::SwImport {
                            callee_idx: _,
                            depth: _,
                            arity: _,
                            import_id_blake3: id,
                            entry_pre_blake3: _,
                        }) => {
                            ensure!(
                                hash == id,
                                merr("E_SW_MERKLE_CALLEE_HASH_MISMATCH", "call_sw hash mismatch")
                            );
                            (NSSA_TAG_EDGE_SW_IMPORT, id)
                        }
                        Some(E::SwCallee {
                            callee_idx: _,
                            depth: _,
                            arity: _,
                            callee_ssa_blake3: id,
                            entry_pre_blake3: _,
                        }) => (NSSA_TAG_EDGE_SW_CALLEE, id),
                        _ => {
                            return Err(merr(
                                "E_SW_MERKLE_UNKNOWN_CALLEE",
                                format!("unknown call_sw {idx}"),
                            ))
                        }
                    };
                    out.push(tag);
                    out.extend_from_slice(&id.to_bytes_32()?);
                }
            }
        }
    }
    push_u32_list(args, "args", out)
}
fn encode_stmt(stmt: &StoreWorldStmt, mode: &StmtCallMode<'_>, out: &mut Vec<u8>) -> ARes {
    use StoreWorldStmt as S;
    let mem = |t, rc: &MemRegionClass, w, s: [usize; 3], o: &mut Vec<u8>| {
        push_tags_u32s(&[t, rc.canonical_tag(), w], &s, o)
    };
    let call = |k, d, i, h, a: &[usize], o: &mut Vec<u8>| encode_call_site(k, d, i, h, a, mode, o);
    match stmt {
        S::Nop => out.push(0),
        S::SetConst { dst, imm } => {
            push_tags_u32s(&[1], &[*dst], out)?;
            push_u64s(&[*imm], out);
        }
        S::Copy { dst, src } => push_tags_u32s(&[2], &[*dst, *src], out)?,
        S::BinOp { op, dst, lhs, rhs } => {
            push_tags_u32s(&[3, op.canonical_tag()], &[*dst, *lhs, *rhs], out)?
        }
        S::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => mem(4, rc, width.canonical_tag(), [*dst, *base, *idx], out)?,
        S::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => mem(5, rc, width.canonical_tag(), [*dst, *base, *idx], out)?,
        S::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => mem(6, rc, width.canonical_tag(), [*base, *idx, *val], out)?,
        S::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => mem(7, rc, width.canonical_tag(), [*base, *idx, *val], out)?,
        S::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => call(CallKind::Builtin, *dst, *callee_idx, callee_hash, args, out)?,
        S::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => call(
            CallKind::StoreWorld,
            *dst,
            *callee_idx,
            callee_hash,
            args,
            out,
        )?,
        S::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            push_tags_u32s(&[9], &[*cond], out)?;
            encode_stmt(then_body, mode, out)?;
            encode_stmt(else_body, mode, out)?;
        }
        S::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            push_tags_u32s(&[10], &[*count_slot, *iter_slot], out)?;
            encode_stmt(body, mode, out)?;
        }
        S::BreakIf { cond_slot } => push_tags_u32s(&[13], &[*cond_slot], out)?,
        S::Pair(a, b) => {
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
    use {ResolvedBuiltinCallee as B, ResolvedSwCallee as C, ResolvedSwImport as I};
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
    let (mut buf, push2) = (
        Vec::with_capacity(512),
        |s: &Blake3Hex, r: &Blake3Hex, o: &mut Vec<u8>| {
            push_cstr(s.as_bytes(), o);
            push_cstr(r.as_bytes(), o);
            Ok(())
        },
    );
    push_u32_e(
        &[arity, num_slots, frame_bytes, ret_slot],
        "header",
        &mut buf,
    )?;
    encode_entry_pre_canonical(entry_pre, &mut buf)?;
    push_list(
        callees,
        "callees",
        &mut buf,
        |B {
             callee_idx: _,
             builtin_kind: k,
             canonical_name: _,
             arity: _,
             static_stack_bytes: _,
             ssa_blake3: s,
             raw_text_blake3: r,
         },
         o| {
            o.push(k.canonical_tag());
            push2(s, r, o)
        },
    )?;
    if !sw_callees.is_empty() {
        buf.push(0xFE);
        push_list(
            sw_callees,
            "sw_callees",
            &mut buf,
            |C {
                 callee_idx: i,
                 canonical_name: _,
                 depth: _,
                 arity: _,
                 static_stack_bytes: _,
                 ssa_blake3: s,
                 raw_text_blake3: r,
                 entry_pre: _,
             },
             o| {
                push_u32_e(&[*i], "sw_callees", o)?;
                push2(s, r, o)
            },
        )?;
    }
    if !sw_imports.is_empty() {
        buf.push(0xFD);
        push_list(
            sw_imports,
            "sw_imports",
            &mut buf,
            |I {
                 callee_idx: i,
                 diagnostic_label: _,
                 import_id_hex: h,
                 depth: _,
                 arity: a,
                 static_stack_bytes: _,
                 entry_pre: _,
             },
             o| {
                push_u32_e(&[*i, *a], "sw_imports", o)?;
                push_cstr(h.as_bytes(), o);
                Ok(())
            },
        )?;
    }
    encode_stmt(body, &StmtCallMode::Canonical, &mut buf)?;
    Blake3Hex::parse(&blake3_domain(STORE_WORLD_SSA_DOMAIN, &buf))
}
fn push_portable_sw_entry(
    i: usize,
    d: usize,
    a: usize,
    id: &Blake3Hex,
    pre: &StoreWorldEntryPre,
    buf: &mut Vec<u8>,
) -> ARes {
    push_u32_e(&[i, d, a], "sw", buf)?;
    push_cstr(id.as_bytes(), buf);
    encode_entry_pre_canonical(pre, buf)
}
pub fn compute_portable_store_world_prog_blake3(
    prog: &StoreWorldSsaProgram,
) -> Result<[u8; 32], AstError> {
    use {ResolvedBuiltinCallee as B, ResolvedSwCallee as C, ResolvedSwImport as I};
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
    push_u32_e(&[*arity, *num_slots, *ret_slot], "header", &mut buf)?;
    encode_entry_pre_canonical(entry_pre, &mut buf)?;
    push_list(
        callees,
        "callees",
        &mut buf,
        |B {
             callee_idx: i,
             builtin_kind: k,
             canonical_name: _,
             arity: _,
             static_stack_bytes: _,
             ssa_blake3: s,
             raw_text_blake3: _,
         },
         o| {
            push_u32_e(&[*i], "callees", o)?;
            o.push(k.canonical_tag());
            push_cstr(s.as_bytes(), o);
            Ok(())
        },
    )?;
    push_list(
        sw_imports,
        "sw_imports",
        &mut buf,
        |I {
             callee_idx: i,
             diagnostic_label: _,
             import_id_hex: h,
             depth: d,
             arity: a,
             static_stack_bytes: _,
             entry_pre: p,
         },
         o| push_portable_sw_entry(*i, *d, *a, h, p, o),
    )?;
    push_list(
        sw_callees,
        "sw_callees",
        &mut buf,
        |C {
             callee_idx: i,
             canonical_name: _,
             depth: d,
             arity: a,
             static_stack_bytes: _,
             ssa_blake3: h,
             raw_text_blake3: _,
             entry_pre: p,
         },
         o| push_portable_sw_entry(*i, *d, *a, h, p, o),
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
fn hash_entry_pre_v2(pre: &StoreWorldEntryPre) -> ARes<([u8; 32], Blake3Hex)> {
    let mut b = Vec::with_capacity(128);
    encode_entry_pre_canonical(pre, &mut b)?;
    let r = blake3_domain_raw(SW_MERKLE_ENTRY_PRE_DOMAIN, &b);
    Ok((r, Blake3Hex::from_digest_bytes(&r)))
}
fn encode_merkle_edge(edge: &StoreWorldMerkleEdge, out: &mut Vec<u8>) -> ARes {
    use StoreWorldMerkleEdge as E;
    let (tag, i, d, a, t, p) = match edge {
        E::Builtin {
            callee_idx,
            builtin_kind_tag,
            callee_ssa_blake3,
        } => {
            out.extend_from_slice(&nssa_merkle_core::encode_merkle_edge_builtin(
                checked_u32(*callee_idx, "edge")?,
                *builtin_kind_tag,
                &callee_ssa_blake3.to_bytes_32()?,
            ));
            return Ok(());
        }
        E::SwImport {
            callee_idx,
            depth,
            arity,
            import_id_blake3,
            entry_pre_blake3,
        } => (
            NSSA_TAG_EDGE_SW_IMPORT,
            *callee_idx,
            *depth,
            *arity,
            import_id_blake3,
            entry_pre_blake3,
        ),
        E::SwCallee {
            callee_idx,
            depth,
            arity,
            callee_ssa_blake3,
            entry_pre_blake3,
        } => (
            NSSA_TAG_EDGE_SW_CALLEE,
            *callee_idx,
            *depth,
            *arity,
            callee_ssa_blake3,
            entry_pre_blake3,
        ),
    };
    out.extend_from_slice(
        &nssa_merkle_core::encode_merkle_edge_sw(
            tag,
            checked_u32(i, "edge")?,
            checked_u32(d, "edge")?,
            checked_u32(a, "edge")?,
            &t.to_bytes_32()?,
            &p.to_bytes_32()?,
        )
        .map_err(|e| merr("E_SW_PARSE", format!("merkle edge: {e:?}")))?,
    );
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
    use {
        ResolvedBuiltinCallee as B, ResolvedSwCallee as C, ResolvedSwImport as I,
        StoreWorldMerkleEdge as E,
    };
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
    let ((entry_pre_raw, entry_pre_blake3), mut edges_by_idx, mut labels) = (
        hash_entry_pre_v2(entry_pre)?,
        BTreeMap::new(),
        BTreeMap::new(),
    );
    let mut push_edge = |idx: usize, lbl: &str, edge: E| {
        ensure!(
            edges_by_idx.insert(idx, edge).is_none(),
            merr(
                "E_SW_MERKLE_DUPLICATE_CALLEE_IDX",
                format!("dup callee_idx {idx}")
            )
        );
        labels.insert(idx, lbl.to_owned());
        Ok(())
    };
    for B {
        callee_idx: i,
        builtin_kind: k,
        canonical_name: n,
        arity: _,
        static_stack_bytes: _,
        ssa_blake3: s,
        raw_text_blake3: _,
    } in callees
    {
        push_edge(
            *i,
            n,
            E::Builtin {
                callee_idx: *i,
                builtin_kind_tag: k.canonical_tag(),
                callee_ssa_blake3: s.clone(),
            },
        )?;
    }
    for I {
        callee_idx: i,
        diagnostic_label: n,
        import_id_hex: h,
        depth: d,
        arity: a,
        static_stack_bytes: _,
        entry_pre: p,
    } in sw_imports
    {
        push_edge(
            *i,
            n,
            E::SwImport {
                callee_idx: *i,
                depth: *d,
                arity: *a,
                import_id_blake3: h.clone(),
                entry_pre_blake3: hash_entry_pre_v2(p)?.1,
            },
        )?;
    }
    for C {
        callee_idx: i,
        canonical_name: n,
        depth: d,
        arity: a,
        static_stack_bytes: _,
        ssa_blake3: s,
        raw_text_blake3: _,
        entry_pre: p,
    } in sw_callees
    {
        push_edge(
            *i,
            n,
            E::SwCallee {
                callee_idx: *i,
                depth: *d,
                arity: *a,
                callee_ssa_blake3: s.clone(),
                entry_pre_blake3: hash_entry_pre_v2(p)?.1,
            },
        )?;
    }
    let (callee_edges, mut body_bytes): (Vec<_>, Vec<u8>) = (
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
            callee_diagnostic_labels: labels,
            source_path_hint: source_path_hint.map(ToOwned::to_owned),
        },
    };
    node.verify_digest()?;
    Ok(node)
}
