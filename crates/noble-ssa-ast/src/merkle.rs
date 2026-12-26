#![forbid(unsafe_code)]
use crate::ast::*;
use alloc::{borrow::ToOwned, collections::BTreeMap as M, string::String, vec, vec::Vec};
use noble_pcc_elf_core::{
    nssa_merkle_core as nmc,
    tcb_parsers::{roles_ast_wc_core as rac, ssa_ast_recipe_core as sar},
};
pub use sar::merkle_exports::*;
type S = String;
type U = usize;
type R<T = ()> = Result<T, AstError>;
type V<T> = Vec<T>;
type VB = V<u8>;
type B3 = [u8; 32];
type Bh = Blake3Hex;
type Ep = StoreWorldEntryPre;
type Pr = StoreWorldSsaProgram;
type St = StoreWorldStmt;
type Ed = sar::CoreMerkleEdgeDesc;
pub type StoreWorldMerkleEdge = rac::CoreStoreWorldMerkleEdge<Bh>;
pub type ExportAliasSideTable = rac::CoreExportAliasSideTable<S, M<S, Bh>, M<U, S>>;
pub type StoreWorldHashInputs<'a> = rac::CoreStoreWorldHashInputs<
    'a,
    St,
    Ep,
    ResolvedBuiltinCallee,
    ResolvedSwCallee,
    ResolvedSwImport,
>;
type Me = StoreWorldMerkleEdge;
type Mn = StoreWorldMerkleNode;
fn se(e: sar::SsaAstRecipeError) -> AstError {
    AstError::new(e.error_code(), "")
}
fn re(e: rac::RolesAstWcCoreError) -> AstError {
    AstError::new(e.error_code(), "")
}
fn bh(b: &B3) -> Bh {
    Bh::from_digest_bytes(b)
}
fn b3(h: &Bh) -> R<B3> {
    h.to_bytes_32()
}
pub fn blake3_domain_raw(dom: &str, data: &[u8]) -> B3 {
    nmc::blake3_domain_hash_nostd(dom.as_bytes(), data)
}
pub fn blake3_domain(dom: &str, data: &[u8]) -> S {
    encode_hex_bytes(&blake3_domain_raw(dom, data))
}
pub fn encode_hex_bytes(bs: &[u8]) -> S {
    let mut o = vec![0; bs.len().saturating_mul(2)];
    let n = sar::encode_hex_bytes_into(bs, &mut o).unwrap_or(0);
    o.truncate(n);
    S::from_utf8(o).unwrap_or_default()
}
pub fn decode_hex_bytes(hex: &str) -> R<VB> {
    let mut o = vec![0; hex.len() / 2];
    let n = sar::decode_hex_bytes_into(hex.as_bytes(), &mut o).map_err(se)?;
    o.truncate(n);
    Ok(o)
}
pstruct!(@eq
    pub StoreWorldMerkleNode {
        schema, node_kind, canonical_bytes_hex: S;
        merkle_blake3, entry_pre_blake3, body_blake3: Bh;
        arity, num_slots, ret_slot: U;
        callee_edges: V<Me>;
        export_alias_side_table: ExportAliasSideTable;
    }
);
impl Mn {
    pub fn verify_digest(&self) -> R {
        let s = self;
        let (raw, ep, eb, mb) = (
            decode_hex_bytes(&s.canonical_bytes_hex)?,
            b3(&s.entry_pre_blake3)?,
            b3(&s.body_blake3)?,
            b3(&s.merkle_blake3)?,
        );
        let ds: V<_> = s
            .callee_edges
            .iter()
            .map(|e| Ok(e.to_desc(b3(e.parts().5)?, b3(e.parts().6)?)))
            .collect::<R<_>>()?;
        let mut eh = vec![0; sar::merkle_v2_verify_hdr_cap(ds.len())];
        let mw = sar::verify_ssa_merkle_v2_from_edges_core(
            s.schema.as_bytes(),
            s.node_kind.as_bytes(),
            [s.arity, s.num_slots, s.ret_slot],
            &ep,
            &eb,
            &mb,
            &raw,
            &ds,
            &mut eh,
        )
        .map_err(se)?;
        rac::verify_merkle_node_with_witness_core(
            s.arity,
            s.num_slots,
            s.ret_slot,
            &mw.root_digest(),
            &mb,
            ds.len(),
        )
        .map_err(re)?;
        Ok(())
    }
}
pub(crate) fn encode_entry_pre_canonical(ep: &Ep, b: &mut VB) -> R {
    let (rc, wc, rs, ab) = (
        &ep.readable_const,
        &ep.writable_const,
        &ep.readable_slices,
        &ep.arg_bounds,
    );
    let wt: V<_> = ep
        .writable_tables
        .iter()
        .map(|x| (x.ptr_arg, x.cap_arg, x.elem_stride, x.max_cap))
        .collect();
    let mut t =
        vec![0; sar::entry_pre_encoded_cap(rc.len(), wc.len(), rs.len(), wt.len(), ab.len())];
    let n = sar::encode_entry_pre_into_core(ep.has_world_token, rc, wc, rs, &wt, ab, &mut t)
        .map_err(se)?;
    b.extend_from_slice(&t[..n]);
    Ok(())
}
fn flat(s: &St, o: &mut V<sar::CoreFlatStmt>, c: &mut V<U>) -> R {
    use sar::CoreFlatStmt as C;
    let mut cl = |sw, d, i, h: &Bh, a: &[U]| -> R<C> {
        let ao = c.len();
        c.extend_from_slice(a);
        Ok(C::Call(sw, d, i, b3(h)?, ao, a.len()))
    };
    let n = match s {
        St::Nop => C::Nop,
        St::SetConst { dst, imm } => C::SetConst(*dst, *imm),
        St::Copy { dst, src } => C::Copy(*dst, *src),
        St::BinOp { op, dst, lhs, rhs } => C::BinOp(*op, *dst, *lhs, *rhs),
        St::Load {
            rc,
            width: w,
            dst,
            base,
            idx,
        } => C::Mem(4, *rc, *w as u8, *dst, *base, *idx),
        St::LoadBE {
            rc,
            width: w,
            dst,
            base,
            idx,
        } => C::Mem(5, *rc, *w as u8, *dst, *base, *idx),
        St::Store {
            rc,
            width: w,
            base,
            idx,
            val,
        } => C::Mem(6, *rc, *w as u8, *base, *idx, *val),
        St::StoreBE {
            rc,
            width: w,
            base,
            idx,
            val,
        } => C::Mem(7, *rc, *w as u8, *base, *idx, *val),
        St::Call {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => cl(false, *d, *i, h, a)?,
        St::CallSW {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => cl(true, *d, *i, h, a)?,
        St::BreakIf { cond_slot: k } => C::BreakIf(*k),
        St::IfNz {
            cond: k,
            then_body: t,
            else_body: e,
        } => {
            o.push(C::IfNz(*k));
            flat(t, o, c)?;
            return flat(e, o, c);
        }
        St::ForLoop {
            count_slot: n,
            iter_slot: i,
            body: b,
        } => {
            o.push(C::ForLoop(*n, *i));
            return flat(b, o, c);
        }
        St::Pair(a, b) => {
            o.push(C::Pair);
            flat(a, o, c)?;
            return flat(b, o, c);
        }
    };
    o.push(n);
    Ok(())
}
pub(crate) fn hi(p: &Pr) -> StoreWorldHashInputs<'_> {
    StoreWorldHashInputs {
        arity: p.arity,
        num_slots: p.num_slots,
        frame_bytes: p.frame_bytes,
        ret_slot: p.ret_slot,
        body: &p.body,
        entry_pre: &p.entry_pre,
        callees: &p.callees,
        sw_callees: &p.sw_callees,
        sw_imports: &p.sw_imports,
    }
}
fn wv<T>(i: StoreWorldHashInputs<'_>, f: impl FnOnce(&sar::CoreProgView<'_>) -> R<T>) -> R<T> {
    use sar::CoreCalleePod as P;
    let hdr = [i.arity, i.num_slots, i.frame_bytes, i.ret_slot];
    let (mut ep, mut cep, mut cs, mut o, mut ca) = (vec![], vec![], vec![], vec![], vec![]);
    encode_entry_pre_canonical(i.entry_pre, &mut ep)?;
    let mut enc = |e: &Ep| -> R<(U, U)> {
        let p = cep.len();
        encode_entry_pre_canonical(e, &mut cep)?;
        Ok((p, cep.len() - p))
    };
    for x in i.callees {
        cs.push(P::bi(
            x.callee_idx,
            x.builtin_kind as u8,
            b3(&x.ssa_blake3)?,
            b3(&x.raw_text_blake3)?,
        ));
    }
    let s0 = cs.len();
    for x in i.sw_imports {
        let (p, l) = enc(&x.entry_pre)?;
        cs.push(P::swi(
            x.callee_idx,
            x.depth,
            x.arity,
            b3(&x.import_id_hex)?,
            p,
            l,
        ));
    }
    let s1 = cs.len();
    for x in i.sw_callees {
        let (p, l) = enc(&x.entry_pre)?;
        cs.push(P::swc(
            x.callee_idx,
            x.depth,
            x.arity,
            b3(&x.ssa_blake3)?,
            b3(&x.raw_text_blake3)?,
            p,
            l,
        ));
    }
    flat(i.body, &mut o, &mut ca)?;
    f(&sar::CoreProgView {
        hdr,
        ep: &ep,
        callees: &cs,
        splits: [s0, s1],
        cep: &cep,
        stmts: &o,
        args: &ca,
    })
}
pub fn compute_store_world_ssa_blake3(i: StoreWorldHashInputs<'_>) -> R<Bh> {
    wv(i, |v| {
        Ok(bh(&sar::hash_ssa_v1_view_core(v)
            .map_err(se)?
            .root_digest()))
    })
}
pub fn compute_portable_store_world_prog_blake3(p: &Pr) -> R<B3> {
    wv(hi(p), |v| {
        Ok(sar::hash_ssa_portable_view_core(v)
            .map_err(se)?
            .root_digest())
    })
}
pub fn hash_store_world_as_merkle_v2(prog: &Pr) -> R<Mn> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}
pub fn hash_store_world_as_merkle_v2_with_alias(p: &Pr, h: Option<&str>) -> R<Mn> {
    wv(hi(p), |v| {
        let (te, bc, cc) = sar::merkle_v2_scratch_caps(v);
        let (mut eo, mut bo, mut co) = (vec![Ed::bi(0, 0, [0; 32]); te], vec![0; bc], vec![0; cc]);
        let r = sar::build_ssa_merkle_v2_view_core(v, &mut eo, &mut bo, &mut co).map_err(se)?;
        let (w, mb) = (&r.witness, bh(&r.witness.root_digest()));
        let ls = p
            .callees
            .iter()
            .map(|x| (x.callee_idx, x.canonical_name.clone()))
            .chain(
                p.sw_imports
                    .iter()
                    .map(|x| (x.callee_idx, x.diagnostic_label.clone())),
            )
            .chain(
                p.sw_callees
                    .iter()
                    .map(|x| (x.callee_idx, x.canonical_name.clone())),
            )
            .collect();
        Ok(Mn {
            schema: MERKLE_SCHEMA.into(),
            node_kind: SW_MERKLE_NODE_KIND.into(),
            merkle_blake3: mb.clone(),
            entry_pre_blake3: bh(&w.entry_pre_digest()),
            body_blake3: bh(&w.body_digest()),
            arity: w.arity() as U,
            num_slots: w.num_slots() as U,
            ret_slot: w.ret_slot() as U,
            callee_edges: eo[..r.edge_count]
                .iter()
                .map(|d| Me::from_desc_hashes(d, bh(&d.primary_b3), bh(&d.entry_pre_b3)))
                .collect(),
            canonical_bytes_hex: encode_hex_bytes(&co[..r.canon_len]),
            export_alias_side_table: ExportAliasSideTable {
                schema: EXPORT_ALIAS_SIDE_TABLE_SCHEMA.into(),
                root_export_alias: p.fn_name.clone(),
                aliases: M::from([(p.fn_name.clone(), mb)]),
                callee_diagnostic_labels: ls,
                source_path_hint: h.map(ToOwned::to_owned),
            },
        })
    })
}
