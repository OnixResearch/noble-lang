#![forbid(unsafe_code)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::ast::*;
use alloc::{
    collections::BTreeMap as M,
    string::{String, ToString},
    vec,
    vec::Vec,
};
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn se(e: sar::SsaAstRecipeError) -> AstError {
    AstError::new(e.error_code(), "")
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn re(e: rac::RolesAstWcCoreError) -> AstError {
    AstError::new(e.error_code(), "")
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bh(b: &B3) -> Bh {
    Bh::from_digest_bytes(b)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn b3(h: &Bh) -> R<B3> {
    h.to_bytes_32()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn blake3_domain_raw(dom: &str, data: &[u8]) -> B3 {
    nmc::blake3_domain_hash_nostd(dom.as_bytes(), data)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn blake3_domain(dom: &str, data: &[u8]) -> S {
    let digest = blake3_domain_raw(dom, data);
    encode_hex_bytes(&digest)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn hex_byte_str(b: u8) -> &'static str {
    match b {
        0x30u8 => "0",
        0x31u8 => "1",
        0x32u8 => "2",
        0x33u8 => "3",
        0x34u8 => "4",
        0x35u8 => "5",
        0x36u8 => "6",
        0x37u8 => "7",
        0x38u8 => "8",
        0x39u8 => "9",
        0x61u8 => "a",
        0x62u8 => "b",
        0x63u8 => "c",
        0x64u8 => "d",
        0x65u8 => "e",
        0x66u8 => "f",
        _ => "",
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn encode_hex_bytes(bs: &[u8]) -> S {
    let cap = sar::core_sat_mul_usize(bs.len(), 2);
    let mut o = vec![0u8; cap];
    let n = match sar::encode_hex_bytes_into(bs, o.as_mut_slice()) {
        Ok(n) => n,
        Err(_) => 0,
    };
    let mut parts: V<&str> = V::with_capacity(n);
    let mut i: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= n, n <= o@.len(), decreases n - i)
    )]
    while i < n {
        parts.push(hex_byte_str(o[i]));
        i += 1;
    }
    concat_strs(parts.as_slice())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_hex_bytes(hex: &str) -> R<VB> {
    let mut o = vec![0u8; hex.len() / 2];
    let n = match sar::decode_hex_bytes_into(hex.as_bytes(), o.as_mut_slice()) {
        Ok(n) => n,
        Err(e) => return Err(se(e)),
    };
    o.truncate(n);
    Ok(o)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldMerkleNode {
    pub schema: S,
    pub node_kind: S,
    pub canonical_bytes_hex: S,
    pub merkle_blake3: Bh,
    pub entry_pre_blake3: Bh,
    pub body_blake3: Bh,
    pub arity: U,
    pub num_slots: U,
    pub ret_slot: U,
    pub callee_edges: V<Me>,
    pub export_alias_side_table: ExportAliasSideTable,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Mn {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_digest(&self) -> R {
        let s = self;
        let raw = decode_hex_bytes(s.canonical_bytes_hex.as_str())?;
        let ep = b3(&s.entry_pre_blake3)?;
        let eb = b3(&s.body_blake3)?;
        let mb = b3(&s.merkle_blake3)?;
        let mut ds: V<Ed> = V::with_capacity(s.callee_edges.len());
        let mut i: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant i <= s.callee_edges@.len(), decreases s.callee_edges@.len() - i)
        )]
        while i < s.callee_edges.len() {
            let edge = &s.callee_edges[i];
            let parts = edge.parts();
            let p5 = b3(parts.5)?;
            let p6 = b3(parts.6)?;
            ds.push(edge.to_desc(p5, p6));
            i += 1;
        }
        let mut eh = vec![0u8; sar::merkle_v2_verify_hdr_cap(ds.len())];
        let mw = match sar::verify_ssa_merkle_v2_from_edges_core(
            s.schema.as_str().as_bytes(),
            s.node_kind.as_str().as_bytes(),
            [s.arity, s.num_slots, s.ret_slot],
            &ep,
            &eb,
            &mb,
            raw.as_slice(),
            ds.as_slice(),
            eh.as_mut_slice(),
        ) {
            Ok(w) => w,
            Err(e) => return Err(se(e)),
        };
        let rd = mw.root_digest();
        match rac::verify_merkle_node_with_witness_core(
            s.arity,
            s.num_slots,
            s.ret_slot,
            &rd,
            &mb,
            ds.len(),
        ) {
            Ok(_w) => Ok(()),
            Err(e) => Err(re(e)),
        }
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures final(b)@.len() >= old(b)@.len())
)]
pub(crate) fn encode_entry_pre_canonical(ep: &Ep, b: &mut VB) -> R {
    let rc = ep.readable_const.as_slice();
    let wc = ep.writable_const.as_slice();
    let rs = ep.readable_slices.as_slice();
    let ab = ep.arg_bounds.as_slice();
    let mut wt: V<(U, U, u64, u64)> = V::with_capacity(ep.writable_tables.len());
    let mut i: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= ep.writable_tables@.len(),
            decreases ep.writable_tables@.len() - i
        )
    )]
    while i < ep.writable_tables.len() {
        let x = &ep.writable_tables[i];
        wt.push((x.ptr_arg, x.cap_arg, x.elem_stride, x.max_cap));
        i += 1;
    }
    let cap = sar::entry_pre_encoded_cap(rc.len(), wc.len(), rs.len(), wt.len(), ab.len());
    let mut t = vec![0u8; cap];
    let n = match sar::encode_entry_pre_into_core(
        ep.has_world_token,
        rc,
        wc,
        rs,
        wt.as_slice(),
        ab,
        t.as_mut_slice(),
    ) {
        Ok(n) => n,
        Err(e) => return Err(se(e)),
    };
    b.extend_from_slice(&t.as_slice()[0..n]);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn push_flat_call(
    c: &mut V<U>,
    kind: CallTargetKind,
    d: U,
    i: U,
    h: &Bh,
    a: &[U],
) -> R<sar::CoreFlatStmt> {
    let ao = c.len();
    c.extend_from_slice(a);
    let sw = match kind {
        CallTargetKind::Builtin => false,
        CallTargetKind::Sw => true,
    };
    let h32 = b3(h)?;
    Ok(sar::CoreFlatStmt::Call(sw, d, i, h32, ao, a.len()))
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases s))]
fn flat(s: &St, o: &mut V<sar::CoreFlatStmt>, c: &mut V<U>) -> R {
    use sar::CoreFlatStmt as C;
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
        } => C::Mem(4, *rc, w.canonical_tag(), *dst, *base, *idx),
        St::LoadBE {
            rc,
            width: w,
            dst,
            base,
            idx,
        } => C::Mem(5, *rc, w.canonical_tag(), *dst, *base, *idx),
        St::Store {
            rc,
            width: w,
            base,
            idx,
            val,
        } => C::Mem(6, *rc, w.canonical_tag(), *base, *idx, *val),
        St::StoreBE {
            rc,
            width: w,
            base,
            idx,
            val,
        } => C::Mem(7, *rc, w.canonical_tag(), *base, *idx, *val),
        St::Call {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => push_flat_call(c, CallTargetKind::Builtin, *d, *i, h, a.as_slice())?,
        St::CallSW {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => push_flat_call(c, CallTargetKind::Sw, *d, *i, h, a.as_slice())?,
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn hi(p: &Pr) -> StoreWorldHashInputs<'_> {
    StoreWorldHashInputs {
        arity: p.arity,
        num_slots: p.num_slots,
        frame_bytes: p.frame_bytes,
        ret_slot: p.ret_slot,
        body: &p.body,
        entry_pre: &p.entry_pre,
        callees: p.callees.as_slice(),
        sw_callees: p.sw_callees.as_slice(),
        sw_imports: p.sw_imports.as_slice(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
struct FlatProg {
    hdr: [U; 4],
    ep: VB,
    cep: VB,
    cs: V<sar::CoreCalleePod>,
    splits: [U; 2],
    stmts: V<sar::CoreFlatStmt>,
    args: V<U>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FlatProg {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn view(&self) -> sar::CoreProgView<'_> {
        sar::CoreProgView {
            hdr: self.hdr,
            ep: self.ep.as_slice(),
            callees: self.cs.as_slice(),
            splits: self.splits,
            cep: self.cep.as_slice(),
            stmts: self.stmts.as_slice(),
            args: self.args.as_slice(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn build_flat_prog(i: StoreWorldHashInputs<'_>) -> R<FlatProg> {
    use sar::CoreCalleePod as P;
    let hdr = [i.arity, i.num_slots, i.frame_bytes, i.ret_slot];
    let mut ep: VB = V::new();
    let mut cep: VB = V::new();
    let mut cs: V<P> = V::new();
    let mut stmts: V<sar::CoreFlatStmt> = V::new();
    let mut args: V<U> = V::new();
    encode_entry_pre_canonical(i.entry_pre, &mut ep)?;

    let mut idx: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant idx <= i.callees@.len(), decreases i.callees@.len() - idx)
    )]
    while idx < i.callees.len() {
        let x = &i.callees[idx];
        let ssa_b3 = b3(&x.ssa_blake3)?;
        let raw_b3 = b3(&x.raw_text_blake3)?;
        cs.push(P::bi(
            x.callee_idx,
            x.builtin_kind.canonical_tag(),
            ssa_b3,
            raw_b3,
        ));
        idx += 1;
    }
    let s0 = cs.len();

    let mut idx2: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant idx2 <= i.sw_imports@.len(), decreases i.sw_imports@.len() - idx2)
    )]
    while idx2 < i.sw_imports.len() {
        let x = &i.sw_imports[idx2];
        let p = cep.len();
        encode_entry_pre_canonical(&x.entry_pre, &mut cep)?;
        let l = cep.len() - p;
        let imp_b3 = b3(&x.import_id_hex)?;
        cs.push(P::swi(x.callee_idx, x.depth, x.arity, imp_b3, p, l));
        idx2 += 1;
    }
    let s1 = cs.len();

    let mut idx3: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant idx3 <= i.sw_callees@.len(), decreases i.sw_callees@.len() - idx3)
    )]
    while idx3 < i.sw_callees.len() {
        let x = &i.sw_callees[idx3];
        let p = cep.len();
        encode_entry_pre_canonical(&x.entry_pre, &mut cep)?;
        let l = cep.len() - p;
        let ssa_b3 = b3(&x.ssa_blake3)?;
        let raw_b3 = b3(&x.raw_text_blake3)?;
        cs.push(P::swc(x.callee_idx, x.depth, x.arity, ssa_b3, raw_b3, p, l));
        idx3 += 1;
    }

    flat(i.body, &mut stmts, &mut args)?;
    Ok(FlatProg {
        hdr,
        ep,
        cep,
        cs,
        splits: [s0, s1],
        stmts,
        args,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_merkle_digest(res: sar::SsaMerkleResult) -> R<B3> {
    match res {
        Ok(w) => Ok(w.root_digest()),
        Err(e) => Err(se(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_store_world_ssa_blake3(i: StoreWorldHashInputs<'_>) -> R<Bh> {
    let fp = build_flat_prog(i)?;
    let v = fp.view();
    let rd = map_merkle_digest(sar::hash_ssa_v1_view_core(&v))?;
    Ok(bh(&rd))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_portable_store_world_prog_blake3(p: &Pr) -> R<B3> {
    let fp = build_flat_prog(hi(p))?;
    let v = fp.view();
    map_merkle_digest(sar::hash_ssa_portable_view_core(&v))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_store_world_as_merkle_v2(prog: &Pr) -> R<Mn> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn hash_store_world_as_merkle_v2_with_alias(p: &Pr, h: Option<&str>) -> R<Mn> {
    let fp = build_flat_prog(hi(p))?;
    let v = fp.view();
    let (te, bc, cc) = sar::merkle_v2_scratch_caps(&v);
    let mut eo = vec![Ed::bi(0, 0, [0u8; 32]); te];
    let mut bo = vec![0u8; bc];
    let mut co = vec![0u8; cc];
    let r = match sar::build_ssa_merkle_v2_view_core(
        &v,
        eo.as_mut_slice(),
        bo.as_mut_slice(),
        co.as_mut_slice(),
    ) {
        Ok(r) => r,
        Err(e) => return Err(se(e)),
    };
    if r.edge_count > eo.len() || r.canon_len > co.len() {
        return Err(AstError::new(sar::E_SW_PARSE, "merkle_bounds"));
    }
    let w = &r.witness;
    let rd = w.root_digest();
    let epd = w.entry_pre_digest();
    let bd = w.body_digest();
    let mb = bh(&rd);

    let mut ls: M<U, S> = M::new();
    let mut i1: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i1 <= p.callees@.len(), decreases p.callees@.len() - i1)
    )]
    while i1 < p.callees.len() {
        let x = &p.callees[i1];
        ls.insert(x.callee_idx, x.canonical_name.clone());
        i1 += 1;
    }
    let mut i2: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i2 <= p.sw_imports@.len(), decreases p.sw_imports@.len() - i2)
    )]
    while i2 < p.sw_imports.len() {
        let x = &p.sw_imports[i2];
        ls.insert(x.callee_idx, x.diagnostic_label.clone());
        i2 += 1;
    }
    let mut i3: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i3 <= p.sw_callees@.len(), decreases p.sw_callees@.len() - i3)
    )]
    while i3 < p.sw_callees.len() {
        let x = &p.sw_callees[i3];
        ls.insert(x.callee_idx, x.canonical_name.clone());
        i3 += 1;
    }

    let mut callee_edges: V<Me> = V::with_capacity(r.edge_count);
    let mut ei: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                ei <= r.edge_count,
                r.edge_count <= eo@.len(),
            decreases r.edge_count - ei
        )
    )]
    while ei < r.edge_count {
        let d = &eo[ei];
        callee_edges.push(Me::from_desc_hashes(
            d,
            bh(&d.primary_b3),
            bh(&d.entry_pre_b3),
        ));
        ei += 1;
    }

    let mut aliases: M<S, Bh> = M::new();
    aliases.insert(p.fn_name.clone(), mb.clone());
    let source_path_hint = match h {
        Some(path) => Some(path.to_string()),
        None => None,
    };

    Ok(Mn {
        schema: "noble-merkle-ssa/v1".to_string(),
        node_kind: "store_world_v2".to_string(),
        merkle_blake3: mb,
        entry_pre_blake3: bh(&epd),
        body_blake3: bh(&bd),
        arity: w.arity() as U,
        num_slots: w.num_slots() as U,
        ret_slot: w.ret_slot() as U,
        callee_edges,
        canonical_bytes_hex: encode_hex_bytes(&co.as_slice()[0..r.canon_len]),
        export_alias_side_table: ExportAliasSideTable {
            schema: "noble-export-alias-side-table/v1".to_string(),
            root_export_alias: p.fn_name.clone(),
            aliases,
            callee_diagnostic_labels: ls,
            source_path_hint,
        },
    })
}
