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
    let hex: [&str; 16] = [
        "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "a", "b", "c", "d", "e", "f",
    ];
    if b >= 0x30u8 && b <= 0x39u8 {
        hex[(b - 0x30u8) as usize]
    } else if b >= 0x61u8 && b <= 0x66u8 {
        hex[(b - 0x61u8 + 10u8) as usize]
    } else {
        ""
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
        let raw = decode_hex_bytes(self.canonical_bytes_hex.as_str())?;
        let ep = b3(&self.entry_pre_blake3)?;
        let eb = b3(&self.body_blake3)?;
        let mb = b3(&self.merkle_blake3)?;
        let mut ds: V<Ed> = V::with_capacity(self.callee_edges.len());
        let mut i: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(invariant i <= self.callee_edges@.len(), decreases self.callee_edges@.len() - i)
        )]
        while i < self.callee_edges.len() {
            let e = &self.callee_edges[i];
            let p = e.parts();
            ds.push(e.to_desc(b3(p.5)?, b3(p.6)?));
            i += 1;
        }
        let mut eh = vec![0u8; sar::merkle_v2_verify_hdr_cap(ds.len())];
        let mw = match sar::verify_ssa_merkle_v2_from_edges_core(
            self.schema.as_str().as_bytes(),
            self.node_kind.as_str().as_bytes(),
            [self.arity, self.num_slots, self.ret_slot],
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
            self.arity,
            self.num_slots,
            self.ret_slot,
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
    let mut wt: V<(U, U, u64, u64)> = V::with_capacity(ep.writable_tables.len());
    let mut i: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant i <= ep.writable_tables@.len(), decreases ep.writable_tables@.len() - i)
    )]
    while i < ep.writable_tables.len() {
        let x = &ep.writable_tables[i];
        wt.push((x.ptr_arg, x.cap_arg, x.elem_stride, x.max_cap));
        i += 1;
    }
    let cap = sar::entry_pre_encoded_cap(
        ep.readable_const.len(),
        ep.writable_const.len(),
        ep.readable_slices.len(),
        wt.len(),
        ep.arg_bounds.len(),
    );
    let mut t = vec![0u8; cap];
    let n = match sar::encode_entry_pre_into_core(
        ep.has_world_token,
        ep.readable_const.as_slice(),
        ep.writable_const.as_slice(),
        ep.readable_slices.as_slice(),
        wt.as_slice(),
        ep.arg_bounds.as_slice(),
        t.as_mut_slice(),
    ) {
        Ok(n) => n,
        Err(e) => return Err(se(e)),
    };
    b.extend_from_slice(&t.as_slice()[0..n]);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn call_stmt(c: &mut V<U>, k: CallTargetKind, d: U, i: U, h: &Bh, a: &[U]) -> R<sar::CoreFlatStmt> {
    let ao = c.len();
    c.extend_from_slice(a);
    let sw = match k {
        CallTargetKind::Builtin => false,
        CallTargetKind::Sw => true,
    };
    Ok(sar::CoreFlatStmt::Call(sw, d, i, b3(h)?, ao, a.len()))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn flat_stmt_nodes(s: St) -> nat decreases s {
    match s {
        St::IfNz { cond: _, then_body: t, else_body: e } => 1 + flat_stmt_nodes(*t) + flat_stmt_nodes(*e),
        St::ForLoop { count_slot: _, iter_slot: _, body: b } => 1 + flat_stmt_nodes(*b),
        St::Pair(a, b) => 1 + flat_stmt_nodes(*a) + flat_stmt_nodes(*b),
        St::Nop
        | St::SetConst { dst: _, imm: _ }
        | St::Copy { dst: _, src: _ }
        | St::BinOp { op: _, dst: _, lhs: _, rhs: _ }
        | St::Load { rc: _, width: _, dst: _, base: _, idx: _ }
        | St::LoadBE { rc: _, width: _, dst: _, base: _, idx: _ }
        | St::Store { rc: _, width: _, base: _, idx: _, val: _ }
        | St::StoreBE { rc: _, width: _, base: _, idx: _, val: _ }
        | St::Call { dst: _, callee_idx: _, callee_hash: _, args: _ }
        | St::CallSW { dst: _, callee_idx: _, callee_hash: _, args: _ }
        | St::BreakIf { cond_slot: _ } => 1,
    }
}
spec fn flat_stack_nodes(stk: Seq<&St>) -> nat decreases stk.len() {
    if stk.len() == 0 { 0 } else { flat_stmt_nodes(*stk.last()) + flat_stack_nodes(stk.drop_last()) }
}
proof fn lemma_flat_stack_push(stk: Seq<&St>, x: &St)
    ensures flat_stack_nodes(stk.push(x)) == flat_stmt_nodes(*x) + flat_stack_nodes(stk),
{
    assert(stk.push(x).last() == x);
    assert(stk.push(x).drop_last() =~= stk);
}
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(
        ensures
            flat_stack_nodes(final(stk)@) == flat_stmt_nodes(*x) + flat_stack_nodes(old(stk)@),
    )
)]
fn push_stk<'a>(stk: &mut V<&'a St>, x: &'a St) {
    #[cfg(verus_keep_ghost)]
    proof! { lemma_flat_stack_push(stk@, x); }
    stk.push(x);
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn flat(s: &St, o: &mut V<sar::CoreFlatStmt>, c: &mut V<U>) -> R {
    use sar::CoreFlatStmt as C;
    let mut stk: V<&St> = vec![s];
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases flat_stack_nodes(stk@)))]
    while stk.len() > 0 {
        let cur = match stk.pop() {
            Some(cur) => cur,
            None => break,
        };
        let n = match cur {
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
            } => call_stmt(c, CallTargetKind::Builtin, *d, *i, h, a.as_slice())?,
            St::CallSW {
                dst: d,
                callee_idx: i,
                callee_hash: h,
                args: a,
            } => call_stmt(c, CallTargetKind::Sw, *d, *i, h, a.as_slice())?,
            St::BreakIf { cond_slot: k } => C::BreakIf(*k),
            St::IfNz {
                cond: k,
                then_body: t,
                else_body: e,
            } => {
                push_stk(&mut stk, &**e);
                push_stk(&mut stk, &**t);
                C::IfNz(*k)
            }
            St::ForLoop {
                count_slot: n,
                iter_slot: i,
                body: b,
            } => {
                push_stk(&mut stk, &**b);
                C::ForLoop(*n, *i)
            }
            St::Pair(a, b) => {
                push_stk(&mut stk, &**b);
                push_stk(&mut stk, &**a);
                C::Pair
            }
        };
        o.push(n);
    }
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
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant idx <= i.callees@.len(), decreases i.callees@.len() - idx))]
    while idx < i.callees.len() {
        let x = &i.callees[idx];
        cs.push(P::bi(
            x.callee_idx,
            x.builtin_kind.canonical_tag(),
            b3(&x.ssa_blake3)?,
            b3(&x.raw_text_blake3)?,
        ));
        idx += 1;
    }
    let s0 = cs.len();
    let mut idx2: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant idx2 <= i.sw_imports@.len(), decreases i.sw_imports@.len() - idx2))]
    while idx2 < i.sw_imports.len() {
        let x = &i.sw_imports[idx2];
        let p = cep.len();
        encode_entry_pre_canonical(&x.entry_pre, &mut cep)?;
        cs.push(P::swi(
            x.callee_idx,
            x.depth,
            x.arity,
            b3(&x.import_id_hex)?,
            p,
            cep.len() - p,
        ));
        idx2 += 1;
    }
    let s1 = cs.len();
    let mut idx3: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant idx3 <= i.sw_callees@.len(), decreases i.sw_callees@.len() - idx3))]
    while idx3 < i.sw_callees.len() {
        let x = &i.sw_callees[idx3];
        let p = cep.len();
        encode_entry_pre_canonical(&x.entry_pre, &mut cep)?;
        cs.push(P::swc(
            x.callee_idx,
            x.depth,
            x.arity,
            b3(&x.ssa_blake3)?,
            b3(&x.raw_text_blake3)?,
            p,
            cep.len() - p,
        ));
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
    Ok(bh(&map_merkle_digest(sar::hash_ssa_v1_view_core(
        &fp.view(),
    ))?))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_portable_store_world_prog_blake3(p: &Pr) -> R<B3> {
    let fp = build_flat_prog(hi(p))?;
    map_merkle_digest(sar::hash_ssa_portable_view_core(&fp.view()))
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
    let mb = bh(&w.root_digest());
    let mut ls: M<U, S> = M::new();
    let mut i1: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i1 <= p.callees@.len(), decreases p.callees@.len() - i1))]
    while i1 < p.callees.len() {
        ls.insert(
            p.callees[i1].callee_idx,
            p.callees[i1].canonical_name.clone(),
        );
        i1 += 1;
    }
    let mut i2: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i2 <= p.sw_imports@.len(), decreases p.sw_imports@.len() - i2))]
    while i2 < p.sw_imports.len() {
        ls.insert(
            p.sw_imports[i2].callee_idx,
            p.sw_imports[i2].diagnostic_label.clone(),
        );
        i2 += 1;
    }
    let mut i3: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i3 <= p.sw_callees@.len(), decreases p.sw_callees@.len() - i3))]
    while i3 < p.sw_callees.len() {
        ls.insert(
            p.sw_callees[i3].callee_idx,
            p.sw_callees[i3].canonical_name.clone(),
        );
        i3 += 1;
    }
    let mut callee_edges: V<Me> = V::with_capacity(r.edge_count);
    let mut ei: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ei <= r.edge_count, r.edge_count <= eo@.len(), decreases r.edge_count - ei))]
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
    Ok(Mn {
        schema: "noble-merkle-ssa/v1".to_string(),
        node_kind: "store_world_v2".to_string(),
        merkle_blake3: mb,
        entry_pre_blake3: bh(&w.entry_pre_digest()),
        body_blake3: bh(&w.body_digest()),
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
            source_path_hint: match h {
                Some(path) => Some(path.to_string()),
                None => None,
            },
        },
    })
}
