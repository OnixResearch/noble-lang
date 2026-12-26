#![forbid(unsafe_code)]
use crate::ast::*;
use alloc::{borrow::ToOwned, collections::BTreeMap as M, string::String, vec::Vec};
pub use noble_pcc_elf_core::nssa_merkle_core::checked_usize_to_u32;
use noble_pcc_elf_core::{
    nssa_merkle_core::{
        self as nmc, NSSA_TAG_EDGE_BUILTIN as T_BI, NSSA_TAG_EDGE_SW_CALLEE as T_SWC,
        NSSA_TAG_EDGE_SW_IMPORT as T_SWI,
    },
    tcb_parsers::ssa_merkle_roles_core as smr,
};
pub use smr::{
    EXPORT_ALIAS_SIDE_TABLE_SCHEMA, MERKLE_SCHEMA, STORE_WORLD_SSA_DOMAIN, SW_MERKLE_BODY_DOMAIN,
    SW_MERKLE_ENTRY_PRE_DOMAIN, SW_MERKLE_NODE_KIND, SW_MERKLE_V2_DOMAIN, SW_PORTABLE_PROG_DOMAIN,
};
const E_P: &str = "E_SW_PARSE";
const E_UC: &str = "E_SW_MERKLE_UNKNOWN_CALLEE";
type S = String;
type U = usize;
type R<T = ()> = Result<T, AstError>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type VB = V<u8>;
type B3 = [u8; 32];
type Bh = Blake3Hex;
type Ep = StoreWorldEntryPre;
type Me = StoreWorldMerkleEdge;
type Mn = StoreWorldMerkleNode;
type Pr = StoreWorldSsaProgram;
type St = StoreWorldStmt;
type Rb = ResolvedBuiltinCallee;
type Rc = ResolvedSwCallee;
type Ri = ResolvedSwImport;
fn merr(c: &str) -> AstError {
    AstError::new(c, "")
}
pub fn blake3_domain_raw(dom: &str, data: &[u8]) -> B3 {
    nmc::blake3_domain_hash_nostd(dom.as_bytes(), data)
}
use self::{blake3_domain_raw as bd, encode_entry_pre_canonical as enc_ep, push_list as pl};
pub fn blake3_domain(dom: &str, data: &[u8]) -> S {
    encode_hex_bytes(&bd(dom, data))
}
pub fn encode_hex_bytes(bs: &[u8]) -> S {
    let mut s = S::with_capacity(bs.len() * 2);
    for &b in bs {
        let (h, l) = smr::encode_hex_byte(b);
        s.push(h as char);
        s.push(l as char);
    }
    s
}
pub fn decode_hex_bytes(hex: &str) -> R<VB> {
    ensure!(hex.len().is_multiple_of(2), merr("E_SW_MERKLE_HEX"));
    hex.as_bytes()
        .chunks_exact(2)
        .map(|c| smr::decode_hex_pair(c[0], c[1]).map_err(|e| merr(e.error_code())))
        .collect()
}
fn cu(v: U) -> R<u32> {
    checked_usize_to_u32(v).map_err(|_| merr(E_P))
}
fn ex(o: &mut VB, b: &[u8]) {
    o.extend_from_slice(b);
}
pub(crate) fn push_u32_e<E: FromAstErr>(vs: &[U], o: &mut VB) -> Result<(), E> {
    for &v in vs {
        ex(o, &cu(v).map_err(E::from_ast)?.to_le_bytes());
    }
    Ok(())
}
pub(crate) fn push_u64s(vs: &[u64], o: &mut VB) {
    for &v in vs {
        ex(o, &v.to_le_bytes());
    }
}
pub(crate) fn push_cstr(bs: &[u8], o: &mut VB) {
    ex(o, bs);
    o.push(0);
}
fn pu(vs: &[U], o: &mut VB) -> R {
    push_u32_e(vs, o)
}
fn pc(h: &Bh, o: &mut VB) {
    push_cstr(h.as_bytes(), o);
}
fn pt(ts: &[u8], vs: &[U], o: &mut VB) -> R {
    ex(o, ts);
    pu(vs, o)
}
pub(crate) fn push_list<T, E: FromAstErr>(
    xs: &[T],
    o: &mut VB,
    f: impl Fn(&T, &mut VB) -> Result<(), E>,
) -> Result<(), E> {
    push_u32_e(&[xs.len()], o)?;
    xs.iter().try_for_each(|x| f(x, o))
}
pub(crate) fn push_u32_list<E: FromAstErr>(vs: &[U], o: &mut VB) -> Result<(), E> {
    push_u32_e(&[vs.len()], o)?;
    push_u32_e(vs, o)
}
fn p32_64(us: &[U], xs: &[u64], o: &mut VB) -> R {
    pu(us, o)?;
    push_u64s(xs, o);
    Ok(())
}
der_eq!(
    pub enum StoreWorldMerkleEdge {
        Builtin {
            callee_idx: U,
            builtin_kind_tag: u8,
            callee_ssa_blake3: Bh,
        },
        SwImport {
            callee_idx: U,
            depth: U,
            arity: U,
            import_id_blake3: Bh,
            entry_pre_blake3: Bh,
        },
        SwCallee {
            callee_idx: U,
            depth: U,
            arity: U,
            callee_ssa_blake3: Bh,
            entry_pre_blake3: Bh,
        },
    }
);
pstruct!(@eq
    pub ExportAliasSideTable {
        schema, root_export_alias: S;
        aliases: M<S, Bh>;
        callee_diagnostic_labels: M<U, S>;
        source_path_hint: O<S>;
    }
    pub StoreWorldMerkleNode {
        schema, node_kind, canonical_bytes_hex: S;
        merkle_blake3, entry_pre_blake3, body_blake3: Bh;
        arity, num_slots, ret_slot: U;
        callee_edges: V<Me>;
        export_alias_side_table: ExportAliasSideTable;
    }
);
pstruct!(
    pub StoreWorldHashInputs<'a> {
        arity, num_slots, frame_bytes, ret_slot: U;
        body: &'a St;
        entry_pre: &'a Ep;
        callees: &'a [Rb];
        sw_callees: &'a [Rc];
        sw_imports: &'a [Ri];
    }
);
impl Me {
    const fn unpack(&self) -> (U, u8, O<(U, U, &Bh, &Bh)>, O<(u8, &Bh)>) {
        match self {
            Self::Builtin {
                callee_idx: i,
                builtin_kind_tag: k,
                callee_ssa_blake3: s,
            } => (*i, T_BI, None, Some((*k, s))),
            Self::SwImport {
                callee_idx: i,
                depth: d,
                arity: a,
                import_id_blake3: h,
                entry_pre_blake3: p,
            } => (*i, T_SWI, Some((*d, *a, h, p)), None),
            Self::SwCallee {
                callee_idx: i,
                depth: d,
                arity: a,
                callee_ssa_blake3: h,
                entry_pre_blake3: p,
            } => (*i, T_SWC, Some((*d, *a, h, p)), None),
        }
    }
    pub const fn callee_idx(&self) -> U {
        self.unpack().0
    }
}
impl Mn {
    pub fn verify_digest(&self) -> R {
        let Self {
            schema: s,
            node_kind: k,
            merkle_blake3: m,
            entry_pre_blake3: p,
            body_blake3: b,
            arity: a,
            num_slots: n,
            ret_slot: r,
            callee_edges: e,
            canonical_bytes_hex: h,
            export_alias_side_table: _,
        } = self;
        let (raw, eb) = (decode_hex_bytes(h)?, b.to_bytes_32()?);
        let eh = hdr_v2(*a, *n, *r, p.to_bytes_32()?, e, &eb)?;
        let _w = smr::verify_ssa_merkle_node_digests(
            s.as_bytes(),
            k.as_bytes(),
            *a,
            *n,
            *r,
            e.len(),
            &raw,
            &eh,
            &eb,
            &m.to_bytes_32()?,
        )
        .map_err(|er| merr(er.error_code()))?;
        Ok(())
    }
}
fn hdr_v2(a: U, ns: U, rs: U, ep: B3, es: &[Me], br: &B3) -> R<VB> {
    let w = smr::verify_ssa_merkle_header(a, ns, rs, es.len())
        .map_err(|_| merr("E_SW_MERKLE_HEADER_MISMATCH"))?;
    let mut o = V::with_capacity(128);
    ex(&mut o, &smr::encode_verified_merkle_v2_header(&w, &ep));
    for e in es {
        let (i, tag, sw, bi) = e.unpack();
        if let Some((k, s)) = bi {
            ex(
                &mut o,
                &nmc::encode_merkle_edge_builtin(cu(i)?, k, &s.to_bytes_32()?),
            );
        } else if let Some((d, ar, t, p)) = sw {
            ex(
                &mut o,
                &nmc::encode_merkle_edge_sw(
                    tag,
                    cu(i)?,
                    cu(d)?,
                    cu(ar)?,
                    &t.to_bytes_32()?,
                    &p.to_bytes_32()?,
                )
                .map_err(|_| merr(E_P))?,
            );
        }
    }
    ex(&mut o, br);
    Ok(o)
}
pub(crate) fn encode_entry_pre_canonical(ep: &Ep, b: &mut VB) -> R {
    let Ep {
        readable_const: r,
        writable_const: w,
        readable_slices: s,
        writable_tables: t,
        arg_bounds: a,
        has_world_token: h,
    } = ep;
    b.push(u8::from(*h));
    for xs in [r, w] {
        pl(xs, b, |&(x, n), o| p32_64(&[x], &[n], o))?;
    }
    pl(s, b, |&(p, l, m), o| p32_64(&[p, l], &[m], o))?;
    pl(
        t,
        b,
        |&WritableTableExtent {
             ptr_arg: p,
             cap_arg: c,
             elem_stride: s,
             max_cap: m,
         },
         o| p32_64(&[p, c], &[s, m], o),
    )?;
    pl(a, b, |&(x, lo, hi), o| p32_64(&[x], &[lo, hi], o))
}
enum Mode<'a> {
    Can,
    Prt(&'a [Rb], &'a [Rc], &'a [Ri]),
    V2(&'a M<U, Me>),
}
fn enc_call(ck: CallKind, d: U, i: U, h: &Bh, args: &[U], m: &Mode<'_>, o: &mut VB) -> R {
    let sw = matches!(ck, CallKind::StoreWorld);
    pt(&[if sw { 12 } else { 8 }], &[d, i], o)?;
    match m {
        Mode::Can => pc(h, o),
        Mode::Prt(cs, sc, si) => {
            let (t, id) = if sw {
                si.iter()
                    .find(|c| c.callee_idx == i)
                    .map(|x| (2u8, &x.import_id_hex))
                    .or_else(|| {
                        sc.iter()
                            .find(|c| c.callee_idx == i)
                            .map(|x| (1u8, &x.ssa_blake3))
                    })
            } else {
                cs.iter()
                    .find(|c| c.callee_idx == i)
                    .map(|r| (r.builtin_kind as u8, &r.ssa_blake3))
            }
            .ok_or_else(|| merr(E_P))?;
            o.push(t);
            pc(id, o);
        }
        Mode::V2(es) => {
            let (_, tag, swp, bip) = es.get(&i).ok_or_else(|| merr(E_UC))?.unpack();
            let (t, id) = match (sw, swp, bip) {
                (false, _, Some((k, s))) => (k, s),
                (true, Some((_, _, id, _)), _) => (tag, id),
                _ => return Err(merr(E_UC)),
            };
            smr::validate_merkle_v2_call_edge_binding(sw, tag, h == id)
                .map_err(|e| merr(e.error_code()))?;
            o.push(t);
            ex(o, &id.to_bytes_32()?);
        }
    }
    push_u32_list(args, o)
}
fn es(st: &St, m: &Mode<'_>, o: &mut VB) -> R {
    let mem = |t, rc: &MemRegionClass, w: u8, s: [U; 3], o: &mut VB| pt(&[t, *rc as u8, w], &s, o);
    match st {
        St::Nop => o.push(0),
        St::SetConst { dst: d, imm: x } => {
            pt(&[1], &[*d], o)?;
            push_u64s(&[*x], o);
        }
        St::Copy { dst: d, src: s } => pt(&[2], &[*d, *s], o)?,
        St::BinOp {
            op,
            dst: d,
            lhs: l,
            rhs: r,
        } => pt(&[3, *op as u8], &[*d, *l, *r], o)?,
        St::Load {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem(4, rc, *w as u8, [*d, *b, *i], o)?,
        St::LoadBE {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem(5, rc, *w as u8, [*d, *b, *i], o)?,
        St::Store {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem(6, rc, *w as u8, [*b, *i, *v], o)?,
        St::StoreBE {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem(7, rc, *w as u8, [*b, *i, *v], o)?,
        St::Call {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => enc_call(CallKind::Builtin, *d, *i, h, a, m, o)?,
        St::CallSW {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => enc_call(CallKind::StoreWorld, *d, *i, h, a, m, o)?,
        St::IfNz {
            cond: c,
            then_body: t,
            else_body: e,
        } => {
            pt(&[9], &[*c], o)?;
            es(t, m, o)?;
            es(e, m, o)?;
        }
        St::ForLoop {
            count_slot: c,
            iter_slot: i,
            body: b,
        } => {
            pt(&[10], &[*c, *i], o)?;
            es(b, m, o)?;
        }
        St::BreakIf { cond_slot: c } => pt(&[13], &[*c], o)?,
        St::Pair(a, b) => {
            o.push(11);
            es(a, m, o)?;
            es(b, m, o)?;
        }
    }
    Ok(())
}
pub fn compute_store_world_ssa_blake3(i: StoreWorldHashInputs<'_>) -> R<Bh> {
    let mut b = V::with_capacity(512);
    pu(&[i.arity, i.num_slots, i.frame_bytes, i.ret_slot], &mut b)?;
    enc_ep(i.entry_pre, &mut b)?;
    pl(i.callees, &mut b, |x, o| {
        o.push(x.builtin_kind as u8);
        pc(&x.ssa_blake3, o);
        pc(&x.raw_text_blake3, o);
        Ok(())
    })?;
    if !i.sw_callees.is_empty() {
        b.push(0xFE);
        pl(i.sw_callees, &mut b, |x, o| {
            pu(&[x.callee_idx], o)?;
            pc(&x.ssa_blake3, o);
            pc(&x.raw_text_blake3, o);
            Ok(())
        })?;
    }
    if !i.sw_imports.is_empty() {
        b.push(0xFD);
        pl(i.sw_imports, &mut b, |x, o| {
            pu(&[x.callee_idx, x.arity], o)?;
            pc(&x.import_id_hex, o);
            Ok(())
        })?;
    }
    es(i.body, &Mode::Can, &mut b)?;
    Ok(Bh::from_digest_bytes(&bd(STORE_WORLD_SSA_DOMAIN, &b)))
}
fn psw<T>(xs: &[T], b: &mut VB, f: impl Fn(&T) -> ([U; 3], &Bh, &Ep)) -> R {
    pl(xs, b, |x, o| {
        let (n, id, ep) = f(x);
        pu(&n, o)?;
        pc(id, o);
        enc_ep(ep, o)
    })
}
pub fn compute_portable_store_world_prog_blake3(p: &Pr) -> R<B3> {
    let mut b = V::with_capacity(512);
    pu(&[p.arity, p.num_slots, p.ret_slot], &mut b)?;
    enc_ep(&p.entry_pre, &mut b)?;
    pl(&p.callees, &mut b, |x, o| {
        pu(&[x.callee_idx], o)?;
        o.push(x.builtin_kind as u8);
        pc(&x.ssa_blake3, o);
        Ok(())
    })?;
    psw(&p.sw_imports, &mut b, |x| {
        (
            [x.callee_idx, x.depth, x.arity],
            &x.import_id_hex,
            &x.entry_pre,
        )
    })?;
    psw(&p.sw_callees, &mut b, |x| {
        (
            [x.callee_idx, x.depth, x.arity],
            &x.ssa_blake3,
            &x.entry_pre,
        )
    })?;
    es(
        &p.body,
        &Mode::Prt(&p.callees, &p.sw_callees, &p.sw_imports),
        &mut b,
    )?;
    Ok(bd(SW_PORTABLE_PROG_DOMAIN, &b))
}
fn hpre(p: &Ep) -> R<(B3, Bh)> {
    let mut b = V::with_capacity(128);
    enc_ep(p, &mut b)?;
    let r = bd(SW_MERKLE_ENTRY_PRE_DOMAIN, &b);
    Ok((r, Bh::from_digest_bytes(&r)))
}
pub fn hash_store_world_as_merkle_v2(prog: &Pr) -> R<Mn> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}
pub fn hash_store_world_as_merkle_v2_with_alias(p: &Pr, hint: O<&str>) -> R<Mn> {
    let ((epr, epb), mut by_i, mut lbls) = (hpre(&p.entry_pre)?, M::new(), M::new());
    let mut add = |i: U, l: &str, e: Me| {
        ensure!(
            by_i.insert(i, e).is_none(),
            merr("E_SW_MERKLE_DUPLICATE_CALLEE_IDX")
        );
        lbls.insert(i, l.to_owned());
        Ok(())
    };
    for x in &p.callees {
        add(
            x.callee_idx,
            &x.canonical_name,
            Me::Builtin {
                callee_idx: x.callee_idx,
                builtin_kind_tag: x.builtin_kind as u8,
                callee_ssa_blake3: x.ssa_blake3.clone(),
            },
        )?;
    }
    for x in &p.sw_imports {
        add(
            x.callee_idx,
            &x.diagnostic_label,
            Me::SwImport {
                callee_idx: x.callee_idx,
                depth: x.depth,
                arity: x.arity,
                import_id_blake3: x.import_id_hex.clone(),
                entry_pre_blake3: hpre(&x.entry_pre)?.1,
            },
        )?;
    }
    for x in &p.sw_callees {
        add(
            x.callee_idx,
            &x.canonical_name,
            Me::SwCallee {
                callee_idx: x.callee_idx,
                depth: x.depth,
                arity: x.arity,
                callee_ssa_blake3: x.ssa_blake3.clone(),
                entry_pre_blake3: hpre(&x.entry_pre)?.1,
            },
        )?;
    }
    let (edges, mut bb): (V<_>, VB) = (by_i.values().cloned().collect(), V::with_capacity(256));
    es(&p.body, &Mode::V2(&by_i), &mut bb)?;
    let br = bd(SW_MERKLE_BODY_DOMAIN, &bb);
    let mut cb = hdr_v2(p.arity, p.num_slots, p.ret_slot, epr, &edges, &br)?;
    ex(&mut cb, &bb);
    let mb = Bh::from_digest_bytes(&bd(SW_MERKLE_V2_DOMAIN, &cb));
    let node = Mn {
        schema: MERKLE_SCHEMA.into(),
        node_kind: SW_MERKLE_NODE_KIND.into(),
        merkle_blake3: mb.clone(),
        entry_pre_blake3: epb,
        body_blake3: Bh::from_digest_bytes(&br),
        arity: p.arity,
        num_slots: p.num_slots,
        ret_slot: p.ret_slot,
        callee_edges: edges,
        canonical_bytes_hex: encode_hex_bytes(&cb),
        export_alias_side_table: ExportAliasSideTable {
            schema: EXPORT_ALIAS_SIDE_TABLE_SCHEMA.into(),
            root_export_alias: p.fn_name.clone(),
            aliases: M::from([(p.fn_name.clone(), mb)]),
            callee_diagnostic_labels: lbls,
            source_path_hint: hint.map(ToOwned::to_owned),
        },
    };
    node.verify_digest()?;
    Ok(node)
}
