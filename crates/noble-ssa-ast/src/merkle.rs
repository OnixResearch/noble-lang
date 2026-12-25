#![forbid(unsafe_code)]
use crate::ast::*;
use alloc::{
    borrow::ToOwned,
    collections::BTreeMap as M,
    format,
    string::{String, ToString},
    vec::Vec,
};
pub use noble_pcc_elf_core::nssa_merkle_core::checked_usize_to_u32;
use noble_pcc_elf_core::{
    nssa_merkle_core::{
        self as nmc, NssaMerkleCoreError, NssaMerkleHeaderV2, NSSA_TAG_EDGE_SW_CALLEE as T_SWC,
        NSSA_TAG_EDGE_SW_IMPORT as T_SWI,
    },
    tcb_parsers::strict_json_core::decode_hex_nibble,
};
macro_rules! cstrs {
    ($($a:ident : $n:ident = $v:literal),* $(,)?) => {
        $(pub const $n: &str = $v; const $a: &str = $n;)*
    };
}
cstrs!(
    D_SSA: STORE_WORLD_SSA_DOMAIN = "noble-pcc-store-world-ssa/v1",
    D_PRT: SW_PORTABLE_PROG_DOMAIN = "noble-sw-portable-prog/v2",
    D_SCH: MERKLE_SCHEMA = "noble-merkle-ssa/v1",
    D_KND: SW_MERKLE_NODE_KIND = "store_world_v2",
    D_V2: SW_MERKLE_V2_DOMAIN = "noble-merkle-ssa/v1:store-world/v2",
    D_PRE: SW_MERKLE_ENTRY_PRE_DOMAIN = "noble-merkle-ssa/v1:store-world-entry-pre/v2",
    D_BDY: SW_MERKLE_BODY_DOMAIN = "noble-merkle-ssa/v1:store-world-body/v2",
    D_ALS: EXPORT_ALIAS_SIDE_TABLE_SCHEMA = "noble-export-alias-side-table/v1",
);
const E_P: &str = "E_SW_PARSE";
const E_H: &str = "E_SW_MERKLE_HEX";
const E_UC: &str = "E_SW_MERKLE_UNKNOWN_CALLEE";
const E_BD: &str = "E_SW_MERKLE_BODY_DIGEST_MISMATCH";
type R<T = ()> = Result<T, AstError>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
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
fn merr(c: &str, m: impl Into<String>) -> AstError {
    AstError::new(c, m)
}
macro_rules! mr {
    ($c:expr, $k:expr) => {
        ensure!($c, merr($k, ""))
    };
}
pub fn blake3_domain_raw(dom: &str, data: &[u8]) -> B3 {
    nmc::blake3_domain_hash_nostd(dom.as_bytes(), data)
}
pub fn blake3_domain(dom: &str, data: &[u8]) -> String {
    encode_hex_bytes(&blake3_domain_raw(dom, data))
}
pub fn encode_hex_bytes(bs: &[u8]) -> String {
    const H: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bs.len() * 2);
    for &b in bs {
        s.push(H[(b >> 4) as usize] as char);
        s.push(H[(b & 0xf) as usize] as char);
    }
    s
}
pub fn decode_hex_bytes(hex: &str) -> R<V<u8>> {
    mr!(hex.len().is_multiple_of(2), E_H);
    let nib = |c| decode_hex_nibble(c).map_err(|_| merr(E_H, ""));
    hex.as_bytes()
        .chunks_exact(2)
        .map(|c| Ok((nib(c[0])? << 4) | nib(c[1])?))
        .collect()
}
pub(crate) fn checked_u32(v: usize, l: &str) -> R<u32> {
    checked_usize_to_u32(v).map_err(|_| merr(E_P, format!("`{l}`={v}>u32")))
}
fn cu(v: usize) -> R<u32> {
    checked_u32(v, "")
}
pub(crate) fn push_u32_e<E: FromAstErr>(vs: &[usize], l: &str, o: &mut V<u8>) -> Result<(), E> {
    for &v in vs {
        o.extend_from_slice(&checked_u32(v, l).map_err(E::from_ast)?.to_le_bytes());
    }
    Ok(())
}
pub(crate) fn push_u64s(vs: &[u64], o: &mut V<u8>) {
    for &v in vs {
        o.extend_from_slice(&v.to_le_bytes());
    }
}
pub(crate) fn push_cstr(bs: &[u8], o: &mut V<u8>) {
    o.extend_from_slice(bs);
    o.push(0);
}
fn pu(vs: &[usize], o: &mut V<u8>) -> R {
    push_u32_e(vs, "", o)
}
fn pc(h: &Bh, o: &mut V<u8>) {
    push_cstr(h.as_bytes(), o);
}
fn pt32(ts: &[u8], vs: &[usize], o: &mut V<u8>) -> R {
    o.extend_from_slice(ts);
    pu(vs, o)
}
pub(crate) fn push_list<T, E: FromAstErr>(
    xs: &[T],
    l: &str,
    o: &mut V<u8>,
    f: impl Fn(&T, &mut V<u8>) -> Result<(), E>,
) -> Result<(), E> {
    push_u32_e(&[xs.len()], l, o)?;
    xs.iter().try_for_each(|x| f(x, o))
}
fn pl<T>(xs: &[T], o: &mut V<u8>, f: impl Fn(&T, &mut V<u8>) -> R) -> R {
    push_list(xs, "", o, f)
}
pub(crate) fn push_u32_list<E: FromAstErr>(vs: &[usize], l: &str, o: &mut V<u8>) -> Result<(), E> {
    push_u32_e(&[vs.len()], l, o)?;
    push_u32_e(vs, l, o)
}
fn p32_64(us: &[usize], xs: &[u64], o: &mut V<u8>) -> R {
    pu(us, o)?;
    push_u64s(xs, o);
    Ok(())
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StoreWorldMerkleEdge {
    Builtin {
        callee_idx: usize,
        builtin_kind_tag: u8,
        callee_ssa_blake3: Bh,
    },
    SwImport {
        callee_idx: usize,
        depth: usize,
        arity: usize,
        import_id_blake3: Bh,
        entry_pre_blake3: Bh,
    },
    SwCallee {
        callee_idx: usize,
        depth: usize,
        arity: usize,
        callee_ssa_blake3: Bh,
        entry_pre_blake3: Bh,
    },
}
impl Me {
    const fn unpack(&self) -> (usize, u8, O<(usize, usize, &Bh, &Bh)>, O<(u8, &Bh)>) {
        match self {
            Self::Builtin {
                callee_idx: i,
                builtin_kind_tag: k,
                callee_ssa_blake3: s,
            } => (*i, 0, None, Some((*k, s))),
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
    pub const fn callee_idx(&self) -> usize {
        self.unpack().0
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportAliasSideTable {
    pub schema: String,
    pub root_export_alias: String,
    pub aliases: M<String, Bh>,
    pub callee_diagnostic_labels: M<usize, String>,
    pub source_path_hint: O<String>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreWorldMerkleNode {
    pub schema: String,
    pub node_kind: String,
    pub merkle_blake3: Bh,
    pub entry_pre_blake3: Bh,
    pub body_blake3: Bh,
    pub arity: usize,
    pub num_slots: usize,
    pub ret_slot: usize,
    pub callee_edges: V<Me>,
    pub canonical_bytes_hex: String,
    pub export_alias_side_table: ExportAliasSideTable,
}
impl Mn {
    pub fn verify_digest(&self) -> R {
        let Self {
            schema: sc,
            node_kind: nk,
            merkle_blake3: mb,
            entry_pre_blake3: ep,
            body_blake3: bb,
            arity: a,
            num_slots: ns,
            ret_slot: rs,
            callee_edges: es,
            canonical_bytes_hex: hx,
            export_alias_side_table: _,
        } = self;
        mr!(sc == D_SCH, "E_SW_MERKLE_SCHEMA");
        mr!(nk == D_KND, "E_SW_MERKLE_KIND");
        let (raw, eb) = (decode_hex_bytes(hx)?, bb.to_bytes_32()?);
        let eh = hdr_v2(*a, *ns, *rs, ep.to_bytes_32()?, es, &eb)?;
        let bs = nmc::verify_merkle_v2_header_prefix_and_body(&raw, &eh).map_err(|e| {
            merr(
                match e {
                    NssaMerkleCoreError::EmptyBodySlice => E_BD,
                    _ => "E_SW_MERKLE_HEADER_MISMATCH",
                },
                "",
            )
        })?;
        mr!(blake3_domain_raw(D_BDY, &raw[bs..]) == eb, E_BD);
        mr!(
            encode_hex_bytes(&blake3_domain_raw(D_V2, &raw)) == mb.as_str(),
            "E_SW_MERKLE_DIGEST_MISMATCH"
        );
        Ok(())
    }
}
fn hdr_v2(a: usize, ns: usize, rs: usize, ep: B3, es: &[Me], br: &B3) -> R<V<u8>> {
    let mut o = V::with_capacity(128);
    o.extend_from_slice(&nmc::encode_merkle_v2_header(&NssaMerkleHeaderV2 {
        arity: cu(a)?,
        num_slots: cu(ns)?,
        ret_slot: cu(rs)?,
        entry_pre_blake3: ep,
        edge_count: cu(es.len())?,
    }));
    for e in es {
        let (i, tag, sw, bi) = e.unpack();
        if let Some((k, s)) = bi {
            o.extend_from_slice(&nmc::encode_merkle_edge_builtin(
                cu(i)?,
                k,
                &s.to_bytes_32()?,
            ));
        } else if let Some((d, ar, t, p)) = sw {
            o.extend_from_slice(
                &nmc::encode_merkle_edge_sw(
                    tag,
                    cu(i)?,
                    cu(d)?,
                    cu(ar)?,
                    &t.to_bytes_32()?,
                    &p.to_bytes_32()?,
                )
                .map_err(|_| merr(E_P, ""))?,
            );
        }
    }
    o.extend_from_slice(br);
    Ok(o)
}
pub(crate) fn encode_entry_pre_canonical(ep: &Ep, b: &mut V<u8>) -> R {
    let Ep {
        readable_const: rc,
        writable_const: wc,
        readable_slices: rs,
        writable_tables: wt,
        arg_bounds: ab,
        has_world_token: wt_,
    } = ep;
    b.push(u8::from(*wt_));
    for xs in [rc, wc] {
        pl(xs, b, |&(a, n), o| p32_64(&[a], &[n], o))?;
    }
    pl(rs, b, |&(p, l, m), o| p32_64(&[p, l], &[m], o))?;
    pl(
        wt,
        b,
        |&WritableTableExtent {
             ptr_arg: p,
             cap_arg: c,
             elem_stride: s,
             max_cap: m,
         },
         o| p32_64(&[p, c], &[s, m], o),
    )?;
    pl(ab, b, |&(a, lo, hi), o| p32_64(&[a], &[lo, hi], o))
}
enum Mode<'a> {
    Can,
    Prt(&'a [Rb], &'a [Rc], &'a [Ri]),
    V2(&'a M<usize, Me>),
}
fn enc_call(
    sw: bool,
    dst: usize,
    idx: usize,
    h: &Bh,
    args: &[usize],
    m: &Mode<'_>,
    o: &mut V<u8>,
) -> R {
    pt32(&[if sw { 12 } else { 8 }], &[dst, idx], o)?;
    match m {
        Mode::Can => pc(h, o),
        Mode::Prt(cs, sc, si) => {
            let (t, id) = if sw {
                si.iter()
                    .find(|c| c.callee_idx == idx)
                    .map(|i| (2u8, &i.import_id_hex))
                    .or_else(|| {
                        sc.iter()
                            .find(|c| c.callee_idx == idx)
                            .map(|c| (1u8, &c.ssa_blake3))
                    })
                    .ok_or_else(|| merr(E_P, ""))?
            } else {
                let r = cs
                    .iter()
                    .find(|c| c.callee_idx == idx)
                    .ok_or_else(|| merr(E_P, ""))?;
                (r.builtin_kind.canonical_tag(), &r.ssa_blake3)
            };
            o.push(t);
            pc(id, o);
        }
        Mode::V2(es) => {
            let e = es.get(&idx).ok_or_else(|| merr(E_UC, ""))?;
            let (_, tag, swp, bip) = e.unpack();
            let (t, id) = match (sw, swp, bip) {
                (false, _, Some((k, s))) => (k, s),
                (true, Some((_, _, id, _)), _) => {
                    mr!(tag != T_SWI || h == id, "E_SW_MERKLE_CALLEE_HASH_MISMATCH");
                    (tag, id)
                }
                _ => return Err(merr(E_UC, "")),
            };
            o.push(t);
            o.extend_from_slice(&id.to_bytes_32()?);
        }
    }
    push_u32_list(args, "", o)
}
fn enc_stmt(st: &St, m: &Mode<'_>, o: &mut V<u8>) -> R {
    let mem = |t, rc: &MemRegionClass, w: u8, s: [usize; 3], o: &mut V<u8>| {
        pt32(&[t, rc.canonical_tag(), w], &s, o)
    };
    match st {
        St::Nop => o.push(0),
        St::SetConst { dst: d, imm: x } => {
            pt32(&[1], &[*d], o)?;
            push_u64s(&[*x], o);
        }
        St::Copy { dst: d, src: s } => pt32(&[2], &[*d, *s], o)?,
        St::BinOp {
            op,
            dst: d,
            lhs: l,
            rhs: r,
        } => pt32(&[3, op.canonical_tag()], &[*d, *l, *r], o)?,
        St::Load {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem(4, rc, w.canonical_tag(), [*d, *b, *i], o)?,
        St::LoadBE {
            rc,
            width: w,
            dst: d,
            base: b,
            idx: i,
        } => mem(5, rc, w.canonical_tag(), [*d, *b, *i], o)?,
        St::Store {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem(6, rc, w.canonical_tag(), [*b, *i, *v], o)?,
        St::StoreBE {
            rc,
            width: w,
            base: b,
            idx: i,
            val: v,
        } => mem(7, rc, w.canonical_tag(), [*b, *i, *v], o)?,
        St::Call {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => enc_call(false, *d, *i, h, a, m, o)?,
        St::CallSW {
            dst: d,
            callee_idx: i,
            callee_hash: h,
            args: a,
        } => enc_call(true, *d, *i, h, a, m, o)?,
        St::IfNz {
            cond: c,
            then_body: t,
            else_body: e,
        } => {
            pt32(&[9], &[*c], o)?;
            enc_stmt(t, m, o)?;
            enc_stmt(e, m, o)?;
        }
        St::ForLoop {
            count_slot: c,
            iter_slot: i,
            body: b,
        } => {
            pt32(&[10], &[*c, *i], o)?;
            enc_stmt(b, m, o)?;
        }
        St::BreakIf { cond_slot: c } => pt32(&[13], &[*c], o)?,
        St::Pair(a, b) => {
            o.push(11);
            enc_stmt(a, m, o)?;
            enc_stmt(b, m, o)?;
        }
    }
    Ok(())
}
pub struct StoreWorldHashInputs<'a> {
    pub arity: usize,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub ret_slot: usize,
    pub body: &'a St,
    pub entry_pre: &'a Ep,
    pub callees: &'a [Rb],
    pub sw_callees: &'a [Rc],
    pub sw_imports: &'a [Ri],
}
pub fn compute_store_world_ssa_blake3(i: StoreWorldHashInputs<'_>) -> R<Bh> {
    let mut b = V::with_capacity(512);
    pu(&[i.arity, i.num_slots, i.frame_bytes, i.ret_slot], &mut b)?;
    encode_entry_pre_canonical(i.entry_pre, &mut b)?;
    pl(i.callees, &mut b, |x, o| {
        o.push(x.builtin_kind.canonical_tag());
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
    enc_stmt(i.body, &Mode::Can, &mut b)?;
    Bh::parse(&blake3_domain(D_SSA, &b))
}
fn psw<T>(xs: &[T], b: &mut V<u8>, f: impl Fn(&T) -> ([usize; 3], &Bh, &Ep)) -> R {
    pl(xs, b, |x, o| {
        let (n, id, ep) = f(x);
        pu(&n, o)?;
        pc(id, o);
        encode_entry_pre_canonical(ep, o)
    })
}
pub fn compute_portable_store_world_prog_blake3(p: &Pr) -> R<B3> {
    let mut b = V::with_capacity(512);
    pu(&[p.arity, p.num_slots, p.ret_slot], &mut b)?;
    encode_entry_pre_canonical(&p.entry_pre, &mut b)?;
    pl(&p.callees, &mut b, |x, o| {
        pu(&[x.callee_idx], o)?;
        o.push(x.builtin_kind.canonical_tag());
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
    enc_stmt(
        &p.body,
        &Mode::Prt(&p.callees, &p.sw_callees, &p.sw_imports),
        &mut b,
    )?;
    Ok(blake3_domain_raw(D_PRT, &b))
}
fn hpre(p: &Ep) -> R<(B3, Bh)> {
    let mut b = V::with_capacity(128);
    encode_entry_pre_canonical(p, &mut b)?;
    let r = blake3_domain_raw(D_PRE, &b);
    Ok((r, Bh::from_digest_bytes(&r)))
}
pub fn hash_store_world_as_merkle_v2(prog: &Pr) -> R<Mn> {
    hash_store_world_as_merkle_v2_with_alias(prog, None)
}
pub fn hash_store_world_as_merkle_v2_with_alias(p: &Pr, hint: O<&str>) -> R<Mn> {
    let ((epr, epb), mut by_i, mut lbls) = (hpre(&p.entry_pre)?, M::new(), M::new());
    let mut add = |i: usize, l: &str, e: Me| {
        mr!(
            by_i.insert(i, e).is_none(),
            "E_SW_MERKLE_DUPLICATE_CALLEE_IDX"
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
                builtin_kind_tag: x.builtin_kind.canonical_tag(),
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
    let (es, mut bb): (V<_>, V<u8>) = (by_i.values().cloned().collect(), V::with_capacity(256));
    enc_stmt(&p.body, &Mode::V2(&by_i), &mut bb)?;
    let br = blake3_domain_raw(D_BDY, &bb);
    let mut cb = hdr_v2(p.arity, p.num_slots, p.ret_slot, epr, &es, &br)?;
    cb.extend_from_slice(&bb);
    let mb = Bh::from_digest_bytes(&blake3_domain_raw(D_V2, &cb));
    let node = Mn {
        schema: D_SCH.to_string(),
        node_kind: D_KND.to_string(),
        merkle_blake3: mb.clone(),
        entry_pre_blake3: epb,
        body_blake3: Bh::from_digest_bytes(&br),
        arity: p.arity,
        num_slots: p.num_slots,
        ret_slot: p.ret_slot,
        callee_edges: es,
        canonical_bytes_hex: encode_hex_bytes(&cb),
        export_alias_side_table: ExportAliasSideTable {
            schema: D_ALS.to_string(),
            root_export_alias: p.fn_name.clone(),
            aliases: M::from([(p.fn_name.clone(), mb)]),
            callee_diagnostic_labels: lbls,
            source_path_hint: hint.map(ToOwned::to_owned),
        },
    };
    node.verify_digest()?;
    Ok(node)
}
