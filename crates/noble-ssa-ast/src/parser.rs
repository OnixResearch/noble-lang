#![forbid(unsafe_code)]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::{
    ast::{
        ByteOrder as BO, StoreWorldEntryPre as Ep, StoreWorldSsaProgram as Prog,
        StoreWorldStmt as S, *,
    },
    merkle::{compute_store_world_ssa_blake3, hi},
};
use alloc::{
    boxed::Box,
    collections::BTreeMap as M,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::{fmt, mem};
use noble_pcc_elf_core::{
    nssa_merkle_core as nmc,
    tcb_parsers::{
        nssa_parser_core as npc, ssa_ast_recipe_core as sar, ssa_merkle_roles_core as smr,
        wc_pin_ssa_core as wps,
    },
};
type P<T = ()> = Result<T, AstError>;
type V<T> = Vec<T>;
type U = usize;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn coded_err(c: &str, ln: U, msg: impl fmt::Display) -> AstError {
    let ln_s = ln.to_string();
    let msg_s = msg.to_string();
    AstError::new(
        c,
        concat_strs(&["line ", ln_s.as_str(), ": ", msg_s.as_str()]),
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ce(c: &str, ln: U) -> AstError {
    coded_err(c, ln, "")
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_slice(s: &str, lo: U, hi: U, ln: U) -> P<&str> {
    if lo <= hi && hi <= s.len() && s.is_char_boundary(hi) {
        let (prefix, _rest) = s.split_at(hi);
        if prefix.is_char_boundary(lo) {
            let (_before, sub) = prefix.split_at(lo);
            return Ok(sub);
        }
    }
    Err(ce(sar::E_SW_PARSE, ln))
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> a < b)
)]
fn check_lt(a: U, b: U) -> P {
    if a < b {
        Ok(())
    } else {
        Err(ce(sar::E_SW_PARSE, 0))
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures res.is_ok() <==> a <= b)
)]
fn check_le(a: U, b: U) -> P {
    if a <= b {
        Ok(())
    } else {
        Err(ce(sar::E_SW_PARSE, 0))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn intern<K: Ord, T>(m: &mut M<K, U>, v: &mut V<T>, k: K, x: T, i: U) -> U {
    match m.get(&k) {
        Some(existing) => *existing,
        None => {
            v.push(x);
            m.insert(k, i);
            i
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bx(s: S) -> Box<S> {
    Box::new(s)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res => ensures final(v)@.len() == old(v)@.len())
)]
fn tk(v: &mut V<S>, i: U) -> P<S> {
    check_lt(i, v.len())?;
    let mut tmp = S::Nop;
    mem::swap(&mut v[i], &mut tmp);
    Ok(tmp)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
enum LeafSource<'a, R: CalleeLookup> {
    Stmts(&'a mut V<S>),
    Events {
        evs: &'a [sar::CoreStmtEvent],
        src: &'a str,
        ep: &'a Ep,
        resolver: &'a R,
        ct: &'a mut CTab,
    },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn eval_leaf<R: CalleeLookup>(src_kind: &mut LeafSource<'_, R>, ei: U) -> P<S> {
    use sar::CoreStmtEvent as E;
    match src_kind {
        LeafSource::Stmts(stmts) => tk(stmts, ei),
        LeafSource::Events {
            evs,
            src,
            ep,
            resolver,
            ct,
        } => {
            check_lt(ei, evs.len())?;
            let stmt = match evs[ei] {
                E::SetConst(dst, imm) => S::SetConst { dst, imm },
                E::Copy(dst, s) => S::Copy { dst, src: s },
                E::BinOp(op, dst, lhs, rhs) => S::BinOp { op, dst, lhs, rhs },
                E::Load(b, rc, width, dst, base, idx) => match b {
                    BO::BigEndian => S::LoadBE {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    },
                    BO::LittleEndian => S::Load {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    },
                },
                E::Store(b, rc, width, base, idx, val) => match b {
                    BO::BigEndian => S::StoreBE {
                        rc,
                        width,
                        base,
                        idx,
                        val,
                    },
                    BO::LittleEndian => S::Store {
                        rc,
                        width,
                        base,
                        idx,
                        val,
                    },
                },
                E::Call(f, d, lo, hi, n, a, ln) => {
                    if n > 4 {
                        return Err(ce(sar::E_SW_PARSE, ln));
                    }
                    let sel = str_slice(src, lo, hi, ln)?;
                    let mut args: V<U> = V::with_capacity(n);
                    let mut k: U = 0;
                    #[cfg_attr(
                        verus_keep_ghost,
                        verus_spec(invariant k <= n, n <= 4, decreases n - k)
                    )]
                    while k < n {
                        args.push(a[k]);
                        k += 1;
                    }
                    let ck = if f {
                        CallTargetKind::Sw
                    } else {
                        CallTargetKind::Builtin
                    };
                    ct.res(*resolver, ep, ck, sel, d, args, ln)?
                }
                E::BreakIf(cond_slot) => S::BreakIf { cond_slot },
                E::Nop
                | E::BeginIf(_)
                | E::BeginElse
                | E::EndIf
                | E::BeginFor(_, _)
                | E::EndFor => S::Nop,
            };
            Ok(stmt)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn eval_arena<R: CalleeLookup>(
    ns: &[wps::CoreStmtNode],
    ar: wps::CoreSsaBuiltArena,
    leaves: &mut LeafSource<'_, R>,
) -> P<S> {
    use wps::CoreStmtNode as N;
    check_le(ar.node_count, ns.len())?;
    let mut b: V<S> = V::with_capacity(ar.node_count);
    let mut idx: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                idx <= ar.node_count,
                ar.node_count <= ns@.len(),
            decreases ar.node_count - idx
        )
    )]
    while idx < ar.node_count {
        let nd = ns[idx];
        let s = match nd {
            N::Nop => S::Nop,
            N::Leaf(ei) => eval_leaf(leaves, ei)?,
            N::Pair(l, r) => {
                let lhs = tk(&mut b, l)?;
                let rhs = tk(&mut b, r)?;
                S::Pair(bx(lhs), bx(rhs))
            }
            N::IfNz(cond, t, e) => {
                let tb = tk(&mut b, t)?;
                let eb = tk(&mut b, e)?;
                S::IfNz {
                    cond,
                    then_body: bx(tb),
                    else_body: bx(eb),
                }
            }
            N::ForLoop(count_slot, iter_slot, bd) => {
                let body = tk(&mut b, bd)?;
                S::ForLoop {
                    count_slot,
                    iter_slot,
                    body: bx(body),
                }
            }
        };
        b.push(s);
        idx += 1;
    }
    tk(&mut b, ar.root_idx)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn seq_sw_stmts(mut stmts: V<S>) -> S {
    let (nc, cc) = wps::ssa_arena_buf_lens(stmts.len());
    let mut ns = vec![wps::CoreStmtNode::Nop; nc];
    let mut ch = vec![0usize; cc];
    if stmts.len() > ch.len() {
        return S::Nop;
    }
    let ar =
        match wps::build_balanced_seq_arena_core(stmts.len(), ns.as_mut_slice(), ch.as_mut_slice())
        {
            Ok(ar) => ar,
            Err(_) => return S::Nop,
        };
    let mut leaves: LeafSource<'_, EmptyCalleeResolver> = LeafSource::Stmts(&mut stmts);
    match eval_arena(ns.as_slice(), ar, &mut leaves) {
        Ok(s) => s,
        Err(_) => S::Nop,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_var_name(name: &str, ln: U) -> P<String> {
    let raw = name.as_bytes();
    let (lo, hi) = npc::trim_ascii_bounds(raw, 0, raw.len());
    let t = str_slice(name, lo, hi, ln)?;
    match npc::validate_nssa_var_name(t.as_bytes()) {
        Ok(()) => Ok(t.to_string()),
        Err(_) => Err(ce(sar::E_SW_PARSE, ln)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_u64_imm(tok: &str, ln: U) -> P<u64> {
    match npc::parse_nssa_u64_imm(tok.as_bytes()) {
        Ok(v) => Ok(v),
        Err(_) => Err(ce(sar::E_SW_PARSE, ln)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn has_writable(e: &Ep) -> bool {
    !e.writable_const.is_empty() || !e.writable_tables.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn check_sw_write_compat(ar: U, arg_len: U, callee_ep: &Ep, caller_ep: &Ep, ln: U) -> P {
    match wps::verify_sw_callee_write_compat_core(
        ar,
        arg_len,
        has_writable(callee_ep),
        caller_ep.has_world_token,
        has_writable(caller_ep),
    ) {
        Ok(()) => Ok(()),
        Err(e) => Err(ce(e.error_code(), ln)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Default)]
struct CTab(
    V<ResolvedBuiltinCallee>,
    V<ResolvedSwCallee>,
    V<ResolvedSwImport>,
    M<String, U>,
    M<(String, String), U>,
    M<[u8; 32], U>,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CTab {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn new() -> Self {
        Self(V::new(), V::new(), V::new(), M::new(), M::new(), M::new())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn len(&self) -> U {
        self.0
            .len()
            .saturating_add(self.1.len())
            .saturating_add(self.2.len())
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn res<R: CalleeLookup>(
        &mut self,
        r: &R,
        ep: &Ep,
        kind: CallTargetKind,
        sel: &str,
        dst: U,
        args: V<U>,
        ln: U,
    ) -> P<S> {
        let i = self.len();
        match kind {
            CallTargetKind::Builtin => {
                let x = r.resolve_builtin(sel, args.len(), i)?;
                let h = x.raw_text_blake3.clone();
                let k = h.as_str().to_string();
                let callee_idx = intern(&mut self.3, &mut self.0, k, x, i);
                Ok(S::Call {
                    dst,
                    callee_idx,
                    callee_hash: h,
                    args,
                })
            }
            CallTargetKind::Sw => {
                let target = r.resolve_sw(sel, args.len(), i)?;
                let (callee_idx, callee_hash) = match target {
                    ResolvedSwTarget::V2Import(x) => {
                        check_sw_write_compat(x.arity, args.len(), &x.entry_pre, ep, ln)?;
                        let k = x.import_id_hex.to_bytes_32()?;
                        let h = x.import_id_hex.clone();
                        (intern(&mut self.5, &mut self.2, k, x, i), h)
                    }
                    ResolvedSwTarget::V1Callee(c) => {
                        check_sw_write_compat(c.arity, args.len(), &c.entry_pre, ep, ln)?;
                        let h = c.raw_text_blake3.clone();
                        let k = (c.ssa_blake3.as_str().to_string(), h.as_str().to_string());
                        (intern(&mut self.4, &mut self.1, k, c, i), h)
                    }
                };
                Ok(S::CallSW {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                })
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(src: &str, resolver: &R) -> P<Prog> {
    use {
        sar::{
            CoreNssaLineSpan as Ls, CoreParseFrame as Pf, CoreStmtEvent as E, CoreVarSlot as Vs,
        },
        smr::ParsedPreDirective as D,
    };
    let raw = src.as_bytes();
    let (nl, vn, en) = sar::nssa_parse_buf_lens(raw);
    let (nc, cc) = wps::ssa_arena_buf_lens(en);
    let mut ls = vec![Ls::empty(); nl];
    let mut pb = vec![D::HasWorldToken(true); nl];
    let mut vs = vec![Vs::empty(); vn];
    let mut fs = vec![Pf::empty(); sar::SSA_MAX_PARSE_FRAMES];
    let mut evs = vec![E::Nop; en];
    let mut ns = vec![wps::CoreStmtNode::Nop; nc];
    let mut ch = vec![0usize; cc];
    let mut bf = vec![wps::CoreStmtBuildFrame::empty(); wps::SSA_STMT_MAX_FRAMES];
    let (w, ar, sw) = match wps::parse_and_build_nssa_arena_core(
        raw,
        ls.as_mut_slice(),
        pb.as_mut_slice(),
        vs.as_mut_slice(),
        fs.as_mut_slice(),
        evs.as_mut_slice(),
        ns.as_mut_slice(),
        ch.as_mut_slice(),
        bf.as_mut_slice(),
    ) {
        Ok(res) => res,
        Err(e) => return Err(ce(e.error_code(), e.line_no)),
    };
    match nmc::check_whole_input_exhausted(w.last_line_idx(), w.line_count()) {
        Ok(()) => {}
        Err(_) => return Err(ce(sar::E_SW_TRAILING_SOURCE, 0)),
    }
    let pre_n = w.pre_count();
    check_le(pre_n, pb.len())?;
    let mut ep = Ep::default();
    let mut pi: U = 0;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(invariant pi <= pre_n, pre_n <= pb@.len(), decreases pre_n - pi)
    )]
    while pi < pre_n {
        match pb[pi] {
            D::ReadableConst(x, n) => ep.readable_const.push((x, n)),
            D::WritableConst(x, n) => ep.writable_const.push((x, n)),
            D::ReadableSlice(p, l, m) => ep.readable_slices.push((p, l, m)),
            D::WritableTable(ptr_arg, cap_arg, elem_stride, max_cap) => {
                ep.writable_tables.push(WritableTableExtent {
                    ptr_arg,
                    cap_arg,
                    elem_stride,
                    max_cap,
                })
            }
            D::ArgBounds(x, lo, hi) => ep.arg_bounds.push((x, lo, hi)),
            D::HasWorldToken(v) => ep.has_world_token = v,
        }
        pi += 1;
    }
    let mut ct = CTab::new();
    let body = {
        let mut leaves = LeafSource::Events {
            evs: evs.as_slice(),
            src,
            ep: &ep,
            resolver,
            ct: &mut ct,
        };
        eval_arena(ns.as_slice(), ar, &mut leaves)?
    };
    match wps::verify_ssa_final_header_with_witness_core(&sw, ct.len()) {
        Ok(()) => {}
        Err(e) => return Err(ce(e.error_code(), 0)),
    }
    let fn_name_str = str_slice(src, w.fn_name_lo(), w.fn_name_hi(), 0)?;
    let (arity, num_slots, frame_bytes, ret_slot) = w.header();
    let mut p = Prog {
        fn_name: fn_name_str.to_string(),
        arity,
        num_slots,
        frame_bytes,
        body,
        ret_slot,
        entry_pre: ep,
        callees: ct.0,
        sw_callees: ct.1,
        sw_imports: ct.2,
        ssa_blake3: Blake3Hex::from_digest_bytes(&[0u8; 32]),
        _def_init_checked: CheckedDefInit,
    };
    p.ssa_blake3 = compute_store_world_ssa_blake3(hi(&p))?;
    Ok(p)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_store_world_ssa(src: &str) -> P<Prog> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}
