#![forbid(unsafe_code)]
use crate::{
    ast::{
        ByteOrder as BO, StoreWorldEntryPre as Ep, StoreWorldSsaProgram as Prog,
        StoreWorldStmt as S, *,
    },
    merkle::{compute_store_world_ssa_blake3, hi},
};
use alloc::{boxed::Box, collections::BTreeMap as M, format, string::String, vec, vec::Vec};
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
pub fn coded_err(c: &str, ln: U, msg: impl fmt::Display) -> AstError {
    AstError::new(c, format!("line {ln}: {msg}"))
}
fn ce(c: &str, ln: U) -> AstError {
    coded_err(c, ln, "")
}
fn intern<K: Ord, T>(m: &mut M<K, U>, v: &mut V<T>, k: K, x: T, i: U) -> U {
    *m.entry(k).or_insert_with(|| {
        v.push(x);
        i
    })
}
fn bx(s: S) -> Box<S> {
    Box::new(s)
}
fn tk(v: &mut [S], i: U) -> S {
    mem::replace(&mut v[i], S::Nop)
}
fn eval_arena(
    ns: &[wps::CoreStmtNode],
    ar: wps::CoreSsaBuiltArena,
    mut f: impl FnMut(U) -> P<S>,
) -> P<S> {
    use wps::CoreStmtNode as N;
    let mut b = V::with_capacity(ar.node_count);
    for &nd in &ns[..ar.node_count] {
        let s = match nd {
            N::Nop => S::Nop,
            N::Leaf(ei) => f(ei)?,
            N::Pair(l, r) => S::Pair(bx(tk(&mut b, l)), bx(tk(&mut b, r))),
            N::IfNz(cond, t, e) => S::IfNz {
                cond,
                then_body: bx(tk(&mut b, t)),
                else_body: bx(tk(&mut b, e)),
            },
            N::ForLoop(count_slot, iter_slot, bd) => S::ForLoop {
                count_slot,
                iter_slot,
                body: bx(tk(&mut b, bd)),
            },
        };
        b.push(s);
    }
    Ok(tk(&mut b, ar.root_idx))
}
pub fn seq_sw_stmts(mut stmts: V<S>) -> S {
    let (nc, cc) = wps::ssa_arena_buf_lens(stmts.len());
    let (mut ns, mut ch) = (vec![wps::CoreStmtNode::Nop; nc], vec![0; cc]);
    wps::build_balanced_seq_arena_core(stmts.len(), &mut ns, &mut ch)
        .ok()
        .and_then(|ar| eval_arena(&ns, ar, |i| Ok(tk(&mut stmts, i))).ok())
        .unwrap_or(S::Nop)
}
pub fn validate_var_name(name: &str, ln: U) -> P<String> {
    let t = name.trim();
    npc::validate_nssa_var_name(t.as_bytes())
        .map(|()| t.into())
        .map_err(|_| ce(sar::E_SW_PARSE, ln))
}
pub fn parse_u64_imm(tok: &str, ln: U) -> P<u64> {
    npc::parse_nssa_u64_imm(tok.as_bytes()).map_err(|_| ce(sar::E_SW_PARSE, ln))
}
#[derive(Default)]
struct CTab(
    V<ResolvedBuiltinCallee>,
    V<ResolvedSwCallee>,
    V<ResolvedSwImport>,
    M<String, U>,
    M<(String, String), U>,
    M<[u8; 32], U>,
);
impl CTab {
    fn len(&self) -> U {
        self.0.len() + self.1.len() + self.2.len()
    }
    fn res<R: CalleeLookup>(
        &mut self,
        r: &R,
        ep: &Ep,
        sw: bool,
        sel: &str,
        dst: U,
        args: V<U>,
        ln: U,
    ) -> P<S> {
        let m = |e: &Ep| !e.writable_const.is_empty() || !e.writable_tables.is_empty();
        let chk = |ar, p: &Ep| {
            wps::verify_sw_callee_write_compat_core(ar, args.len(), m(p), ep.has_world_token, m(ep))
                .map_err(|e| ce(e.error_code(), ln))
        };
        let (i, s) = (self.len(), self);
        let (callee_idx, callee_hash) = if !sw {
            let x = r.resolve_builtin(sel, args.len(), i)?;
            let h = x.raw_text_blake3.clone();
            (intern(&mut s.3, &mut s.0, h.as_str().into(), x, i), h)
        } else {
            match r.resolve_sw(sel, args.len(), i)? {
                ResolvedSwTarget::V2Import(x) => {
                    chk(x.arity, &x.entry_pre)?;
                    let (k, h) = (x.import_id_hex.to_bytes_32()?, x.import_id_hex.clone());
                    (intern(&mut s.5, &mut s.2, k, x, i), h)
                }
                ResolvedSwTarget::V1Callee(c) => {
                    chk(c.arity, &c.entry_pre)?;
                    let h = c.raw_text_blake3.clone();
                    let k = (c.ssa_blake3.as_str().into(), h.as_str().into());
                    (intern(&mut s.4, &mut s.1, k, c, i), h)
                }
            }
        };
        Ok(if sw {
            S::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            }
        } else {
            S::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            }
        })
    }
}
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
    let (mut ls, mut pb, mut vs, mut fs, mut evs, mut ns, mut ch, mut bf) = (
        vec![Ls::empty(); nl],
        vec![D::HasWorldToken(true); nl],
        vec![Vs::empty(); vn],
        vec![Pf::empty(); sar::SSA_MAX_PARSE_FRAMES],
        vec![E::Nop; en],
        vec![wps::CoreStmtNode::Nop; nc],
        vec![0; cc],
        vec![wps::CoreStmtBuildFrame::empty(); wps::SSA_STMT_MAX_FRAMES],
    );
    let (w, ar, sw) = wps::parse_and_build_nssa_arena_core(
        raw, &mut ls, &mut pb, &mut vs, &mut fs, &mut evs, &mut ns, &mut ch, &mut bf,
    )
    .map_err(|e| ce(e.error_code(), e.line_no))?;
    nmc::check_whole_input_exhausted(w.last_line_idx(), w.line_count())
        .map_err(|_| ce(sar::E_SW_TRAILING_SOURCE, 0))?;
    let mut ep = Ep::default();
    for &d in &pb[..w.pre_count()] {
        match d {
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
    }
    let mut ct = CTab::default();
    let body = eval_arena(&ns, ar, |ei| {
        Ok(match evs[ei] {
            E::SetConst(dst, imm) => S::SetConst { dst, imm },
            E::Copy(dst, src) => S::Copy { dst, src },
            E::BinOp(op, dst, lhs, rhs) => S::BinOp { op, dst, lhs, rhs },
            E::Load(b, rc, width, dst, base, idx) if b == BO::BigEndian => S::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            },
            E::Load(_, rc, width, dst, base, idx) => S::Load {
                rc,
                width,
                dst,
                base,
                idx,
            },
            E::Store(b, rc, width, base, idx, val) if b == BO::BigEndian => S::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            },
            E::Store(_, rc, width, base, idx, val) => S::Store {
                rc,
                width,
                base,
                idx,
                val,
            },
            E::Call(f, d, lo, hi, n, a, ln) => {
                ct.res(resolver, &ep, f, &src[lo..hi], d, a[..n].to_vec(), ln)?
            }
            E::BreakIf(cond_slot) => S::BreakIf { cond_slot },
            _ => S::Nop,
        })
    })?;
    wps::verify_ssa_final_header_with_witness_core(&sw, ct.len())
        .map_err(|e| ce(e.error_code(), 0))?;
    let (arity, num_slots, frame_bytes, ret_slot) = w.header();
    let mut p = Prog {
        fn_name: src[w.fn_name_lo()..w.fn_name_hi()].into(),
        arity,
        num_slots,
        frame_bytes,
        body,
        ret_slot,
        entry_pre: ep,
        callees: ct.0,
        sw_callees: ct.1,
        sw_imports: ct.2,
        ssa_blake3: Blake3Hex::from_digest_bytes(&[0; 32]),
        _def_init_checked: CheckedDefInit,
    };
    p.ssa_blake3 = compute_store_world_ssa_blake3(hi(&p))?;
    Ok(p)
}
pub fn parse_store_world_ssa(src: &str) -> P<Prog> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}
