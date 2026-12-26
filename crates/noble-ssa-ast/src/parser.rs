#![forbid(unsafe_code)]
use crate::{
    ast::{
        ByteOrder as BO, CallKind as CK, StoreWorldEntryPre as Ep, StoreWorldSsaProgram as Prog,
        StoreWorldStmt as S, *,
    },
    merkle::{compute_store_world_ssa_blake3, hi},
};
use alloc::{boxed::Box, collections::BTreeMap as M, format, string::String, vec, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::{
    nssa_merkle_core as nmc,
    tcb_parsers::{
        nssa_parser_core as npc, ssa_ast_recipe_core as sar, ssa_merkle_roles_core as smr,
    },
};
type P<T = ()> = Result<T, AstError>;
type V<T> = Vec<T>;
type U = usize;
const EP: &str = sar::E_SW_PARSE;
pub fn coded_err(code: &str, line_no: U, msg: impl fmt::Display) -> AstError {
    AstError::new(code, format!("line {line_no}: {msg}"))
}
fn ce(c: &str, ln: U) -> AstError {
    coded_err(c, ln, "")
}
fn pe() -> AstError {
    ce(EP, 0)
}
fn intern<K: Ord, T>(m: &mut M<K, U>, v: &mut V<T>, k: K, item: T, idx: U) -> U {
    *m.entry(k).or_insert_with(|| {
        v.push(item);
        idx
    })
}
fn bx(s: S) -> Box<S> {
    Box::new(s)
}
fn seq_f(f: U, s: &[S]) -> S {
    match s {
        [] => S::Nop,
        [x] => x.clone(),
        _ if f == 0 => s[1..]
            .iter()
            .fold(s[0].clone(), |a, x| S::Pair(bx(a), bx(x.clone()))),
        _ => {
            let m = s.len() / 2;
            S::Pair(bx(seq_f(f - 1, &s[..m])), bx(seq_f(f - 1, &s[m..])))
        }
    }
}
pub fn seq_sw_stmts(stmts: V<S>) -> S {
    seq_f(16, &stmts)
}
pub fn validate_var_name(name: &str, ln: U) -> P<String> {
    let t = name.trim();
    npc::validate_nssa_var_name(t.as_bytes())
        .map(|()| t.into())
        .map_err(|_| ce(EP, ln))
}
pub fn parse_u64_imm(tok: &str, ln: U) -> P<u64> {
    npc::parse_nssa_u64_imm(tok.as_bytes()).map_err(|_| ce(EP, ln))
}
enum Frm {
    Top(V<S>),
    IfT(U, V<S>),
    IfE(U, V<S>, V<S>),
    For(U, U, V<S>),
}
fn push_s(stk: &mut [Frm], s: S) -> P {
    match stk.last_mut().ok_or_else(pe)? {
        Frm::Top(v) | Frm::IfT(_, v) | Frm::IfE(_, _, v) | Frm::For(_, _, v) => v.push(s),
    }
    Ok(())
}
#[derive(Default)]
struct CTab {
    cs: V<ResolvedBuiltinCallee>,
    swc: V<ResolvedSwCallee>,
    swi: V<ResolvedSwImport>,
    cbh: M<String, U>,
    scbh: M<(String, String), U>,
    sibi: M<[u8; 32], U>,
}
impl CTab {
    fn len(&self) -> U {
        self.cs.len() + self.swc.len() + self.swi.len()
    }
    fn resolve<R: CalleeLookup>(
        &mut self,
        res: &R,
        ep: &Ep,
        k: CK,
        sel: &str,
        dst: U,
        args: V<U>,
        ln: U,
    ) -> P<S> {
        let m = |e: &Ep| !e.writable_const.is_empty() || !e.writable_tables.is_empty();
        let chk = |ar, p: &Ep| {
            smr::validate_call_sw_write_compat(ar, args.len(), m(p), ep.has_world_token, m(ep))
                .map_err(|e| ce(e.error_code(), ln))
        };
        let i = self.len();
        let s = self;
        match k {
            CK::Builtin => {
                let r = res.resolve_builtin(sel, args.len(), i)?;
                let callee_hash = r.raw_text_blake3.clone();
                let callee_idx = intern(&mut s.cbh, &mut s.cs, callee_hash.as_str().into(), r, i);
                Ok(S::Call {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                })
            }
            CK::StoreWorld => {
                let (callee_idx, callee_hash) = match res.resolve_sw(sel, args.len(), i)? {
                    ResolvedSwTarget::V2Import(x) => {
                        chk(x.arity, &x.entry_pre)?;
                        let (k, h) = (x.import_id_hex.to_bytes_32()?, x.import_id_hex.clone());
                        (intern(&mut s.sibi, &mut s.swi, k, x, i), h)
                    }
                    ResolvedSwTarget::V1Callee(c) => {
                        chk(c.arity, &c.entry_pre)?;
                        let k = (
                            c.ssa_blake3.as_str().into(),
                            c.raw_text_blake3.as_str().into(),
                        );
                        let h = c.raw_text_blake3.clone();
                        (intern(&mut s.scbh, &mut s.swc, k, c, i), h)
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
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(src: &str, resolver: &R) -> P<Prog> {
    use {
        sar::{
            CoreNssaLineSpan as Ls, CoreParseFrame as Pf, CoreStmtEvent as E, CoreVarSlot as Vs,
        },
        smr::ParsedPreDirective as D,
    };
    let raw = src.as_bytes();
    let (nl, vn, en) = sar::nssa_parse_buf_lens(raw);
    let (mut ls, mut pb, mut vs, mut fs, mut evs) = (
        vec![Ls::empty(); nl],
        vec![D::HasWorldToken(true); nl],
        vec![Vs::empty(); vn],
        vec![Pf::empty(); sar::SSA_MAX_PARSE_FRAMES],
        vec![E::Nop; en],
    );
    let w = sar::parse_nssa_program_core(raw, &mut ls, &mut pb, &mut vs, &mut fs, &mut evs)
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
    let (mut ct, mut stk, mut nd, mut dib) = (
        CTab::default(),
        vec![Frm::Top(vec![])],
        0,
        nmc::def_init_empty(),
    );
    let enter = |stk: &mut V<Frm>, d: &mut U, f: Frm| -> P {
        *d = nmc::check_enter_nesting_depth(*d).map_err(|_| ce(sar::E_SW_NESTING_TOO_DEEP, 0))?;
        stk.push(f);
        Ok(())
    };
    for &ev in &evs[..w.event_count()] {
        let leaf = match ev {
            E::Nop => continue,
            E::SetConst(dst, imm) => S::SetConst { dst, imm },
            E::Copy(dst, src) => S::Copy { dst, src },
            E::BinOp(op, dst, lhs, rhs) => S::BinOp { op, dst, lhs, rhs },
            E::Load(BO::BigEndian, rc, width, dst, base, idx) => S::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            },
            E::Load(BO::LittleEndian, rc, width, dst, base, idx) => S::Load {
                rc,
                width,
                dst,
                base,
                idx,
            },
            E::Store(BO::BigEndian, rc, width, base, idx, val) => S::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            },
            E::Store(BO::LittleEndian, rc, width, base, idx, val) => S::Store {
                rc,
                width,
                base,
                idx,
                val,
            },
            E::Call(sw, d, lo, hi, n, a, ln) => ct.resolve(
                resolver,
                &ep,
                if sw { CK::StoreWorld } else { CK::Builtin },
                &src[lo..hi],
                d,
                a[..n].to_vec(),
                ln,
            )?,
            E::BreakIf(cond_slot) => S::BreakIf { cond_slot },
            E::BeginIf(c) => {
                enter(&mut stk, &mut nd, Frm::IfT(c, vec![]))?;
                continue;
            }
            E::BeginElse => {
                let Some(Frm::IfT(c, st)) = stk.pop() else {
                    return Err(pe());
                };
                stk.push(Frm::IfE(c, st, vec![]));
                continue;
            }
            E::EndIf => {
                nd = nmc::exit_nesting_depth(nd);
                let (cond, tb, eb) = match stk.pop() {
                    Some(Frm::IfT(c, t)) => (c, seq_sw_stmts(t), S::Nop),
                    Some(Frm::IfE(c, t, e)) => (c, seq_sw_stmts(t), seq_sw_stmts(e)),
                    _ => return Err(pe()),
                };
                S::IfNz {
                    cond,
                    then_body: bx(tb),
                    else_body: bx(eb),
                }
            }
            E::BeginFor(c, i) => {
                enter(&mut stk, &mut nd, Frm::For(c, i, vec![]))?;
                continue;
            }
            E::EndFor => {
                nd = nmc::exit_nesting_depth(nd);
                dib = nmc::def_init_after_for_loop(dib, dib);
                let Some(Frm::For(count_slot, iter_slot, st)) = stk.pop() else {
                    return Err(pe());
                };
                S::ForLoop {
                    count_slot,
                    iter_slot,
                    body: bx(seq_sw_stmts(st)),
                }
            }
        };
        push_s(&mut stk, leaf)?;
    }
    nmc::check_stmt_after_ret(w.line_count() > 0, w.last_line_idx() < w.line_count())
        .map_err(|_| ce(sar::E_SW_UNREACHABLE_AFTER_RET, 0))?;
    let Some(Frm::Top(v)) = stk.pop().filter(|_| stk.is_empty()) else {
        return Err(pe());
    };
    let (arity, num_slots, frame_bytes, ret_slot) = w.header();
    let _hw = smr::verify_ssa_merkle_header(arity, num_slots, ret_slot, ct.len())
        .map_err(|e| ce(e.error_code(), 0))?;
    let mut p = Prog {
        fn_name: src[w.fn_name_lo()..w.fn_name_hi()].into(),
        arity,
        num_slots,
        frame_bytes,
        body: seq_sw_stmts(v),
        ret_slot,
        entry_pre: ep,
        callees: ct.cs,
        sw_callees: ct.swc,
        sw_imports: ct.swi,
        ssa_blake3: Blake3Hex::from_digest_bytes(&[0; 32]),
        _def_init_checked: CheckedDefInit,
    };
    p.ssa_blake3 = compute_store_world_ssa_blake3(hi(&p))?;
    Ok(p)
}
pub fn parse_store_world_ssa(src: &str) -> P<Prog> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}
