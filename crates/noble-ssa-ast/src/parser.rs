#![forbid(unsafe_code)]
use crate::{
    ast::{
        ByteOrder as BO, CallKind as CK, StoreWorldEntryPre as Ep, StoreWorldSsaProgram as Prog,
        StoreWorldStmt as S, *,
    },
    merkle::{compute_store_world_ssa_blake3, StoreWorldHashInputs},
};
use alloc::{
    boxed::Box,
    collections::{BTreeMap as M, BTreeSet as Set},
    format,
    string::String,
    vec,
    vec::Vec,
};
use core::fmt;
use noble_pcc_elf_core::{
    nssa_merkle_core as nmc,
    tcb_parsers::{nssa_parser_core as npc, ssa_merkle_roles_core as smr},
};
type P<T = ()> = Result<T, AstError>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type U = usize;
const EP: &str = "E_SW_PARSE";
const ED: &str = "E_SW_NESTING_TOO_DEEP";
pub fn coded_err(code: &str, line_no: U, msg: impl fmt::Display) -> AstError {
    AstError::new(code, format!("line {line_no}: {msg}"))
}
fn ce(c: &str, ln: U) -> AstError {
    coded_err(c, ln, "")
}
fn pe(ln: U) -> AstError {
    ce(EP, ln)
}
fn sp<'s>(s: &'s str, pfx: &str) -> O<&'s str> {
    s.strip_prefix(pfx)
}
fn intern<K: Ord, T>(m: &mut M<K, U>, v: &mut V<T>, k: K, item: T, idx: U) -> U {
    *m.entry(k).or_insert_with(|| {
        v.push(item);
        idx
    })
}
fn seq_f(fuel: U, st: &[S]) -> S {
    match st {
        [] => S::Nop,
        [s] => s.clone(),
        _ if fuel == 0 => st[1..].iter().fold(st[0].clone(), |a, s| {
            S::Pair(Box::new(a), Box::new(s.clone()))
        }),
        _ => {
            let m = st.len() / 2;
            S::Pair(
                Box::new(seq_f(fuel - 1, &st[..m])),
                Box::new(seq_f(fuel - 1, &st[m..])),
            )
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
        .map_err(|_| pe(ln))
}
pub fn parse_u64_imm(tok: &str, ln: U) -> P<u64> {
    npc::parse_nssa_u64_imm(tok.as_bytes()).map_err(|_| pe(ln))
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum BM {
    Top,
    If,
    Closed,
}
#[derive(PartialEq, Eq)]
enum BC {
    Brace,
    Else,
    ElseIf(String, U),
}
#[derive(Clone, Copy)]
enum MK<'a> {
    Load(&'a str),
    Store,
}
#[derive(Default)]
struct Tables {
    ep: Ep,
    sl: M<String, U>,
    def: Set<String>,
    cs: V<ResolvedBuiltinCallee>,
    swc: V<ResolvedSwCallee>,
    swi: V<ResolvedSwImport>,
    cbh: M<String, U>,
    scbh: M<(String, String), U>,
    sibi: M<[u8; 32], U>,
}
struct SwParser<'a, R: CalleeLookup> {
    ls: V<(U, String)>,
    p: U,
    res: &'a R,
    t: Tables,
    dib: nmc::NssaDefInitBitset,
    nd: U,
    ld: U,
    ns: U,
}
impl<'a, R: CalleeLookup> SwParser<'a, R> {
    fn new(src: &str, res: &'a R) -> Self {
        let ls = src
            .lines()
            .enumerate()
            .filter_map(|(i, raw)| {
                let c = raw[..npc::strip_comment_end(raw.as_bytes())].trim();
                (!c.is_empty()).then(|| (i + 1, c.into()))
            })
            .collect();
        Self {
            ls,
            p: 0,
            res,
            t: Tables::default(),
            dib: nmc::def_init_empty(),
            nd: 0,
            ld: 0,
            ns: 4,
        }
    }
    fn next_ci(&self) -> U {
        self.t.cs.len() + self.t.swc.len() + self.t.swi.len()
    }
    fn tmp(&mut self) -> U {
        let s = self.ns;
        self.ns += 1;
        s
    }
    fn chk_sw(&self, exp: U, got: U, pre: &Ep, ln: U) -> P {
        let m = |e: &Ep| !e.writable_const.is_empty() || !e.writable_tables.is_empty();
        smr::validate_call_sw_write_compat(
            exp,
            got,
            m(pre),
            self.t.ep.has_world_token,
            m(&self.t.ep),
        )
        .map_err(|e| ce(e.error_code(), ln))
    }
    fn op(&mut self, tok: &str, ln: U, st: &mut V<S>) -> P<U> {
        let t = tok.trim();
        if t.starts_with('%') {
            return self.lkv(t, ln);
        }
        let (imm, dst) = (parse_u64_imm(t, ln)?, self.tmp());
        st.push(S::SetConst { dst, imm });
        Ok(dst)
    }
    fn stmt(&mut self, line: &str, ln: U, st: &mut V<S>) -> P<S> {
        if let Some(r) = sp(line, "for ") {
            self.for_s(r, ln, st)
        } else if let Some(r) = sp(line, "if ") {
            self.if_s(r, ln, st)
        } else if let Some(a) = sp(line, "break_if ") {
            ensure!(self.ld != 0, ce("E_SW_BREAK_OUTSIDE_LOOP", ln));
            Ok(S::BreakIf {
                cond_slot: self.op(a, ln, st)?,
            })
        } else if line.starts_with("buf.store") {
            self.mem(MK::Store, line, ln, st)
        } else {
            self.asgn(line, ln, st)
        }
    }
    fn asgn(&mut self, line: &str, ln: U, st: &mut V<S>) -> P<S> {
        let a = smr::parse_asgn_rhs_split(line.as_bytes()).map_err(|_| pe(ln))?;
        let (lhs, rhs) = (&line[a.lhs_lo..a.lhs_hi], &line[a.rhs_lo..a.rhs_hi]);
        match a.rhs_kind {
            smr::ASGN_RHS_CALL_SW => self.call(CK::StoreWorld, lhs, rhs, ln, st),
            smr::ASGN_RHS_CALL => self.call(CK::Builtin, lhs, rhs, ln, st),
            smr::ASGN_RHS_LOAD => self.mem(MK::Load(lhs), rhs, ln, st),
            smr::ASGN_RHS_BINOP => {
                let b = smr::parse_binop_stmt_spans(rhs.as_bytes()).map_err(|_| pe(ln))?;
                let (l, r) = (
                    self.op(&rhs[b.lhs_lo..b.lhs_hi], ln, st)?,
                    self.op(&rhs[b.rhs_lo..b.rhs_hi], ln, st)?,
                );
                Ok(S::BinOp {
                    op: b.op,
                    dst: self.def_v(lhs, ln)?,
                    lhs: l,
                    rhs: r,
                })
            }
            smr::ASGN_RHS_COPY => Ok(S::Copy {
                src: self.lkv(rhs, ln)?,
                dst: self.def_v(lhs, ln)?,
            }),
            _ => Ok(S::SetConst {
                imm: parse_u64_imm(rhs, ln)?,
                dst: self.def_v(lhs, ln)?,
            }),
        }
    }
    fn if_s(&mut self, rest: &str, ln: U, outer: &mut V<S>) -> P<S> {
        let (lo, hi) = smr::parse_if_cond_span(rest.as_bytes()).map_err(|_| pe(ln))?;
        let cond = self.op(&rest[lo..hi], ln, outer)?;
        self.nested(ln, |p| {
            let ((pdef, pbits), (tst, _, cl)) = ((p.t.def.clone(), p.dib), p.blk(BM::If)?);
            let (tdef, tbits) = (p.t.def.clone(), p.dib);
            (p.t.def, p.dib) = (pdef, pbits);
            let else_body = match match cl {
                BC::Brace => None,
                BC::Else => Some(p.blk(BM::Closed)?.0),
                BC::ElseIf(r, eln) => {
                    let mut v = vec![];
                    let n = p.if_s(&r, eln, &mut v)?;
                    v.push(n);
                    Some(v)
                }
            } {
                None => S::Nop,
                Some(es) => {
                    p.t.def = tdef.intersection(&p.t.def).cloned().collect();
                    seq_sw_stmts(es)
                }
            };
            p.dib =
                smr::verify_ssa_bitset_branch_join(tbits, p.dib, p.nd).map_err(|_| ce(ED, ln))?;
            Ok(S::IfNz {
                cond,
                then_body: Box::new(seq_sw_stmts(tst)),
                else_body: Box::new(else_body),
            })
        })
    }
    fn for_s(&mut self, rest: &str, ln: U, outer: &mut V<S>) -> P<S> {
        let fh = smr::parse_for_header_spans(rest.as_bytes()).map_err(|_| pe(ln))?;
        let count_slot = self.op(&rest[fh.count_lo..fh.count_hi], ln, outer)?;
        let (pdef, pbits) = (self.t.def.clone(), self.dib);
        let iter_slot = self.def_v(&rest[fh.iter_lo..fh.iter_hi], ln)?;
        if iter_slot == count_slot {
            (self.t.def, self.dib) = (pdef, pbits);
            return Err(pe(ln));
        }
        let (bst, _, _) = self.nested(ln, |p| {
            p.ld += 1;
            let r = p.blk(BM::Closed);
            p.ld -= 1;
            r
        })?;
        let obits = self.dib;
        self.t.def = pdef;
        self.dib = nmc::def_init_after_for_loop(pbits, obits);
        self.dib =
            smr::verify_ssa_bitset_branch_join(obits, self.dib, self.nd).map_err(|_| ce(ED, ln))?;
        Ok(S::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(seq_sw_stmts(bst)),
        })
    }
    fn def_v(&mut self, name: &str, ln: U) -> P<U> {
        let k = validate_var_name(name, ln)?;
        let s = *self.t.sl.entry(k.clone()).or_insert_with(|| {
            let v = self.ns;
            self.ns += 1;
            v
        });
        self.dib = smr::verify_ssa_bitset_define(self.dib, s).map_err(|_| pe(ln))?;
        self.t.def.insert(k);
        Ok(s)
    }
    fn lkv(&self, name: &str, ln: U) -> P<U> {
        let (k, un) = (validate_var_name(name, ln)?, || ce("E_SW_UNINIT_VAR", ln));
        let s = self
            .t
            .def
            .contains(&k)
            .then(|| self.t.sl.get(&k).copied())
            .flatten()
            .ok_or_else(un)?;
        smr::verify_ssa_bitset_read(self.dib, s).map_err(|_| un())?;
        Ok(s)
    }
    fn pre(&mut self, rest: &str, ln: U) -> P {
        use smr::ParsedPreDirective::*;
        let ep = &mut self.t.ep;
        match smr::parse_pre_directive(rest.as_bytes()).map_err(|_| pe(ln))? {
            ReadableConst(x, n) => ep.readable_const.push((x, n)),
            WritableConst(x, n) => ep.writable_const.push((x, n)),
            ReadableSlice(p, l, m) => ep.readable_slices.push((p, l, m)),
            WritableTable(p, c, s, m) => ep.writable_tables.push(WritableTableExtent {
                ptr_arg: p,
                cap_arg: c,
                elem_stride: s,
                max_cap: m,
            }),
            ArgBounds(x, lo, hi) => ep.arg_bounds.push((x, lo, hi)),
            HasWorldToken(v) => ep.has_world_token = v,
        }
        Ok(())
    }
    fn fn_hdr(&mut self) -> P<(String, U)> {
        let (ln, hdr) = self
            .ls
            .get(self.p)
            .cloned()
            .ok_or_else(|| AstError::new(EP, "empty"))?;
        self.p += 1;
        let h = smr::parse_fn_header_full(hdr.as_bytes()).map_err(|e| ce(e.error_code(), ln))?;
        let raw_fn = &hdr[h.name_lo..h.name_hi];
        npc::check_nssa_ident_and_nesting_depth(
            raw_fn.as_bytes(),
            self.nd,
            hdr[h.trail_lo..h.trail_hi].as_bytes(),
        )
        .map_err(|e| ce(smr::map_nssa_parser_error_code(e), ln))?;
        for i in 0..h.arity {
            let vn = validate_var_name(&hdr[h.param_name_los[i]..h.param_name_his[i]], ln)?;
            ensure!(self.t.sl.insert(vn.clone(), i).is_none(), pe(ln));
            self.t.def.insert(vn);
        }
        npc::check_nssa_block_param_bounds(h.arity, self.nd).map_err(|_| pe(ln))?;
        self.dib = nmc::def_init_from_arity(h.arity).map_err(|_| pe(ln))?;
        Ok((raw_fn.into(), h.arity))
    }
    fn prog(mut self) -> P<Prog> {
        while let Some((ln, line)) = self.ls.get(self.p).cloned() {
            if let Some(r) = sp(&line, "@pre ") {
                self.pre(r.trim(), ln)?;
                self.p += 1;
            } else {
                ensure!(line != "@pre", pe(ln));
                break;
            }
        }
        let ((fn_name, arity), (st, ret_opt, _)) = (self.fn_hdr()?, self.blk(BM::Top)?);
        if nmc::check_whole_input_exhausted(self.p, self.ls.len()).is_err() {
            return Err(ce(
                "E_SW_TRAILING_SOURCE",
                self.ls.get(self.p).map_or(0, |x| x.0),
            ));
        }
        let (ret_slot, num_slots) = (
            ret_opt.ok_or_else(|| AstError::new(EP, "ret"))?,
            self.ns.max(4),
        );
        let hdr_w = smr::verify_ssa_merkle_header(arity, num_slots, ret_slot, self.next_ci())
            .map_err(|e| AstError::new(e.error_code(), "hdr"))?;
        let (frame_bytes, body) = (hdr_w.frame_bytes() as U, seq_sw_stmts(st));
        smr::validate_nesting_and_stmt_budget(self.nd, body.stmt_count(), smr::SSA_MAX_STMT_BUDGET)
            .map_err(|e| AstError::new(e.error_code(), "budget"))?;
        let ssa_blake3 = compute_store_world_ssa_blake3(StoreWorldHashInputs {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body: &body,
            entry_pre: &self.t.ep,
            callees: &self.t.cs,
            sw_callees: &self.t.swc,
            sw_imports: &self.t.swi,
        })?;
        Ok(Prog {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            body,
            ret_slot,
            entry_pre: self.t.ep,
            callees: self.t.cs,
            sw_callees: self.t.swc,
            sw_imports: self.t.swi,
            ssa_blake3,
            _def_init_checked: CheckedDefInit,
        })
    }
    fn blk(&mut self, mode: BM) -> P<(V<S>, O<U>, BC)> {
        let (top, mut st, mut ret) = (mode == BM::Top, vec![], None);
        while self.p < self.ls.len() {
            let (ln, line) = self.ls[self.p].clone();
            self.p += 1;
            if line.starts_with('}') {
                let a = smr::classify_close_brace_line(line.as_bytes(), top, mode == BM::If)
                    .map_err(|e| ce(e.error_code(), ln))?;
                return Ok((
                    st,
                    ret,
                    match a.kind {
                        smr::CLOSE_BRACE_PLAIN => BC::Brace,
                        smr::CLOSE_BRACE_ELSE => BC::Else,
                        _ => BC::ElseIf(line[a.cond_lo..a.cond_hi].into(), ln),
                    },
                ));
            }
            if nmc::check_stmt_after_ret(top, ret.is_some()).is_err() {
                return Err(ce("E_SW_UNREACHABLE_AFTER_RET", ln));
            }
            if let Some(a) = sp(&line, "ret ") {
                ensure!(top, pe(ln));
                ret = Some(self.op(a, ln, &mut st)?);
                continue;
            }
            let s = self.stmt(&line, ln, &mut st)?;
            st.push(s);
        }
        Err(AstError::new(EP, "EOF"))
    }
    fn call(&mut self, k: CK, lhs: &str, expr: &str, ln: U, st: &mut V<S>) -> P<S> {
        use CK::*;
        let is_sw = matches!(k, StoreWorld);
        let cs = smr::parse_call_stmt_full(expr.as_bytes(), is_sw).map_err(|e| {
            if matches!(e, smr::SsaMerkleRolesCoreError::MissingCallHashBinding) {
                ce(
                    if is_sw {
                        "E_SW_CALLEE_UNKNOWN_HASH"
                    } else {
                        "E_CALL_UNKNOWN_HASH"
                    },
                    ln,
                )
            } else {
                ce(e.error_code(), ln)
            }
        })?;
        let sel = &expr[cs.sel_lo..cs.sel_hi];
        let mut args = V::with_capacity(cs.arg_count);
        for i in 0..cs.arg_count {
            args.push(self.op(&expr[cs.arg_los[i]..cs.arg_his[i]], ln, st)?);
        }
        let idx = self.next_ci();
        let (callee_idx, callee_hash) = match k {
            Builtin => {
                let r = self.res.resolve_builtin(sel, args.len(), idx)?;
                let h = r.raw_text_blake3.clone();
                (
                    intern(&mut self.t.cbh, &mut self.t.cs, h.as_str().into(), r, idx),
                    h,
                )
            }
            StoreWorld => match self.res.resolve_sw(sel, args.len(), idx)? {
                ResolvedSwTarget::V2Import(i) => {
                    self.chk_sw(i.arity, args.len(), &i.entry_pre, ln)?;
                    let (key, h) = (i.import_id_hex.to_bytes_32()?, i.import_id_hex.clone());
                    (intern(&mut self.t.sibi, &mut self.t.swi, key, i, idx), h)
                }
                ResolvedSwTarget::V1Callee(c) => {
                    self.chk_sw(c.arity, args.len(), &c.entry_pre, ln)?;
                    let (key, h) = (
                        (
                            c.ssa_blake3.as_str().into(),
                            c.raw_text_blake3.as_str().into(),
                        ),
                        c.raw_text_blake3.clone(),
                    );
                    (intern(&mut self.t.scbh, &mut self.t.swc, key, c, idx), h)
                }
            },
        };
        let dst = self.def_v(lhs, ln)?;
        Ok(match k {
            Builtin => S::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            },
            StoreWorld => S::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            },
        })
    }
    fn mem(&mut self, acc: MK<'_>, line: &str, ln: U, st: &mut V<S>) -> P<S> {
        let m = smr::parse_mem_access_full(line.as_bytes(), matches!(acc, MK::Store))
            .map_err(|_| pe(ln))?;
        let (base, idx) = (
            self.op(&line[m.op0_lo..m.op0_hi], ln, st)?,
            self.op(&line[m.op1_lo..m.op1_hi], ln, st)?,
        );
        let rc = m.region;
        match acc {
            MK::Load(lhs) => {
                let (width, dst) = (
                    LoadWidth::from_tag(m.width_tag).map_err(|_| pe(ln))?,
                    self.def_v(lhs, ln)?,
                );
                Ok(match m.byte_order {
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
                })
            }
            MK::Store => {
                let (width, val) = (
                    StoreWidth::from_tag(m.width_tag).map_err(|_| pe(ln))?,
                    self.op(&line[m.op2_lo..m.op2_hi], ln, st)?,
                );
                Ok(match m.byte_order {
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
                })
            }
        }
    }
    fn nested<T>(&mut self, ln: U, f: impl FnOnce(&mut Self) -> P<T>) -> P<T> {
        self.nd = nmc::check_enter_nesting_depth(self.nd).map_err(|_| ce(ED, ln))?;
        let r = f(self);
        self.nd = nmc::exit_nesting_depth(self.nd);
        r
    }
}
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(src: &str, resolver: &R) -> P<Prog> {
    smr::validate_nssa_source_full(src.as_bytes())
        .map_err(|e| AstError::new(e.error_code(), format!("{e:?}")))?;
    SwParser::new(src, resolver).prog()
}
pub fn parse_store_world_ssa(src: &str) -> P<Prog> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}
