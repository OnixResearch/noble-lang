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
    nssa_merkle_core as nmc, ssa_definit_core as sdc,
    tcb_parsers::nssa_parser_core::{self as npc, NssaParserCoreError as PE},
};
type P<T = ()> = Result<T, AstError>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type U = usize;
const EP: &str = "E_SW_PARSE";
const ET: &str = "E_SW_TRAILING_SOURCE";
const ED: &str = "E_SW_NESTING_TOO_DEEP";
const EU: &str = "E_SW_UNREACHABLE_AFTER_RET";
const EA: &str = "E_SW_CALLEE_ARITY_MISMATCH";
macro_rules! ae {
    ($c:expr, $m:expr) => {
        AstError::new($c, $m)
    };
}
pub fn coded_err(code: &str, line_no: U, msg: impl fmt::Display) -> AstError {
    ae!(code, format!("line {line_no}: {msg}"))
}
fn ce(c: &str, ln: U) -> AstError {
    ae!(c, format!("L{ln}"))
}
fn pe(ln: U) -> AstError {
    ce(EP, ln)
}
fn de(ln: U) -> AstError {
    ce(ED, ln)
}
macro_rules! rc {
    ($c:expr, $ln:expr) => {
        ensure!($c, pe($ln))
    };
    ($c:expr, $k:expr, $ln:expr) => {
        ensure!($c, ce($k, $ln))
    };
}
macro_rules! ok {
    ($v:expr, $ln:expr) => {
        $v.ok_or_else(|| pe($ln))
    };
}
fn sp<'s>(s: &'s str, pfx: &str) -> O<&'s str> {
    s.strip_prefix(pfx)
}
fn strip_mo<'s>(s: &'s str, pfx: &str) -> O<(BO, &'s str)> {
    let r = sp(s, pfx)?;
    sp(r, "_be.")
        .map(|x| (BO::BigEndian, x))
        .or_else(|| sp(r, ".").map(|x| (BO::LittleEndian, x)))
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
fn arg_i(tok: &str, ln: U) -> P<U> {
    let s = tok.trim().replace('_', "");
    rc!(!s.starts_with(['-', '+']), ln);
    ok!(
        U::try_from(parse_u64_imm(&s, ln)?).ok().filter(|&v| v < 4),
        ln
    )
}
fn lt62(v: u64, ln: U) -> P {
    rc!(v < (1u64 << 62), ln);
    Ok(())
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
struct SwParser<'a, R: CalleeLookup> {
    ls: V<(U, String)>,
    p: U,
    res: &'a R,
    ep: Ep,
    sl: M<String, U>,
    def: Set<String>,
    dib: nmc::NssaDefInitBitset,
    nd: U,
    ld: U,
    ns: U,
    cs: V<ResolvedBuiltinCallee>,
    swc: V<ResolvedSwCallee>,
    swi: V<ResolvedSwImport>,
    cbh: M<String, U>,
    scbh: M<(String, String), U>,
    sibi: M<[u8; 32], U>,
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
            ep: Ep::default(),
            sl: M::new(),
            def: Set::new(),
            dib: nmc::def_init_empty(),
            nd: 0,
            ld: 0,
            ns: 4,
            cs: vec![],
            swc: vec![],
            swi: vec![],
            cbh: M::new(),
            scbh: M::new(),
            sibi: M::new(),
        }
    }
    fn next_ci(&self) -> U {
        self.cs.len() + self.swc.len() + self.swi.len()
    }
    fn tmp(&mut self) -> U {
        let s = self.ns;
        self.ns += 1;
        s
    }
    fn chk_sw(&self, exp: U, got: U, pre: &Ep, ln: U) -> P {
        rc!(exp == got, EA, ln);
        let m = |e: &Ep| !e.writable_const.is_empty() || !e.writable_tables.is_empty();
        rc!(
            !m(pre) || (self.ep.has_world_token && m(&self.ep)),
            "E_SW_WRITABLE_EXTENT_ESCAPE",
            ln
        );
        Ok(())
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
        let p = self;
        if let Some(r) = sp(line, "for ") {
            p.for_s(r, ln, st)
        } else if let Some(r) = sp(line, "if ") {
            p.if_s(r, ln, st)
        } else if let Some(a) = sp(line, "break_if ") {
            rc!(p.ld != 0, "E_SW_BREAK_OUTSIDE_LOOP", ln);
            Ok(S::BreakIf {
                cond_slot: p.op(a, ln, st)?,
            })
        } else if let Some((o, r)) = strip_mo(line, "buf.store") {
            p.mem(MK::Store, o, r, ln, st)
        } else {
            p.asgn(line, ln, st)
        }
    }
    fn asgn(&mut self, line: &str, ln: U, st: &mut V<S>) -> P<S> {
        let p = self;
        let (l, r) = ok!(
            sp(line, "let mut ")
                .or_else(|| sp(line, "set "))
                .unwrap_or(line)
                .split_once('='),
            ln
        )?;
        let (lhs, rhs) = (l.trim(), r.trim());
        if let Some((k, r)) = sp(rhs, "call_sw ")
            .map(|r| (CK::StoreWorld, r))
            .or_else(|| sp(rhs, "call ").map(|r| (CK::Builtin, r)))
        {
            return p.call(k, lhs, r.trim(), ln, st);
        }
        if let Some((o, r)) = strip_mo(rhs, "buf.load") {
            return p.mem(MK::Load(lhs), o, r, ln, st);
        }
        if let Some(r) = sp(rhs, "i64.") {
            return p.binop(lhs, r, ln, st);
        }
        if let Some(s) = sp(rhs, "copy ").or_else(|| rhs.starts_with('%').then_some(rhs)) {
            return Ok(S::Copy {
                src: p.lkv(s.trim(), ln)?,
                dst: p.def_v(lhs, ln)?,
            });
        }
        Ok(S::SetConst {
            imm: parse_u64_imm(sp(rhs, "const ").map_or(rhs, str::trim), ln)?,
            dst: p.def_v(lhs, ln)?,
        })
    }
    fn if_s(&mut self, rest: &str, ln: U, outer: &mut V<S>) -> P<S> {
        let cond = self.op(ok!(rest.strip_suffix('{'), ln)?.trim(), ln, outer)?;
        self.nested(ln, |p| {
            let ((pdef, pbits), (tst, _, cl)) = ((p.def.clone(), p.dib), p.blk(BM::If)?);
            let (tdef, tbits) = (p.def.clone(), p.dib);
            (p.def, p.dib) = (pdef, pbits);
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
                    p.def = tdef.intersection(&p.def).cloned().collect();
                    seq_sw_stmts(es)
                }
            };
            p.join_di(tbits, ln)?;
            Ok(S::IfNz {
                cond,
                then_body: Box::new(seq_sw_stmts(tst)),
                else_body: Box::new(else_body),
            })
        })
    }
    fn for_s(&mut self, rest: &str, ln: U, outer: &mut V<S>) -> P<S> {
        let p = self;
        let (ir, rr) = ok!(
            ok!(rest.strip_suffix('{'), ln)?.trim().split_once(" in "),
            ln
        )?;
        let count_slot = p.op(ok!(sp(rr.trim(), "0.."), ln)?.trim(), ln, outer)?;
        let (pdef, pbits) = (p.def.clone(), p.dib);
        let iter_slot = p.def_v(ir.trim(), ln)?;
        if iter_slot == count_slot {
            (p.def, p.dib) = (pdef, pbits);
            return Err(pe(ln));
        }
        let (bst, _, _) = p.nested(ln, |p| {
            p.ld += 1;
            let r = p.blk(BM::Closed);
            p.ld -= 1;
            r
        })?;
        let obits = p.dib;
        (p.def, p.dib) = (pdef, pbits);
        p.join_di(obits, ln)?;
        Ok(S::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(seq_sw_stmts(bst)),
        })
    }
    fn join_di(&mut self, a: nmc::NssaDefInitBitset, ln: U) -> P {
        let (d, mut out, p) = (
            u8::try_from(self.nd).map_err(|_| de(ln))?,
            nmc::def_init_empty(),
            self,
        );
        for w in 0..nmc::NSSA_DEF_INIT_WORDS {
            out.words[w] = sdc::verify_ssa_branch_definit_join(
                a.words[w],
                p.dib.words[w],
                d,
                sdc::MAX_SSA_NESTING_DEPTH,
            )
            .map_err(|_| de(ln))?
            .joined_mask();
        }
        p.dib = out;
        Ok(())
    }
    fn def_v(&mut self, name: &str, ln: U) -> P<U> {
        let (p, k) = (self, validate_var_name(name, ln)?);
        let s = *p.sl.entry(k.clone()).or_insert_with(|| {
            let v = p.ns;
            p.ns += 1;
            v
        });
        if s < nmc::NSSA_MAX_SLOTS {
            let (w, b) = (s / 64, (s % 64) as u8);
            p.dib.words[w] =
                sdc::verify_ssa_definit_step(p.dib.words[w], 0, b).map_err(|_| pe(ln))?;
        }
        p.def.insert(k);
        Ok(s)
    }
    fn lkv(&self, name: &str, ln: U) -> P<U> {
        let (p, k, un) = (self, validate_var_name(name, ln)?, || {
            ce("E_SW_UNINIT_VAR", ln)
        });
        let s = p
            .def
            .contains(&k)
            .then(|| p.sl.get(&k).copied())
            .flatten()
            .ok_or_else(un)?;
        if s < nmc::NSSA_MAX_SLOTS {
            let (w, b) = (s / 64, (s % 64) as u8);
            sdc::verify_ssa_definit_step(p.dib.words[w], 1u64 << u64::from(b), b)
                .map_err(|_| un())?;
        }
        Ok(s)
    }
    fn pre(&mut self, rest: &str, ln: U) -> P {
        let t: V<&str> = rest.split_whitespace().collect();
        let &k = ok!(t.first(), ln)?;
        let (req, a, im, ep) = (
            |n| {
                rc!(t.len() == n, ln);
                Ok(())
            },
            |i: U| arg_i(t[i], ln),
            |i: U| parse_u64_imm(t[i], ln),
            &mut self.ep,
        );
        match k {
            "readable_const" | "writable_const" => {
                req(3)?;
                let (x, n) = (a(1)?, im(2)?);
                lt62(n, ln)?;
                (if k == "readable_const" {
                    &mut ep.readable_const
                } else {
                    &mut ep.writable_const
                })
                .push((x, n));
            }
            "readable_slice" => {
                req(4)?;
                let (p, l, m) = (a(1)?, a(2)?, im(3)?);
                lt62(m, ln)?;
                ep.readable_slices.push((p, l, m));
            }
            "writable_table" => {
                req(5)?;
                let ext = WritableTableExtent {
                    ptr_arg: a(1)?,
                    cap_arg: a(2)?,
                    elem_stride: im(3)?,
                    max_cap: im(4)?,
                };
                ext.stride_shift()?;
                ep.writable_tables.push(ext);
            }
            "arg_bounds" | "arg_bound" => {
                req(4)?;
                let (x, lo, hi) = (a(1)?, im(2)?, im(3)?);
                rc!(lo <= hi, ln);
                ep.arg_bounds.push((x, lo, hi));
            }
            "has_world_token" => {
                req(2)?;
                ep.has_world_token = t[1].parse().map_err(|_| pe(ln))?;
            }
            _ => return Err(pe(ln)),
        }
        Ok(())
    }
    fn fn_hdr(&mut self) -> P<(String, U)> {
        let p = self;
        let (ln, hdr) = p.ls.get(p.p).cloned().ok_or_else(|| ae!(EP, "empty"))?;
        p.p += 1;
        let rest = ok!(sp(&hdr, "fn "), ln)?;
        let (op, cl) = ok!(
            rest.find('(').zip(rest.find(')')).filter(|(o, c)| c >= o),
            ln
        )?;
        let (raw_fn, (rt, tr)) = (
            rest[..op].trim(),
            ok!(rest[cl + 1..].trim().split_once('{'), ln)?,
        );
        npc::check_nssa_ident_and_nesting_depth(raw_fn.as_bytes(), p.nd, tr.as_bytes()).map_err(
            |e| match e {
                PE::NestingDepthExceeded => de(ln),
                _ => pe(ln),
            },
        )?;
        rc!(sp(rt.trim(), "->").map(str::trim) == Some("i64"), ln);
        let ps = rest[op + 1..cl].trim();
        rc!(!ps.is_empty(), ln);
        let (mut ar, mut ib) = (0usize, [false; 4]);
        for (i, raw) in ps.split(',').enumerate() {
            rc!(i < 4, ln);
            ar = i + 1;
            let q = raw.trim();
            let (buf, nm) = if let Some(n) = sp(q, "buf.u8 ").or_else(|| sp(q, "buf ")) {
                (true, n.trim())
            } else if let Some((v, _)) = q.split_once(':').filter(|(_, t)| t.trim() == "i64") {
                (false, v.trim())
            } else {
                return Err(pe(ln));
            };
            ib[i] = buf;
            let vn = validate_var_name(nm, ln)?;
            rc!(p.sl.insert(vn.clone(), i).is_none(), ln);
            p.def.insert(vn);
        }
        sdc::verify_ssa_buffers_first_abi(&ib[..ar])
            .map_err(|_| ce("E_ABI_INTERLEAVED_PARAMS", ln))?;
        npc::check_nssa_block_param_bounds(ar, p.nd).map_err(|_| pe(ln))?;
        p.dib = nmc::def_init_from_arity(ar).map_err(|_| pe(ln))?;
        Ok((raw_fn.into(), ar))
    }
    fn prog(mut self) -> P<Prog> {
        let p = &mut self;
        while let Some((ln, line)) = p.ls.get(p.p).cloned() {
            if let Some(r) = sp(&line, "@pre ") {
                p.pre(r.trim(), ln)?;
                p.p += 1;
            } else {
                rc!(line != "@pre", ln);
                break;
            }
        }
        let ((fn_name, arity), (st, ret_opt, _)) = (p.fn_hdr()?, p.blk(BM::Top)?);
        if nmc::check_whole_input_exhausted(p.p, p.ls.len()).is_err() {
            return Err(ce(ET, p.ls.get(p.p).map_or(0, |x| x.0)));
        }
        let (ret_slot, num_slots) = (ret_opt.ok_or_else(|| ae!(EP, "ret"))?, p.ns.max(4));
        ensure!(num_slots <= MAX_SW_SLOTS, ae!(EP, "slots"));
        let (frame_bytes, body) = (
            num_slots
                .checked_mul(8)
                .map(|b| b.div_ceil(16).saturating_mul(16))
                .ok_or_else(|| ae!(EP, "frame"))?,
            seq_sw_stmts(st),
        );
        let ssa_blake3 = compute_store_world_ssa_blake3(StoreWorldHashInputs {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body: &body,
            entry_pre: &p.ep,
            callees: &p.cs,
            sw_callees: &p.swc,
            sw_imports: &p.swi,
        })?;
        Ok(Prog {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            body,
            ret_slot,
            entry_pre: self.ep,
            callees: self.cs,
            sw_callees: self.swc,
            sw_imports: self.swi,
            ssa_blake3,
            _def_init_checked: CheckedDefInit,
        })
    }
    fn blk(&mut self, mode: BM) -> P<(V<S>, O<U>, BC)> {
        let (p, top, mut st, mut ret) = (self, mode == BM::Top, vec![], None);
        while p.p < p.ls.len() {
            let (ln, line) = p.ls[p.p].clone();
            p.p += 1;
            if let Some(ab) = sp(&line, "}") {
                if ab.is_empty() {
                    return Ok((st, ret, BC::Brace));
                }
                rc!(!top, ET, ln);
                if mode == BM::If {
                    if let Some(ae) = sp(ab.trim(), "else") {
                        if ae.trim() == "{" {
                            return Ok((st, ret, BC::Else));
                        }
                        if let Some(r) = ae
                            .strip_prefix(char::is_whitespace)
                            .and_then(|s| sp(s.trim_start(), "if"))
                            .and_then(|s| s.strip_prefix(char::is_whitespace))
                        {
                            return Ok((st, ret, BC::ElseIf(r.trim_start().into(), ln)));
                        }
                    }
                }
                return Err(pe(ln));
            }
            if nmc::check_stmt_after_ret(top, ret.is_some()).is_err() {
                return Err(ce(EU, ln));
            }
            if let Some(a) = sp(&line, "ret ") {
                rc!(top, ln);
                ret = Some(p.op(a, ln, &mut st)?);
                continue;
            }
            let s = p.stmt(&line, ln, &mut st)?;
            st.push(s);
        }
        Err(ae!(EP, "EOF"))
    }
    fn call(&mut self, k: CK, lhs: &str, expr: &str, ln: U, st: &mut V<S>) -> P<S> {
        use CK::*;
        let p = self;
        let (miss, ac) = match k {
            Builtin => ("E_CALL_UNKNOWN_HASH", "E_CALL_ARITY_MISMATCH"),
            StoreWorld => ("E_SW_CALLEE_UNKNOWN_HASH", EA),
        };
        let (hp, op, cl) =
            npc::find_call_parens_and_hash(expr.as_bytes()).map_err(|e| match e {
                PE::MissingCallHashBinding => ce(miss, ln),
                _ => pe(ln),
            })?;
        let raw_sel = &expr[hp + 1..op];
        let (sel, astr, mut args) = (
            match k {
                StoreWorld => expr[..op]
                    .trim()
                    .split_once('#')
                    .map_or(raw_sel, |(_, h)| h),
                Builtin => raw_sel.trim(),
            },
            expr[op + 1..cl].trim(),
            vec![],
        );
        for raw in astr.split(',').filter(|_| !astr.is_empty()) {
            rc!(args.len() < 4, ac, ln);
            args.push(p.op(raw.trim(), ln, st)?);
        }
        let idx = p.next_ci();
        let (callee_idx, callee_hash) = match k {
            Builtin => {
                let r = p.res.resolve_builtin(sel, args.len(), idx)?;
                let h = r.raw_text_blake3.clone();
                (intern(&mut p.cbh, &mut p.cs, h.as_str().into(), r, idx), h)
            }
            StoreWorld => {
                rc!(!args.is_empty(), ac, ln);
                match p.res.resolve_sw(sel, args.len(), idx)? {
                    ResolvedSwTarget::V2Import(i) => {
                        p.chk_sw(i.arity, args.len(), &i.entry_pre, ln)?;
                        let (key, h) = (i.import_id_hex.to_bytes_32()?, i.import_id_hex.clone());
                        (intern(&mut p.sibi, &mut p.swi, key, i, idx), h)
                    }
                    ResolvedSwTarget::V1Callee(c) => {
                        p.chk_sw(c.arity, args.len(), &c.entry_pre, ln)?;
                        let (key, h) = (
                            (
                                c.ssa_blake3.as_str().into(),
                                c.raw_text_blake3.as_str().into(),
                            ),
                            c.raw_text_blake3.clone(),
                        );
                        (intern(&mut p.scbh, &mut p.swc, key, c, idx), h)
                    }
                }
            }
        };
        let dst = p.def_v(lhs, ln)?;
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
    fn mem(&mut self, acc: MK<'_>, ord: BO, rest: &str, ln: U, st: &mut V<S>) -> P<S> {
        let (p, (rc, rest)) = (
            self,
            sp(rest, "volatile.").map_or((MemRegionClass::Ram, rest), |a| {
                (MemRegionClass::MmioVolatile, a)
            }),
        );
        let (w, ops) = ok!(rest.split_once(char::is_whitespace), ln)?;
        let (ps, w): (V<_>, _) = (ops.split(',').collect(), w.trim());
        rc!(
            ps.len()
                == match acc {
                    MK::Load(_) => 2,
                    MK::Store => 3,
                },
            ln
        );
        let (base, idx) = (p.op(ps[0], ln, st)?, p.op(ps[1], ln, st)?);
        match acc {
            MK::Load(lhs) => {
                let (width, dst) = (ok!(LoadWidth::parse_tok(w), ln)?, p.def_v(lhs, ln)?);
                Ok(match ord {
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
                let (width, val) = (ok!(StoreWidth::parse_tok(w), ln)?, p.op(ps[2], ln, st)?);
                Ok(match ord {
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
    fn binop(&mut self, lvar: &str, rest: &str, ln: U, st: &mut V<S>) -> P<S> {
        use ScalarBinOp::*;
        let (p, (on, ops)) = (self, ok!(rest.split_once(char::is_whitespace), ln)?);
        let (ps, k): (V<_>, _) = (ops.split(',').collect(), on.trim());
        rc!(ps.len() == 2, ln);
        let (mut lhs, mut rhs) = (p.op(ps[0], ln, st)?, p.op(ps[1], ln, st)?);
        let op = match k {
            "add" => Add,
            "sub" => Sub,
            "mul" => Mul,
            "and" => Band,
            "or" => Bor,
            "xor" => Bxor,
            "shl" => Shl,
            "shr" => Shr,
            "eq" => Eq,
            "ne" => Ne,
            "ult" => Ult,
            "ule" => Ule,
            "lt" | "slt" => Slt,
            "le" | "sle" => Sle,
            _ => {
                core::mem::swap(&mut lhs, &mut rhs);
                match k {
                    "ugt" => Ult,
                    "uge" => Ule,
                    "gt" | "sgt" => Slt,
                    "ge" | "sge" => Sle,
                    _ => return Err(pe(ln)),
                }
            }
        };
        Ok(S::BinOp {
            op,
            dst: p.def_v(lvar, ln)?,
            lhs,
            rhs,
        })
    }
    fn nested<T>(&mut self, ln: U, f: impl FnOnce(&mut Self) -> P<T>) -> P<T> {
        self.nd = nmc::check_enter_nesting_depth(self.nd).map_err(|_| de(ln))?;
        let r = f(self);
        self.nd = nmc::exit_nesting_depth(self.nd);
        r
    }
}
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(src: &str, resolver: &R) -> P<Prog> {
    if let Err(err) = npc::validate_nssa_source_envelope(src.as_bytes(), MAX_STORE_WORLD_SSA_BYTES)
        .and_then(|()| npc::validate_nssa_source_structure(src.as_bytes()).map(|_| ()))
    {
        return Err(ae!(
            match err {
                PE::TrailingSource => ET,
                PE::NestingDepthExceeded => ED,
                PE::UnreachableAfterRet => EU,
                PE::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP",
                _ => EP,
            },
            format!("{err:?}")
        ));
    }
    SwParser::new(src, resolver).prog()
}
pub fn parse_store_world_ssa(src: &str) -> P<Prog> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}
