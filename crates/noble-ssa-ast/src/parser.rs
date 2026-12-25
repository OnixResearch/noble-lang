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
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;
use noble_pcc_elf_core::{
    nssa_merkle_core as nmc, ssa_definit_core as sdc,
    tcb_parsers::nssa_parser_core::{self as npc, NssaParserCoreError as PE},
};
type PRes<T = ()> = Result<T, AstError>;
macro_rules! ae {
    ($c:expr, $m:expr $(,)?) => {
        AstError::new($c, $m)
    };
}
fn perr(ln: usize, m: impl fmt::Display) -> AstError {
    ae!("E_SW_PARSE", format!("line {ln}: {m}"))
}
pub fn coded_err(code: &str, line_no: usize, msg: impl fmt::Display) -> AstError {
    ae!(code, format!("line {line_no}: {msg}"))
}
fn derr(ln: usize) -> AstError {
    coded_err(
        "E_SW_NESTING_TOO_DEEP",
        ln,
        format!("depth > {MAX_SW_NESTING_DEPTH}"),
    )
}
macro_rules! rp {
    ($c:expr, $ln:expr, $m:expr) => {
        ensure!($c, perr($ln, $m))
    };
}
macro_rules! rc {
    ($c:expr, $k:expr, $ln:expr, $m:expr) => {
        ensure!($c, coded_err($k, $ln, $m))
    };
}
fn strip_mo<'s>(s: &'s str, pfx: &str) -> Option<(BO, &'s str)> {
    let r = s.strip_prefix(pfx)?;
    r.strip_prefix("_be.")
        .map(|x| (BO::BigEndian, x))
        .or_else(|| r.strip_prefix('.').map(|x| (BO::LittleEndian, x)))
}
fn intern<K: Ord, V>(m: &mut M<K, usize>, v: &mut Vec<V>, k: K, item: V, idx: usize) -> usize {
    *m.entry(k).or_insert_with(|| {
        v.push(item);
        idx
    })
}
fn seq_f(fuel: usize, st: &[S]) -> S {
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
pub fn seq_sw_stmts(stmts: Vec<StoreWorldStmt>) -> StoreWorldStmt {
    seq_f(16, &stmts)
}
pub fn validate_var_name(name: &str, line_no: usize) -> Result<String, AstError> {
    let t = name.trim();
    npc::validate_nssa_var_name(t.as_bytes())
        .map(|()| t.to_string())
        .map_err(|e| {
            perr(
                line_no,
                match e {
                    PE::MissingVarPrefix => format!("expected `%`, got `{t}`"),
                    _ => format!("invalid var `{t}`"),
                },
            )
        })
}
pub fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, AstError> {
    npc::parse_nssa_u64_imm(tok.as_bytes()).map_err(|e| {
        perr(
            line_no,
            match e {
                PE::LeadingPlusForbidden => format!("leading `+` in `{tok}`"),
                _ => format!("invalid imm `{tok}`"),
            },
        )
    })
}
fn arg_i(tok: &str, ln: usize) -> PRes<usize> {
    let s = tok.trim().replace('_', "");
    rp!(!s.starts_with(['-', '+']), ln, format!("neg @pre `{tok}`"));
    usize::try_from(parse_u64_imm(&s, ln)?)
        .ok()
        .filter(|&v| v < 4)
        .ok_or_else(|| perr(ln, format!("@pre `{tok}` OOB")))
}
fn lt62(v: u64, lbl: &str, ln: usize) -> PRes {
    rp!(v < (1u64 << 62), ln, format!("{lbl} {v} >= 2^62"));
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
    ElseIf(String, usize),
}
#[derive(Clone, Copy)]
enum MK<'a> {
    Load(&'a str),
    Store,
}
struct SwParser<'a, R: CalleeLookup> {
    ls: Vec<(usize, String)>,
    p: usize,
    res: &'a R,
    ep: Ep,
    sl: M<String, usize>,
    def: Set<String>,
    dib: nmc::NssaDefInitBitset,
    nd: usize,
    ld: usize,
    ns: usize,
    cs: Vec<ResolvedBuiltinCallee>,
    swc: Vec<ResolvedSwCallee>,
    swi: Vec<ResolvedSwImport>,
    cbh: M<String, usize>,
    scbh: M<(String, String), usize>,
    sibi: M<[u8; 32], usize>,
}
impl<'a, R: CalleeLookup> SwParser<'a, R> {
    fn new(src: &str, res: &'a R) -> Self {
        let ls = src
            .lines()
            .enumerate()
            .filter_map(|(i, raw)| {
                let c = raw[..npc::strip_comment_end(raw.as_bytes())].trim();
                (!c.is_empty()).then(|| (i + 1, c.to_string()))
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
    fn next_ci(&self) -> usize {
        self.cs.len() + self.swc.len() + self.swi.len()
    }
    fn tmp(&mut self) -> usize {
        let s = self.ns;
        self.ns += 1;
        s
    }
    fn join_di(&mut self, a: nmc::NssaDefInitBitset, ln: usize) -> PRes {
        let d = u8::try_from(self.nd).map_err(|_| derr(ln))?;
        let mut out = nmc::def_init_empty();
        for w in 0..nmc::NSSA_DEF_INIT_WORDS {
            out.words[w] = sdc::verify_ssa_branch_definit_join(
                a.words[w],
                self.dib.words[w],
                d,
                sdc::MAX_SSA_NESTING_DEPTH,
            )
            .map_err(|_| derr(ln))?
            .joined_mask();
        }
        self.dib = out;
        Ok(())
    }
    fn def_v(&mut self, name: &str, ln: usize) -> PRes<usize> {
        let k = validate_var_name(name, ln)?;
        let s = *self.sl.entry(k.clone()).or_insert_with(|| {
            let v = self.ns;
            self.ns += 1;
            v
        });
        if s < nmc::NSSA_MAX_SLOTS {
            let (w, b) = (s / 64, (s % 64) as u8);
            self.dib.words[w] = sdc::verify_ssa_definit_step(self.dib.words[w], 0, b)
                .map_err(|_| perr(ln, format!("slot {s} > {}", nmc::NSSA_MAX_SLOTS)))?;
        }
        self.def.insert(k);
        Ok(s)
    }
    fn lkv(&self, name: &str, ln: usize) -> PRes<usize> {
        let k = validate_var_name(name, ln)?;
        let un = || coded_err("E_SW_UNINIT_VAR", ln, format!("unassigned `{name}`"));
        let s = self
            .def
            .contains(&k)
            .then(|| self.sl.get(&k).copied())
            .flatten()
            .ok_or_else(un)?;
        if s < nmc::NSSA_MAX_SLOTS {
            let (w, b) = (s / 64, (s % 64) as u8);
            sdc::verify_ssa_definit_step(self.dib.words[w], 1u64 << u64::from(b), b)
                .map_err(|_| un())?;
        }
        Ok(s)
    }
    fn op(&mut self, tok: &str, ln: usize, st: &mut Vec<S>) -> PRes<usize> {
        let t = tok.trim();
        if t.starts_with('%') {
            return self.lkv(t, ln);
        }
        let (imm, dst) = (parse_u64_imm(t, ln)?, self.tmp());
        st.push(S::SetConst { dst, imm });
        Ok(dst)
    }
    fn chk_sw(&self, exp: usize, got: usize, pre: &Ep, lbl: &str, ln: usize) -> PRes {
        rc!(
            exp == got,
            "E_SW_CALLEE_ARITY_MISMATCH",
            ln,
            format!("`call_sw` `{lbl}` {got}!={exp}")
        );
        let m = |e: &Ep| !e.writable_const.is_empty() || !e.writable_tables.is_empty();
        rc!(
            !m(pre) || (self.ep.has_world_token && m(&self.ep)),
            "E_SW_WRITABLE_EXTENT_ESCAPE",
            ln,
            format!("mut `call_sw` `{lbl}` unbacked")
        );
        Ok(())
    }
    fn pre(&mut self, rest: &str, ln: usize) -> PRes {
        let t: Vec<&str> = rest.split_whitespace().collect();
        let &k = t.first().ok_or_else(|| perr(ln, "empty @pre"))?;
        let (req, a, im) = (
            |n| {
                rp!(t.len() == n, ln, format!("@pre {k} expects {n}"));
                Ok(())
            },
            |i: usize| arg_i(t[i], ln),
            |i: usize| parse_u64_imm(t[i], ln),
        );
        match k {
            "readable_const" | "writable_const" => {
                req(3)?;
                let (x, n) = (a(1)?, im(2)?);
                lt62(n, k, ln)?;
                if k == "readable_const" {
                    self.ep.readable_const.push((x, n));
                } else {
                    self.ep.writable_const.push((x, n));
                }
            }
            "readable_slice" => {
                req(4)?;
                let (p, l, m) = (a(1)?, a(2)?, im(3)?);
                lt62(m, k, ln)?;
                self.ep.readable_slices.push((p, l, m));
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
                self.ep.writable_tables.push(ext);
            }
            "arg_bounds" | "arg_bound" => {
                req(4)?;
                let (x, lo, hi) = (a(1)?, im(2)?, im(3)?);
                rp!(lo <= hi, ln, "arg_bounds lo > hi");
                self.ep.arg_bounds.push((x, lo, hi));
            }
            "has_world_token" => {
                req(2)?;
                self.ep.has_world_token = match t[1] {
                    "true" => true,
                    "false" => false,
                    o => return Err(perr(ln, format!("bad bool `{o}`"))),
                };
            }
            o => return Err(perr(ln, format!("bad @pre `{o}`"))),
        }
        Ok(())
    }
    fn fn_hdr(&mut self) -> PRes<(String, usize)> {
        let (ln, hdr) = self
            .ls
            .get(self.p)
            .cloned()
            .ok_or_else(|| ae!("E_SW_PARSE", "empty .nssa"))?;
        self.p += 1;
        let rest = hdr
            .strip_prefix("fn ")
            .ok_or_else(|| perr(ln, "need `fn `"))?;
        let (op, cl) = rest
            .find('(')
            .zip(rest.find(')'))
            .filter(|(o, c)| c >= o)
            .ok_or_else(|| perr(ln, "bad params"))?;
        let (raw_fn, (rp, tr)) = (
            rest[..op].trim(),
            rest[cl + 1..]
                .trim()
                .split_once('{')
                .ok_or_else(|| perr(ln, "need `{`"))?,
        );
        npc::check_nssa_ident_and_nesting_depth(raw_fn.as_bytes(), self.nd, tr.as_bytes())
            .map_err(|e| match e {
                PE::NestingDepthExceeded => derr(ln),
                _ => perr(ln, format!("bad fn `{raw_fn}`")),
            })?;
        rp!(
            rp.trim().strip_prefix("->").map(str::trim) == Some("i64"),
            ln,
            "need `-> i64`"
        );
        let ps = rest[op + 1..cl].trim();
        rp!(!ps.is_empty(), ln, "need 1..4 params");
        let (mut ar, mut ib) = (0usize, [false; 4]);
        for (i, raw) in ps.split(',').enumerate() {
            rp!(i < 4, ln, "ABI <= 4 params");
            ar = i + 1;
            let p = raw.trim();
            let (buf, nm) =
                if let Some(n) = p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf ")) {
                    (true, n.trim())
                } else if let Some((v, _)) = p.split_once(':').filter(|(_, t)| t.trim() == "i64") {
                    (false, v.trim())
                } else {
                    return Err(perr(ln, format!("bad param `{p}`")));
                };
            ib[i] = buf;
            let vn = validate_var_name(nm, ln)?;
            rp!(
                self.sl.insert(vn.clone(), i).is_none(),
                ln,
                format!("dup `{vn}`")
            );
            self.def.insert(vn);
        }
        sdc::verify_ssa_buffers_first_abi(&ib[..ar])
            .map_err(|_| coded_err("E_ABI_INTERLEAVED_PARAMS", ln, "bufs must precede scalars"))?;
        npc::check_nssa_block_param_bounds(ar, self.nd).map_err(|_| perr(ln, "bad param count"))?;
        self.dib = nmc::def_init_from_arity(ar).map_err(|_| perr(ln, "bad param count"))?;
        Ok((raw_fn.to_string(), ar))
    }
    fn prog(mut self) -> PRes<Prog> {
        while let Some((ln, line)) = self.ls.get(self.p).cloned() {
            if let Some(r) = line.strip_prefix("@pre ") {
                self.pre(r.trim(), ln)?;
                self.p += 1;
            } else {
                rp!(line != "@pre", ln, "empty @pre");
                break;
            }
        }
        let ((fn_name, arity), (st, ret_opt, _)) = (self.fn_hdr()?, self.blk(BM::Top)?);
        ensure!(
            nmc::check_whole_input_exhausted(self.p, self.ls.len()).is_ok(),
            {
                let (tl, tr) = self
                    .ls
                    .get(self.p)
                    .map_or((0, ""), |(l, s)| (*l, s.as_str()));
                coded_err("E_SW_TRAILING_SOURCE", tl, format!("trailing `{tr}`"))
            }
        );
        let (ret_slot, num_slots) = (
            ret_opt.ok_or_else(|| ae!("E_SW_PARSE", "missing `ret`"))?,
            self.ns.max(4),
        );
        ensure!(
            num_slots <= MAX_SW_SLOTS,
            ae!("E_SW_PARSE", format!("{num_slots} > {MAX_SW_SLOTS}"))
        );
        let (frame_bytes, body) = (
            num_slots
                .checked_mul(8)
                .map(|b| b.div_ceil(16).saturating_mul(16))
                .ok_or_else(|| ae!("E_SW_PARSE", "frame ovf"))?,
            seq_sw_stmts(st),
        );
        let ssa_blake3 = compute_store_world_ssa_blake3(StoreWorldHashInputs {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body: &body,
            entry_pre: &self.ep,
            callees: &self.cs,
            sw_callees: &self.swc,
            sw_imports: &self.swi,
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
    fn blk(&mut self, mode: BM) -> PRes<(Vec<S>, Option<usize>, BC)> {
        let (top, mut st, mut ret) = (mode == BM::Top, vec![], None);
        while self.p < self.ls.len() {
            let (ln, line) = self.ls[self.p].clone();
            self.p += 1;
            if let Some(ab) = line.strip_prefix('}') {
                if ab.is_empty() {
                    return Ok((st, ret, BC::Brace));
                }
                rc!(
                    !top,
                    "E_SW_TRAILING_SOURCE",
                    ln,
                    format!("trailing `{line}`")
                );
                if mode == BM::If {
                    if let Some(ae) = ab.trim().strip_prefix("else") {
                        if ae.trim() == "{" {
                            return Ok((st, ret, BC::Else));
                        }
                        if let Some(r) = ae
                            .strip_prefix(char::is_whitespace)
                            .and_then(|s| s.trim_start().strip_prefix("if"))
                            .and_then(|s| s.strip_prefix(char::is_whitespace))
                        {
                            return Ok((st, ret, BC::ElseIf(r.trim_start().to_string(), ln)));
                        }
                    }
                }
                return Err(perr(ln, format!("bad after `}}`: `{line}`")));
            }
            if nmc::check_stmt_after_ret(top, ret.is_some()).is_err() {
                return Err(coded_err(
                    "E_SW_UNREACHABLE_AFTER_RET",
                    ln,
                    format!("after `ret`: `{line}`"),
                ));
            }
            if let Some(a) = line.strip_prefix("ret ") {
                rp!(top, ln, "`ret` only top level");
                ret = Some(self.op(a, ln, &mut st)?);
                continue;
            }
            let s = self.stmt(&line, ln, &mut st)?;
            st.push(s);
        }
        Err(ae!("E_SW_PARSE", "EOF before `}`"))
    }
    fn stmt(&mut self, line: &str, ln: usize, st: &mut Vec<S>) -> PRes<S> {
        if let Some(r) = line.strip_prefix("for ") {
            return self.for_s(r, ln, st);
        }
        if let Some(r) = line.strip_prefix("if ") {
            return self.if_s(r, ln, st);
        }
        if let Some(a) = line.strip_prefix("break_if ") {
            rc!(
                self.ld != 0,
                "E_SW_BREAK_OUTSIDE_LOOP",
                ln,
                "break_if outside loop"
            );
            return Ok(S::BreakIf {
                cond_slot: self.op(a, ln, st)?,
            });
        }
        if let Some((o, r)) = strip_mo(line, "buf.store") {
            return self.mem(MK::Store, o, r, ln, st);
        }
        let (l, r) = line
            .strip_prefix("let mut ")
            .or_else(|| line.strip_prefix("set "))
            .unwrap_or(line)
            .split_once('=')
            .ok_or_else(|| perr(ln, format!("bad `{line}`")))?;
        self.asgn(l.trim(), r.trim(), ln, st)
    }
    fn asgn(&mut self, lhs: &str, rhs: &str, ln: usize, st: &mut Vec<S>) -> PRes<S> {
        if let Some((k, r)) = rhs
            .strip_prefix("call_sw ")
            .map(|r| (CK::StoreWorld, r))
            .or_else(|| rhs.strip_prefix("call ").map(|r| (CK::Builtin, r)))
        {
            return self.call(k, lhs, r.trim(), ln, st);
        }
        if let Some((o, r)) = strip_mo(rhs, "buf.load") {
            return self.mem(MK::Load(lhs), o, r, ln, st);
        }
        if let Some(r) = rhs.strip_prefix("i64.") {
            return self.binop(lhs, r, ln, st);
        }
        if let Some(s) = rhs
            .strip_prefix("copy ")
            .or_else(|| rhs.starts_with('%').then_some(rhs))
        {
            return Ok(S::Copy {
                src: self.lkv(s.trim(), ln)?,
                dst: self.def_v(lhs, ln)?,
            });
        }
        Ok(S::SetConst {
            imm: parse_u64_imm(rhs.strip_prefix("const ").map_or(rhs, str::trim), ln)?,
            dst: self.def_v(lhs, ln)?,
        })
    }
    fn call(&mut self, k: CK, lhs: &str, expr: &str, ln: usize, st: &mut Vec<S>) -> PRes<S> {
        use CK::*;
        let (ks, miss, ac) = match k {
            Builtin => ("call", "E_CALL_UNKNOWN_HASH", "E_CALL_ARITY_MISMATCH"),
            StoreWorld => (
                "call_sw",
                "E_SW_CALLEE_UNKNOWN_HASH",
                "E_SW_CALLEE_ARITY_MISMATCH",
            ),
        };
        let (hp, op, cl) =
            npc::find_call_parens_and_hash(expr.as_bytes()).map_err(|e| match e {
                PE::MissingCallHashBinding => {
                    coded_err(miss, ln, format!("{ks} missing `#<blake3>`"))
                }
                _ => perr(ln, format!("bad {ks} `{expr}`")),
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
            rc!(args.len() < 4, ac, ln, "call >4 args");
            args.push(self.op(raw.trim(), ln, st)?);
        }
        let idx = self.next_ci();
        let (callee_idx, callee_hash) = match k {
            Builtin => {
                let r = self.res.resolve_builtin(sel, args.len(), idx)?;
                let h = r.raw_text_blake3.clone();
                (
                    intern(&mut self.cbh, &mut self.cs, h.as_str().to_string(), r, idx),
                    h,
                )
            }
            StoreWorld => {
                rc!(!args.is_empty(), ac, ln, "call_sw 0 args");
                match self.res.resolve_sw(sel, args.len(), idx)? {
                    ResolvedSwTarget::V2Import(imp) => {
                        self.chk_sw(
                            imp.arity,
                            args.len(),
                            &imp.entry_pre,
                            &imp.diagnostic_label,
                            ln,
                        )?;
                        let (key, h) =
                            (imp.import_id_hex.to_bytes_32()?, imp.import_id_hex.clone());
                        (intern(&mut self.sibi, &mut self.swi, key, imp, idx), h)
                    }
                    ResolvedSwTarget::V1Callee(swc) => {
                        self.chk_sw(
                            swc.arity,
                            args.len(),
                            &swc.entry_pre,
                            &swc.canonical_name,
                            ln,
                        )?;
                        let (key, h) = (
                            (
                                swc.ssa_blake3.as_str().to_string(),
                                swc.raw_text_blake3.as_str().to_string(),
                            ),
                            swc.raw_text_blake3.clone(),
                        );
                        (intern(&mut self.scbh, &mut self.swc, key, swc, idx), h)
                    }
                }
            }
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
    fn mem(&mut self, acc: MK<'_>, ord: BO, rest: &str, ln: usize, st: &mut Vec<S>) -> PRes<S> {
        let (rc, rest) = rest
            .strip_prefix("volatile.")
            .map_or((MemRegionClass::Ram, rest), |a| {
                (MemRegionClass::MmioVolatile, a)
            });
        let (w, ops) = rest
            .split_once(char::is_whitespace)
            .ok_or_else(|| perr(ln, format!("bad mem `{rest}`")))?;
        let (p, w): (Vec<_>, _) = (ops.split(',').collect(), w.trim());
        let exp = match acc {
            MK::Load(_) => 2,
            MK::Store => 3,
        };
        rp!(p.len() == exp, ln, format!("mem expects {exp} ops"));
        let (base, idx) = (self.op(p[0], ln, st)?, self.op(p[1], ln, st)?);
        match acc {
            MK::Load(lhs) => {
                let width =
                    LoadWidth::parse_tok(w).ok_or_else(|| perr(ln, format!("bad width `{w}`")))?;
                let dst = self.def_v(lhs, ln)?;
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
                let width =
                    StoreWidth::parse_tok(w).ok_or_else(|| perr(ln, format!("bad width `{w}`")))?;
                let val = self.op(p[2], ln, st)?;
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
    fn binop(&mut self, lvar: &str, rest: &str, ln: usize, st: &mut Vec<S>) -> PRes<S> {
        use ScalarBinOp::*;
        let (on, ops) = rest
            .split_once(char::is_whitespace)
            .ok_or_else(|| perr(ln, format!("bad `i64.{rest}`")))?;
        let (p, k): (Vec<_>, _) = (ops.split(',').collect(), on.trim());
        rp!(p.len() == 2, ln, format!("`i64.{k}` expects 2 ops"));
        let (mut lhs, mut rhs) = (self.op(p[0], ln, st)?, self.op(p[1], ln, st)?);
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
            "ugt" | "uge" | "gt" | "sgt" | "ge" | "sge" => {
                core::mem::swap(&mut lhs, &mut rhs);
                match k {
                    "ugt" => Ult,
                    "uge" => Ule,
                    "gt" | "sgt" => Slt,
                    _ => Sle,
                }
            }
            _ => return Err(perr(ln, format!("bad `i64.{k}`"))),
        };
        Ok(S::BinOp {
            op,
            dst: self.def_v(lvar, ln)?,
            lhs,
            rhs,
        })
    }
    fn nested<T>(&mut self, ln: usize, f: impl FnOnce(&mut Self) -> PRes<T>) -> PRes<T> {
        self.nd = nmc::check_enter_nesting_depth(self.nd).map_err(|_| derr(ln))?;
        let r = f(self);
        self.nd = nmc::exit_nesting_depth(self.nd);
        r
    }
    fn if_s(&mut self, rest: &str, ln: usize, outer: &mut Vec<S>) -> PRes<S> {
        let cond = self.op(
            rest.strip_suffix('{')
                .ok_or_else(|| perr(ln, "need `{`"))?
                .trim(),
            ln,
            outer,
        )?;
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
    fn for_s(&mut self, rest: &str, ln: usize, outer: &mut Vec<S>) -> PRes<S> {
        let (ir, rr) = rest
            .strip_suffix('{')
            .ok_or_else(|| perr(ln, "need `{`"))?
            .trim()
            .split_once(" in ")
            .ok_or_else(|| perr(ln, "need `for %i in 0..<n> {`"))?;
        let count_slot = self.op(
            rr.trim()
                .strip_prefix("0..")
                .ok_or_else(|| perr(ln, format!("for range `{rr}`")))?
                .trim(),
            ln,
            outer,
        )?;
        let (pdef, pbits) = (self.def.clone(), self.dib);
        let iter_slot = self.def_v(ir.trim(), ln)?;
        if iter_slot == count_slot {
            (self.def, self.dib) = (pdef, pbits);
            return Err(perr(ln, "for iter == count"));
        }
        let (bst, _, _) = self.nested(ln, |p| {
            p.ld += 1;
            let r = p.blk(BM::Closed);
            p.ld -= 1;
            r
        })?;
        let obits = self.dib;
        (self.def, self.dib) = (pdef, pbits);
        self.join_di(obits, ln)?;
        Ok(S::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(seq_sw_stmts(bst)),
        })
    }
}
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(
    src: &str,
    resolver: &R,
) -> Result<StoreWorldSsaProgram, AstError> {
    if let Err(err) = npc::validate_nssa_source_envelope(src.as_bytes(), MAX_STORE_WORLD_SSA_BYTES)
        .and_then(|()| npc::validate_nssa_source_structure(src.as_bytes()).map(|_| ()))
    {
        return Err(ae!(
            match err {
                PE::TrailingSource => "E_SW_TRAILING_SOURCE",
                PE::NestingDepthExceeded => "E_SW_NESTING_TOO_DEEP",
                PE::UnreachableAfterRet => "E_SW_UNREACHABLE_AFTER_RET",
                PE::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP",
                _ => "E_SW_PARSE",
            },
            format!("nssa Verus check: {err:?}"),
        ));
    }
    SwParser::new(src, resolver).prog()
}
pub fn parse_store_world_ssa(src: &str) -> Result<StoreWorldSsaProgram, AstError> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}
