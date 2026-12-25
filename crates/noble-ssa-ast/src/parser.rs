#![forbid(unsafe_code)]
use crate::{
    ast::{StoreWorldStmt as S, *},
    merkle::{compute_store_world_ssa_blake3, StoreWorldHashInputs},
};
use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;
use noble_pcc_elf_core::{
    nssa_merkle_core::{self, NssaDefInitBitset, NSSA_DEF_INIT_WORDS, NSSA_MAX_SLOTS},
    ssa_definit_core::{
        verify_ssa_branch_definit_join, verify_ssa_buffers_first_abi, verify_ssa_definit_step,
        MAX_SSA_NESTING_DEPTH,
    },
    tcb_parsers::nssa_parser_core::{self, NssaParserCoreError as PE},
};
type PRes<T = ()> = Result<T, AstError>;
fn perr(ln: usize, msg: impl fmt::Display) -> AstError {
    AstError::new("E_SW_PARSE", format!("line {ln}: {msg}"))
}
pub fn coded_err(code: &str, line_no: usize, msg: impl fmt::Display) -> AstError {
    AstError::new(code, format!("line {line_no}: {msg}"))
}
fn depth_err(ln: usize) -> AstError {
    coded_err(
        "E_SW_NESTING_TOO_DEEP",
        ln,
        format!("depth > {MAX_SW_NESTING_DEPTH}"),
    )
}
fn strip_mem_order<'s>(s: &'s str, pfx: &str) -> Option<(ByteOrder, &'s str)> {
    let r = s.strip_prefix(pfx)?;
    r.strip_prefix("_be.")
        .map(|x| (ByteOrder::BigEndian, x))
        .or_else(|| r.strip_prefix('.').map(|x| (ByteOrder::LittleEndian, x)))
}
fn intern_callee<K: Ord, V>(
    m: &mut BTreeMap<K, usize>,
    v: &mut Vec<V>,
    k: K,
    item: V,
    idx: usize,
) -> usize {
    *m.entry(k).or_insert_with(|| {
        v.push(item);
        idx
    })
}
fn seq_sw_stmts_fuel(fuel: usize, stmts: &[S]) -> S {
    match stmts {
        [] => S::Nop,
        [s] => s.clone(),
        _ if fuel == 0 => stmts[1..].iter().fold(stmts[0].clone(), |a, s| {
            S::Pair(Box::new(a), Box::new(s.clone()))
        }),
        _ => {
            let m = stmts.len() / 2;
            S::Pair(
                Box::new(seq_sw_stmts_fuel(fuel - 1, &stmts[..m])),
                Box::new(seq_sw_stmts_fuel(fuel - 1, &stmts[m..])),
            )
        }
    }
}
pub fn seq_sw_stmts(stmts: Vec<StoreWorldStmt>) -> StoreWorldStmt {
    seq_sw_stmts_fuel(16, &stmts)
}
pub fn validate_var_name(name: &str, line_no: usize) -> Result<String, AstError> {
    let t = name.trim();
    nssa_parser_core::validate_nssa_var_name(t.as_bytes())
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
    nssa_parser_core::parse_nssa_u64_imm(tok.as_bytes()).map_err(|e| {
        perr(
            line_no,
            match e {
                PE::LeadingPlusForbidden => format!("leading `+` in `{tok}`"),
                _ => format!("invalid imm `{tok}`"),
            },
        )
    })
}
fn parse_arg_idx(tok: &str, ln: usize) -> PRes<usize> {
    let s = tok.trim().replace('_', "");
    ensure!(
        !s.starts_with('-') && !s.starts_with('+'),
        perr(ln, format!("negative @pre arg `{tok}`"))
    );
    usize::try_from(parse_u64_imm(&s, ln)?)
        .ok()
        .filter(|&v| v < 4)
        .ok_or_else(|| perr(ln, format!("@pre arg `{tok}` OOB")))
}
fn chk_lt_2p62(val: u64, lbl: &str, ln: usize) -> PRes {
    ensure!(val < (1u64 << 62), perr(ln, format!("{lbl} {val} >= 2^62")));
    Ok(())
}
fn join_def_init_bits(
    then_b: NssaDefInitBitset,
    else_b: NssaDefInitBitset,
    depth: usize,
    ln: usize,
) -> PRes<NssaDefInitBitset> {
    let d = u8::try_from(depth).map_err(|_| depth_err(ln))?;
    let mut out = nssa_merkle_core::def_init_empty();
    for w in 0..NSSA_DEF_INIT_WORDS {
        out.words[w] = verify_ssa_branch_definit_join(
            then_b.words[w],
            else_b.words[w],
            d,
            MAX_SSA_NESTING_DEPTH,
        )
        .map_err(|_| depth_err(ln))?
        .joined_mask();
    }
    Ok(out)
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum BlockMode {
    TopLevel,
    IfThen,
    ClosedOnly,
}
#[derive(PartialEq, Eq)]
enum BlockClose {
    Brace,
    ElseBrace,
    ElseIf { rest: String, line_no: usize },
}
#[derive(Clone, Copy)]
enum MemAccessKind<'a> {
    Load(&'a str),
    Store,
}
struct SwParser<'a, R: CalleeLookup> {
    lines: Vec<(usize, String)>,
    pos: usize,
    resolver: &'a R,
    entry_pre: StoreWorldEntryPre,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    def_init_bits: NssaDefInitBitset,
    nesting_depth: usize,
    loop_depth: usize,
    next_slot: usize,
    callees: Vec<ResolvedBuiltinCallee>,
    sw_callees: Vec<ResolvedSwCallee>,
    sw_imports: Vec<ResolvedSwImport>,
    callee_by_hash: BTreeMap<String, usize>,
    sw_callee_by_hash: BTreeMap<(String, String), usize>,
    sw_import_by_id: BTreeMap<[u8; 32], usize>,
}
impl<'a, R: CalleeLookup> SwParser<'a, R> {
    fn new(src: &str, resolver: &'a R) -> Self {
        let lines = src
            .lines()
            .enumerate()
            .filter_map(|(i, raw)| {
                let c = raw[..nssa_parser_core::strip_comment_end(raw.as_bytes())].trim();
                (!c.is_empty()).then(|| (i + 1, c.to_string()))
            })
            .collect();
        Self {
            lines,
            pos: 0,
            resolver,
            entry_pre: StoreWorldEntryPre::default(),
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            def_init_bits: nssa_merkle_core::def_init_empty(),
            nesting_depth: 0,
            loop_depth: 0,
            next_slot: 4,
            callees: Vec::new(),
            sw_callees: Vec::new(),
            sw_imports: Vec::new(),
            callee_by_hash: BTreeMap::new(),
            sw_callee_by_hash: BTreeMap::new(),
            sw_import_by_id: BTreeMap::new(),
        }
    }
    fn next_callee_idx(&self) -> usize {
        self.callees.len() + self.sw_callees.len() + self.sw_imports.len()
    }
    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }
    fn define_var(&mut self, name: &str, ln: usize) -> PRes<usize> {
        let key = validate_var_name(name, ln)?;
        let slot = *self.slots.entry(key.clone()).or_insert_with(|| {
            let s = self.next_slot;
            self.next_slot += 1;
            s
        });
        if slot < NSSA_MAX_SLOTS {
            let (w, b) = (slot / 64, (slot % 64) as u8);
            self.def_init_bits.words[w] =
                verify_ssa_definit_step(self.def_init_bits.words[w], 0, b)
                    .map_err(|_| perr(ln, format!("slot {slot} > {NSSA_MAX_SLOTS}")))?;
        }
        self.defined.insert(key);
        Ok(slot)
    }
    fn lookup_var(&self, name: &str, ln: usize) -> PRes<usize> {
        let key = validate_var_name(name, ln)?;
        let uninit = || coded_err("E_SW_UNINIT_VAR", ln, format!("unassigned `{name}`"));
        let slot = self
            .defined
            .contains(&key)
            .then(|| self.slots.get(&key).copied())
            .flatten()
            .ok_or_else(uninit)?;
        if slot < NSSA_MAX_SLOTS {
            let (w, b) = (slot / 64, (slot % 64) as u8);
            verify_ssa_definit_step(self.def_init_bits.words[w], 1u64 << u64::from(b), b)
                .map_err(|_| uninit())?;
        }
        Ok(slot)
    }
    fn op(&mut self, tok: &str, ln: usize, stmts: &mut Vec<S>) -> PRes<usize> {
        let t = tok.trim();
        if t.starts_with('%') {
            return self.lookup_var(t, ln);
        }
        let (imm, tmp) = (parse_u64_imm(t, ln)?, self.alloc_temp_slot());
        stmts.push(S::SetConst { dst: tmp, imm });
        Ok(tmp)
    }
    fn check_sw_callee(
        &self,
        exp: usize,
        got: usize,
        pre: &StoreWorldEntryPre,
        lbl: &str,
        ln: usize,
    ) -> PRes {
        ensure!(
            exp == got,
            coded_err(
                "E_SW_CALLEE_ARITY_MISMATCH",
                ln,
                format!("`call_sw` `{lbl}` arity {got} != {exp}")
            )
        );
        let is_mut = !pre.writable_const.is_empty() || !pre.writable_tables.is_empty();
        ensure!(
            !is_mut
                || (self.entry_pre.has_world_token
                    && (!self.entry_pre.writable_const.is_empty()
                        || !self.entry_pre.writable_tables.is_empty())),
            coded_err(
                "E_SW_WRITABLE_EXTENT_ESCAPE",
                ln,
                format!("mutating `call_sw` `{lbl}` unbacked")
            )
        );
        Ok(())
    }
    fn parse_pre(ep: &mut StoreWorldEntryPre, rest: &str, ln: usize) -> PRes {
        let t: Vec<&str> = rest.split_whitespace().collect();
        let &kind = t.first().ok_or_else(|| perr(ln, "empty `@pre`"))?;
        let (req, arg, imm) = (
            |n| {
                ensure!(t.len() == n, perr(ln, format!("`@pre {kind}` expects {n}")));
                Ok(())
            },
            |i: usize| parse_arg_idx(t[i], ln),
            |i: usize| parse_u64_imm(t[i], ln),
        );
        match kind {
            "readable_const" | "writable_const" => {
                req(3)?;
                let (a, n) = (arg(1)?, imm(2)?);
                chk_lt_2p62(n, kind, ln)?;
                (if kind == "readable_const" {
                    &mut ep.readable_const
                } else {
                    &mut ep.writable_const
                })
                .push((a, n));
            }
            "readable_slice" => {
                req(4)?;
                let (p, l, m) = (arg(1)?, arg(2)?, imm(3)?);
                chk_lt_2p62(m, kind, ln)?;
                ep.readable_slices.push((p, l, m));
            }
            "writable_table" => {
                req(5)?;
                let ext = WritableTableExtent {
                    ptr_arg: arg(1)?,
                    cap_arg: arg(2)?,
                    elem_stride: imm(3)?,
                    max_cap: imm(4)?,
                };
                let _ = ext.stride_shift()?;
                ep.writable_tables.push(ext);
            }
            "arg_bounds" | "arg_bound" => {
                req(4)?;
                let (a, lo, hi) = (arg(1)?, imm(2)?, imm(3)?);
                ensure!(lo <= hi, perr(ln, "arg_bounds lo > hi"));
                ep.arg_bounds.push((a, lo, hi));
            }
            "has_world_token" => {
                req(2)?;
                ep.has_world_token = match t[1] {
                    "true" => true,
                    "false" => false,
                    o => return Err(perr(ln, format!("bad bool `{o}`"))),
                };
            }
            o => return Err(perr(ln, format!("unsupported `@pre` `{o}`"))),
        }
        Ok(())
    }
    fn parse_fn_header(&mut self) -> PRes<(String, usize)> {
        let (ln, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| AstError::new("E_SW_PARSE", "empty .nssa"))?;
        self.pos += 1;
        let rest = header
            .strip_prefix("fn ")
            .ok_or_else(|| perr(ln, "expected `fn ...`"))?;
        let (Some(open), Some(close)) = (rest.find('('), rest.find(')')) else {
            return Err(perr(ln, "missing parens"));
        };
        ensure!(close >= open, perr(ln, "malformed params"));
        let (raw_fn, (ret_part, trailing)) = (
            rest[..open].trim(),
            rest[close + 1..]
                .trim()
                .split_once('{')
                .ok_or_else(|| perr(ln, "fn must end `{`"))?,
        );
        nssa_parser_core::check_nssa_ident_and_nesting_depth(
            raw_fn.as_bytes(),
            self.nesting_depth,
            trailing.as_bytes(),
        )
        .map_err(|e| match e {
            PE::NestingDepthExceeded => depth_err(ln),
            _ => perr(ln, format!("bad fn `{raw_fn}`")),
        })?;
        ensure!(
            ret_part.trim().strip_prefix("->").map(str::trim) == Some("i64"),
            perr(ln, "must return `-> i64`")
        );
        let params_str = rest[open + 1..close].trim();
        ensure!(!params_str.is_empty(), perr(ln, "need 1..4 params"));
        let (mut arity, mut is_buf) = (0usize, [false; 4]);
        for (i, raw_p) in params_str.split(',').enumerate() {
            ensure!(i < 4, perr(ln, "ABI <= 4 params"));
            arity = i + 1;
            let p = raw_p.trim();
            let (buf, name) = if let Some(n) =
                p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf "))
            {
                (true, n.trim())
            } else if let Some((v, _)) = p.split_once(':').filter(|(_, ty)| ty.trim() == "i64") {
                (false, v.trim())
            } else {
                return Err(perr(ln, format!("bad param `{p}`")));
            };
            is_buf[i] = buf;
            let vn = validate_var_name(name, ln)?;
            ensure!(
                self.slots.insert(vn.clone(), i).is_none(),
                perr(ln, format!("dup param `{vn}`"))
            );
            self.defined.insert(vn);
        }
        verify_ssa_buffers_first_abi(&is_buf[..arity]).map_err(|_| {
            coded_err(
                "E_ABI_INTERLEAVED_PARAMS",
                ln,
                "buffer params must precede scalar params",
            )
        })?;
        nssa_parser_core::check_nssa_block_param_bounds(arity, self.nesting_depth)
            .map_err(|_| perr(ln, "bad param count"))?;
        self.def_init_bits = nssa_merkle_core::def_init_from_arity(arity)
            .map_err(|_| perr(ln, "bad param count"))?;
        Ok((raw_fn.to_string(), arity))
    }
    fn parse_program(mut self) -> PRes<StoreWorldSsaProgram> {
        while let Some((ln, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre(&mut self.entry_pre, rest.trim(), ln)?;
                self.pos += 1;
            } else {
                ensure!(line != "@pre", perr(ln, "empty `@pre`"));
                break;
            }
        }
        let ((fn_name, arity), (stmts, ret_opt, _)) = (
            self.parse_fn_header()?,
            self.parse_block(BlockMode::TopLevel)?,
        );
        ensure!(
            nssa_merkle_core::check_whole_input_exhausted(self.pos, self.lines.len()).is_ok(),
            {
                let (tl, tr) = self
                    .lines
                    .get(self.pos)
                    .map_or((0, ""), |(l, s)| (*l, s.as_str()));
                coded_err("E_SW_TRAILING_SOURCE", tl, format!("trailing `{tr}`"))
            }
        );
        let (ret_slot, num_slots) = (
            ret_opt.ok_or_else(|| AstError::new("E_SW_PARSE", "missing `ret`"))?,
            self.next_slot.max(4),
        );
        ensure!(
            num_slots <= MAX_SW_SLOTS,
            AstError::new("E_SW_PARSE", format!("{num_slots} slots > {MAX_SW_SLOTS}"))
        );
        let (frame_bytes, body) = (
            num_slots
                .checked_mul(8)
                .map(|b| b.div_ceil(16).saturating_mul(16))
                .ok_or_else(|| AstError::new("E_SW_PARSE", "frame_bytes overflow"))?,
            seq_sw_stmts(stmts),
        );
        let ssa_blake3 = compute_store_world_ssa_blake3(StoreWorldHashInputs {
            arity,
            num_slots,
            frame_bytes,
            ret_slot,
            body: &body,
            entry_pre: &self.entry_pre,
            callees: &self.callees,
            sw_callees: &self.sw_callees,
            sw_imports: &self.sw_imports,
        })?;
        Ok(StoreWorldSsaProgram {
            fn_name,
            arity,
            num_slots,
            frame_bytes,
            body,
            ret_slot,
            entry_pre: self.entry_pre,
            callees: self.callees,
            sw_callees: self.sw_callees,
            sw_imports: self.sw_imports,
            ssa_blake3,
            _def_init_checked: CheckedDefInit,
        })
    }
    fn parse_block(&mut self, mode: BlockMode) -> PRes<(Vec<S>, Option<usize>, BlockClose)> {
        let (is_top, mut stmts, mut ret_slot) = (
            mode == BlockMode::TopLevel,
            Vec::with_capacity(self.lines.len().saturating_sub(self.pos).min(64)),
            None,
        );
        while self.pos < self.lines.len() {
            let (ln, line) = self.lines[self.pos].clone();
            self.pos += 1;
            if line == "}" {
                return Ok((stmts, ret_slot, BlockClose::Brace));
            }
            if let Some(ab) = line.strip_prefix('}') {
                ensure!(
                    !is_top,
                    coded_err("E_SW_TRAILING_SOURCE", ln, format!("trailing `{line}`"))
                );
                if mode == BlockMode::IfThen {
                    if let Some(ae) = ab.trim().strip_prefix("else") {
                        if ae.trim() == "{" {
                            return Ok((stmts, ret_slot, BlockClose::ElseBrace));
                        }
                        if let Some(r) = ae
                            .strip_prefix(char::is_whitespace)
                            .and_then(|s| s.trim_start().strip_prefix("if"))
                            .and_then(|s| s.strip_prefix(char::is_whitespace))
                        {
                            return Ok((
                                stmts,
                                ret_slot,
                                BlockClose::ElseIf {
                                    rest: r.trim_start().to_string(),
                                    line_no: ln,
                                },
                            ));
                        }
                    }
                }
                return Err(perr(ln, format!("unexpected after `}}`: `{line}`")));
            }
            ensure!(
                nssa_merkle_core::check_stmt_after_ret(is_top, ret_slot.is_some()).is_ok(),
                coded_err(
                    "E_SW_UNREACHABLE_AFTER_RET",
                    ln,
                    format!("after `ret`: `{line}`")
                )
            );
            if let Some(arg) = line.strip_prefix("ret ") {
                ensure!(is_top, perr(ln, "`ret` only top level"));
                ret_slot = Some(self.op(arg, ln, &mut stmts)?);
                continue;
            }
            let stmt = self.parse_stmt_line(&line, ln, &mut stmts)?;
            stmts.push(stmt);
        }
        Err(AstError::new("E_SW_PARSE", "unexpected EOF before `}`"))
    }
    fn parse_stmt_line(&mut self, line: &str, ln: usize, stmts: &mut Vec<S>) -> PRes<S> {
        if let Some(rest) = line.strip_prefix("for ") {
            return self.parse_for_stmt(rest, ln, stmts);
        }
        if let Some(rest) = line.strip_prefix("if ") {
            return self.parse_if_stmt(rest, ln, stmts);
        }
        if let Some(arg) = line.strip_prefix("break_if ") {
            ensure!(
                self.loop_depth != 0,
                coded_err("E_SW_BREAK_OUTSIDE_LOOP", ln, "`break_if` outside loop")
            );
            return Ok(S::BreakIf {
                cond_slot: self.op(arg, ln, stmts)?,
            });
        }
        if let Some((ord, rest)) = strip_mem_order(line, "buf.store") {
            return self.parse_mem_stmt(MemAccessKind::Store, ord, rest, ln, stmts);
        }
        let (l, r) = line
            .strip_prefix("let mut ")
            .or_else(|| line.strip_prefix("set "))
            .unwrap_or(line)
            .split_once('=')
            .ok_or_else(|| perr(ln, format!("unrecognized `{line}`")))?;
        self.parse_assignment(l.trim(), r.trim(), ln, stmts)
    }
    fn parse_assignment(&mut self, lhs: &str, rhs: &str, ln: usize, stmts: &mut Vec<S>) -> PRes<S> {
        if let Some((k, rest)) = rhs
            .strip_prefix("call_sw ")
            .map(|r| (CallKind::StoreWorld, r))
            .or_else(|| rhs.strip_prefix("call ").map(|r| (CallKind::Builtin, r)))
        {
            return self.parse_call_stmt(k, lhs, rest.trim(), ln, stmts);
        }
        if let Some((ord, rest)) = strip_mem_order(rhs, "buf.load") {
            return self.parse_mem_stmt(MemAccessKind::Load(lhs), ord, rest, ln, stmts);
        }
        if let Some(rest) = rhs.strip_prefix("i64.") {
            return self.parse_i64_binop(lhs, rest, ln, stmts);
        }
        if let Some(s) = rhs
            .strip_prefix("copy ")
            .or_else(|| rhs.starts_with('%').then_some(rhs))
        {
            return Ok(S::Copy {
                src: self.lookup_var(s.trim(), ln)?,
                dst: self.define_var(lhs, ln)?,
            });
        }
        Ok(S::SetConst {
            imm: parse_u64_imm(rhs.strip_prefix("const ").map_or(rhs, str::trim), ln)?,
            dst: self.define_var(lhs, ln)?,
        })
    }
    fn parse_call_stmt(
        &mut self,
        kind: CallKind,
        lhs: &str,
        expr: &str,
        ln: usize,
        stmts: &mut Vec<S>,
    ) -> PRes<S> {
        let (kstr, miss, acode) = match kind {
            CallKind::Builtin => ("call", "E_CALL_UNKNOWN_HASH", "E_CALL_ARITY_MISMATCH"),
            CallKind::StoreWorld => (
                "call_sw",
                "E_SW_CALLEE_UNKNOWN_HASH",
                "E_SW_CALLEE_ARITY_MISMATCH",
            ),
        };
        let (hp, open, close) = nssa_parser_core::find_call_parens_and_hash(expr.as_bytes())
            .map_err(|e| match e {
                PE::MissingCallHashBinding => {
                    coded_err(miss, ln, format!("{kstr} missing `#<blake3>`"))
                }
                _ => perr(ln, format!("malformed {kstr} `{expr}`")),
            })?;
        let raw_sel = &expr[hp + 1..open];
        let (sel, args_str, mut args) = (
            match kind {
                CallKind::StoreWorld => expr[..open]
                    .trim()
                    .split_once('#')
                    .map_or(raw_sel, |(_, h)| h),
                CallKind::Builtin => raw_sel.trim(),
            },
            expr[open + 1..close].trim(),
            Vec::with_capacity(4),
        );
        if !args_str.is_empty() {
            for raw in args_str.split(',') {
                ensure!(args.len() < 4, coded_err(acode, ln, "call >4 args"));
                args.push(self.op(raw.trim(), ln, stmts)?);
            }
        }
        let idx = self.next_callee_idx();
        let (callee_idx, callee_hash) = match kind {
            CallKind::Builtin => {
                let r = self.resolver.resolve_builtin(sel, args.len(), idx)?;
                let h = r.raw_text_blake3.clone();
                (
                    intern_callee(
                        &mut self.callee_by_hash,
                        &mut self.callees,
                        h.as_str().to_string(),
                        r,
                        idx,
                    ),
                    h,
                )
            }
            CallKind::StoreWorld => {
                ensure!(!args.is_empty(), coded_err(acode, ln, "call_sw 0 args"));
                match self.resolver.resolve_sw(sel, args.len(), idx)? {
                    ResolvedSwTarget::V2Import(imp) => {
                        self.check_sw_callee(
                            imp.arity,
                            args.len(),
                            &imp.entry_pre,
                            &imp.diagnostic_label,
                            ln,
                        )?;
                        let (k, h) = (imp.import_id_hex.to_bytes_32()?, imp.import_id_hex.clone());
                        (
                            intern_callee(
                                &mut self.sw_import_by_id,
                                &mut self.sw_imports,
                                k,
                                imp,
                                idx,
                            ),
                            h,
                        )
                    }
                    ResolvedSwTarget::V1Callee(swc) => {
                        self.check_sw_callee(
                            swc.arity,
                            args.len(),
                            &swc.entry_pre,
                            &swc.canonical_name,
                            ln,
                        )?;
                        let (k, h) = (
                            (
                                swc.ssa_blake3.as_str().to_string(),
                                swc.raw_text_blake3.as_str().to_string(),
                            ),
                            swc.raw_text_blake3.clone(),
                        );
                        (
                            intern_callee(
                                &mut self.sw_callee_by_hash,
                                &mut self.sw_callees,
                                k,
                                swc,
                                idx,
                            ),
                            h,
                        )
                    }
                }
            }
        };
        let dst = self.define_var(lhs, ln)?;
        Ok(match kind {
            CallKind::Builtin => S::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            },
            CallKind::StoreWorld => S::CallSW {
                dst,
                callee_idx,
                callee_hash,
                args,
            },
        })
    }
    fn parse_mem_stmt(
        &mut self,
        access: MemAccessKind<'_>,
        order: ByteOrder,
        rest: &str,
        ln: usize,
        stmts: &mut Vec<S>,
    ) -> PRes<S> {
        let (rc, rest) = rest
            .strip_prefix("volatile.")
            .map_or((MemRegionClass::Ram, rest), |a| {
                (MemRegionClass::MmioVolatile, a)
            });
        let (w, ops) = rest
            .split_once(char::is_whitespace)
            .ok_or_else(|| perr(ln, format!("invalid mem op `{rest}`")))?;
        let (p, w): (Vec<&str>, &str) = (ops.split(',').collect(), w.trim());
        let exp = match access {
            MemAccessKind::Load(_) => 2,
            MemAccessKind::Store => 3,
        };
        ensure!(
            p.len() == exp,
            perr(ln, format!("buf mem op expects {exp} ops"))
        );
        let (base, idx) = (self.op(p[0], ln, stmts)?, self.op(p[1], ln, stmts)?);
        match access {
            MemAccessKind::Load(lhs) => {
                let width = LoadWidth::parse_tok(w)
                    .ok_or_else(|| perr(ln, format!("bad load width `{w}`")))?;
                let dst = self.define_var(lhs, ln)?;
                Ok(match order {
                    ByteOrder::BigEndian => S::LoadBE {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    },
                    ByteOrder::LittleEndian => S::Load {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    },
                })
            }
            MemAccessKind::Store => {
                let width = StoreWidth::parse_tok(w)
                    .ok_or_else(|| perr(ln, format!("bad store width `{w}`")))?;
                let val = self.op(p[2], ln, stmts)?;
                Ok(match order {
                    ByteOrder::BigEndian => S::StoreBE {
                        rc,
                        width,
                        base,
                        idx,
                        val,
                    },
                    ByteOrder::LittleEndian => S::Store {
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
    fn parse_i64_binop(
        &mut self,
        lhs_var: &str,
        rest: &str,
        ln: usize,
        stmts: &mut Vec<S>,
    ) -> PRes<S> {
        use ScalarBinOp::*;
        const FWD: &[(&str, ScalarBinOp)] = &[
            ("add", Add),
            ("sub", Sub),
            ("mul", Mul),
            ("and", Band),
            ("or", Bor),
            ("xor", Bxor),
            ("shl", Shl),
            ("shr", Shr),
            ("eq", Eq),
            ("ne", Ne),
            ("ult", Ult),
            ("ule", Ule),
            ("lt", Slt),
            ("slt", Slt),
            ("le", Sle),
            ("sle", Sle),
        ];
        const REV: &[(&str, ScalarBinOp)] = &[
            ("ugt", Ult),
            ("uge", Ule),
            ("gt", Slt),
            ("sgt", Slt),
            ("ge", Sle),
            ("sge", Sle),
        ];
        let (op_name, ops) = rest
            .split_once(char::is_whitespace)
            .ok_or_else(|| perr(ln, format!("invalid `i64.{rest}`")))?;
        let (p, k): (Vec<&str>, &str) = (ops.split(',').collect(), op_name.trim());
        ensure!(p.len() == 2, perr(ln, format!("`i64.{k}` expects 2 ops")));
        let (mut lhs, mut rhs) = (self.op(p[0], ln, stmts)?, self.op(p[1], ln, stmts)?);
        let op = if let Some(&(_, op)) = FWD.iter().find(|&&(n, _)| n == k) {
            op
        } else if let Some(&(_, op)) = REV.iter().find(|&&(n, _)| n == k) {
            core::mem::swap(&mut lhs, &mut rhs);
            op
        } else {
            return Err(perr(ln, format!("unsupported `i64.{k}`")));
        };
        Ok(S::BinOp {
            op,
            dst: self.define_var(lhs_var, ln)?,
            lhs,
            rhs,
        })
    }
    fn with_nested_depth<T>(&mut self, ln: usize, f: impl FnOnce(&mut Self) -> PRes<T>) -> PRes<T> {
        self.nesting_depth = nssa_merkle_core::check_enter_nesting_depth(self.nesting_depth)
            .map_err(|_| depth_err(ln))?;
        let res = f(self);
        self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth);
        res
    }
    fn parse_if_stmt(&mut self, rest: &str, ln: usize, outer: &mut Vec<S>) -> PRes<S> {
        let cond = self.op(
            rest.strip_suffix('{')
                .ok_or_else(|| perr(ln, "`if` must end `{`"))?
                .trim(),
            ln,
            outer,
        )?;
        self.with_nested_depth(ln, |p| {
            let ((pre_def, pre_bits), (then_stmts, _, close)) = (
                (p.defined.clone(), p.def_init_bits),
                p.parse_block(BlockMode::IfThen)?,
            );
            let (then_def, then_bits) = (p.defined.clone(), p.def_init_bits);
            p.defined = pre_def;
            p.def_init_bits = pre_bits;
            let else_stmts = match close {
                BlockClose::Brace => None,
                BlockClose::ElseBrace => Some(p.parse_block(BlockMode::ClosedOnly)?.0),
                BlockClose::ElseIf {
                    rest: r,
                    line_no: eln,
                } => {
                    let mut v = Vec::new();
                    let n = p.parse_if_stmt(&r, eln, &mut v)?;
                    v.push(n);
                    Some(v)
                }
            };
            let else_body = match else_stmts {
                None => S::Nop,
                Some(es) => {
                    p.defined = then_def.intersection(&p.defined).cloned().collect();
                    seq_sw_stmts(es)
                }
            };
            p.def_init_bits = join_def_init_bits(then_bits, p.def_init_bits, p.nesting_depth, ln)?;
            Ok(S::IfNz {
                cond,
                then_body: Box::new(seq_sw_stmts(then_stmts)),
                else_body: Box::new(else_body),
            })
        })
    }
    fn parse_for_stmt(&mut self, rest: &str, ln: usize, outer: &mut Vec<S>) -> PRes<S> {
        let (iter_raw, range_raw) = rest
            .strip_suffix('{')
            .ok_or_else(|| perr(ln, "`for` must end `{`"))?
            .trim()
            .split_once(" in ")
            .ok_or_else(|| perr(ln, "expected `for %i in 0..<n> {`"))?;
        let count_slot = self.op(
            range_raw
                .trim()
                .strip_prefix("0..")
                .ok_or_else(|| perr(ln, format!("`for` range `{range_raw}`")))?
                .trim(),
            ln,
            outer,
        )?;
        let (pre_def, pre_bits) = (self.defined.clone(), self.def_init_bits);
        let iter_slot = self.define_var(iter_raw.trim(), ln)?;
        if iter_slot == count_slot {
            self.defined = pre_def;
            self.def_init_bits = pre_bits;
            return Err(perr(ln, "`for` iter == count"));
        }
        let (body_stmts, _, _) = self.with_nested_depth(ln, |p| {
            p.loop_depth += 1;
            let r = p.parse_block(BlockMode::ClosedOnly);
            p.loop_depth -= 1;
            r
        })?;
        let out_bits = self.def_init_bits;
        self.defined = pre_def;
        self.def_init_bits = join_def_init_bits(out_bits, pre_bits, self.nesting_depth, ln)?;
        Ok(S::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(seq_sw_stmts(body_stmts)),
        })
    }
}
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(
    src: &str,
    resolver: &R,
) -> Result<StoreWorldSsaProgram, AstError> {
    if let Err(err) =
        nssa_parser_core::validate_nssa_source_envelope(src.as_bytes(), MAX_STORE_WORLD_SSA_BYTES)
            .and_then(|()| {
                nssa_parser_core::validate_nssa_source_structure(src.as_bytes()).map(|_| ())
            })
    {
        return Err(AstError::new(
            match err {
                PE::TrailingSource => "E_SW_TRAILING_SOURCE",
                PE::NestingDepthExceeded => "E_SW_NESTING_TOO_DEEP",
                PE::UnreachableAfterRet => "E_SW_UNREACHABLE_AFTER_RET",
                PE::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP",
                _ => "E_SW_PARSE",
            },
            format!("StoreWorld .nssa Verus check failed: {err:?}"),
        ));
    }
    SwParser::new(src, resolver).parse_program()
}
pub fn parse_store_world_ssa(src: &str) -> Result<StoreWorldSsaProgram, AstError> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}
