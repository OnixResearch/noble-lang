#![forbid(unsafe_code)]
use crate::{
    ast::{
        ensure, AstError, ByteOrder, CallKind, CalleeLookup, CheckedDefInit, EmptyCalleeResolver,
        LoadWidth, MemRegionClass, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport,
        ResolvedSwTarget, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
        StoreWorldStmt, WritableTableExtent, MAX_STORE_WORLD_SSA_BYTES, MAX_SW_NESTING_DEPTH,
        MAX_SW_SLOTS,
    },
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
    tcb_parsers::nssa_parser_core::{self, NssaParserCoreError},
};
fn parse_err(line_no: usize, msg: impl fmt::Display) -> AstError {
    AstError::new("E_SW_PARSE", format!("line {line_no}: {msg}"))
}
pub fn coded_err(code: &str, line_no: usize, msg: impl fmt::Display) -> AstError {
    AstError::new(code, format!("line {line_no}: {msg}"))
}
fn seq_sw_stmts_fuel(fuel: usize, stmts: &[StoreWorldStmt]) -> StoreWorldStmt {
    match stmts {
        [] => StoreWorldStmt::Nop,
        [s] => s.clone(),
        _ if fuel == 0 => stmts[1..].iter().fold(stmts[0].clone(), |a, s| {
            StoreWorldStmt::Pair(Box::new(a), Box::new(s.clone()))
        }),
        _ => {
            let m = stmts.len() / 2;
            StoreWorldStmt::Pair(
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
            parse_err(
                line_no,
                if matches!(e, NssaParserCoreError::MissingVarPrefix) {
                    format!("expected `%`, got `{t}`")
                } else {
                    format!("invalid var `{t}`")
                },
            )
        })
}
pub fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, AstError> {
    nssa_parser_core::parse_nssa_u64_imm(tok.as_bytes()).map_err(|e| {
        parse_err(
            line_no,
            if matches!(e, NssaParserCoreError::LeadingPlusForbidden) {
                format!("leading `+` in `{tok}`")
            } else {
                format!("invalid imm `{tok}`")
            },
        )
    })
}
fn parse_arg_idx(tok: &str, line_no: usize) -> Result<usize, AstError> {
    let s = tok.trim().replace('_', "");
    ensure!(
        !s.starts_with('-') && !s.starts_with('+'),
        parse_err(line_no, format!("negative @pre arg `{tok}`"))
    );
    usize::try_from(parse_u64_imm(&s, line_no)?)
        .ok()
        .filter(|&v| v < 4)
        .ok_or_else(|| parse_err(line_no, format!("@pre arg `{tok}` OOB")))
}
fn check_lt_2p62(val: u64, label: &str, line_no: usize) -> Result<(), AstError> {
    ensure!(
        val < (1u64 << 62),
        parse_err(line_no, format!("{label} {val} >= 2^62"))
    );
    Ok(())
}
fn join_def_init_bits(
    then_b: NssaDefInitBitset,
    else_b: NssaDefInitBitset,
    depth: usize,
    line_no: usize,
) -> Result<NssaDefInitBitset, AstError> {
    let d = u8::try_from(depth).map_err(|_| {
        coded_err(
            "E_SW_NESTING_TOO_DEEP",
            line_no,
            format!("depth > {MAX_SW_NESTING_DEPTH}"),
        )
    })?;
    let mut out = nssa_merkle_core::def_init_empty();
    for w in 0..NSSA_DEF_INIT_WORDS {
        out.words[w] = verify_ssa_branch_definit_join(
            then_b.words[w],
            else_b.words[w],
            d,
            MAX_SSA_NESTING_DEPTH,
        )
        .map_err(|_| {
            coded_err(
                "E_SW_NESTING_TOO_DEEP",
                line_no,
                format!("depth > {MAX_SW_NESTING_DEPTH}"),
            )
        })?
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
    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        let slot = match self.slots.get(&key) {
            Some(&s) => s,
            None => {
                let s = self.alloc_temp_slot();
                self.slots.insert(key.clone(), s);
                s
            }
        };
        if slot < NSSA_MAX_SLOTS {
            let (w, b) = (slot / 64, (slot % 64) as u8);
            self.def_init_bits.words[w] =
                verify_ssa_definit_step(self.def_init_bits.words[w], 0, b)
                    .map_err(|_| parse_err(line_no, format!("slot {slot} > {NSSA_MAX_SLOTS}")))?;
        }
        self.defined.insert(key);
        Ok(slot)
    }
    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        let slot = self
            .defined
            .contains(&key)
            .then(|| self.slots.get(&key).copied())
            .flatten()
            .ok_or_else(|| coded_err("E_SW_UNINIT_VAR", line_no, format!("unassigned `{name}`")))?;
        if slot < NSSA_MAX_SLOTS {
            let (w, b) = (slot / 64, (slot % 64) as u8);
            verify_ssa_definit_step(self.def_init_bits.words[w], 1u64 << u64::from(b), b).map_err(
                |_| coded_err("E_SW_UNINIT_VAR", line_no, format!("unassigned `{name}`")),
            )?;
        }
        Ok(slot)
    }
    fn resolve_operand(
        &mut self,
        tok: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<usize, AstError> {
        let t = tok.trim();
        if t.starts_with('%') {
            return self.lookup_var(t, line_no);
        }
        let (imm, tmp) = (parse_u64_imm(t, line_no)?, self.alloc_temp_slot());
        stmts.push(StoreWorldStmt::SetConst { dst: tmp, imm });
        Ok(tmp)
    }
    fn check_sw_callee(
        &self,
        exp_arity: usize,
        arity: usize,
        pre: &StoreWorldEntryPre,
        label: &str,
        line_no: usize,
    ) -> Result<(), AstError> {
        ensure!(
            exp_arity == arity,
            coded_err(
                "E_SW_CALLEE_ARITY_MISMATCH",
                line_no,
                format!("`call_sw` `{label}` arity {arity} != {exp_arity}")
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
                line_no,
                format!("mutating `call_sw` `{label}` unbacked")
            )
        );
        Ok(())
    }
    fn parse_pre_directive(
        ep: &mut StoreWorldEntryPre,
        rest: &str,
        line_no: usize,
    ) -> Result<(), AstError> {
        let t: Vec<&str> = rest.split_whitespace().collect();
        let &kind = t
            .first()
            .ok_or_else(|| parse_err(line_no, "empty `@pre`"))?;
        let (req, arg, imm) = (
            |n| {
                ensure!(
                    t.len() == n,
                    parse_err(line_no, format!("`@pre {kind}` expects {n}"))
                );
                Ok(())
            },
            |i: usize| parse_arg_idx(t[i], line_no),
            |i: usize| parse_u64_imm(t[i], line_no),
        );
        match kind {
            "readable_const" | "writable_const" => {
                req(3)?;
                let (a, n) = (arg(1)?, imm(2)?);
                check_lt_2p62(n, kind, line_no)?;
                if kind == "readable_const" {
                    ep.readable_const.push((a, n));
                } else {
                    ep.writable_const.push((a, n));
                }
            }
            "readable_slice" => {
                req(4)?;
                let (p, l, m) = (arg(1)?, arg(2)?, imm(3)?);
                check_lt_2p62(m, kind, line_no)?;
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
                ensure!(lo <= hi, parse_err(line_no, "arg_bounds lo > hi"));
                ep.arg_bounds.push((a, lo, hi));
            }
            "has_world_token" => {
                req(2)?;
                ep.has_world_token = match t[1] {
                    "true" => true,
                    "false" => false,
                    o => return Err(parse_err(line_no, format!("bad bool `{o}`"))),
                };
            }
            o => return Err(parse_err(line_no, format!("unsupported `@pre` `{o}`"))),
        }
        Ok(())
    }
    fn parse_fn_header(&mut self) -> Result<(String, usize), AstError> {
        let (line_no, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| AstError::new("E_SW_PARSE", "empty .nssa"))?;
        self.pos += 1;
        let rest = header
            .strip_prefix("fn ")
            .ok_or_else(|| parse_err(line_no, "expected `fn ...`"))?;
        let (open, close) = (
            rest.find('(')
                .ok_or_else(|| parse_err(line_no, "missing `(`"))?,
            rest.find(')')
                .ok_or_else(|| parse_err(line_no, "missing `)`"))?,
        );
        ensure!(close >= open, parse_err(line_no, "malformed params"));
        let (raw_fn, (ret_part, trailing)) = (
            rest[..open].trim(),
            rest[close + 1..]
                .trim()
                .split_once('{')
                .ok_or_else(|| parse_err(line_no, "fn must end `{`"))?,
        );
        nssa_parser_core::check_nssa_ident_and_nesting_depth(
            raw_fn.as_bytes(),
            self.nesting_depth,
            trailing.as_bytes(),
        )
        .map_err(|e| {
            if matches!(e, NssaParserCoreError::NestingDepthExceeded) {
                coded_err(
                    "E_SW_NESTING_TOO_DEEP",
                    line_no,
                    format!("depth > {MAX_SW_NESTING_DEPTH}"),
                )
            } else {
                parse_err(line_no, format!("bad fn `{raw_fn}`"))
            }
        })?;
        ensure!(
            ret_part.trim().strip_prefix("->").map(str::trim) == Some("i64"),
            parse_err(line_no, "must return `-> i64`")
        );
        let params_str = rest[open + 1..close].trim();
        ensure!(
            !params_str.is_empty(),
            parse_err(line_no, "need 1..4 params")
        );
        let (mut arity, mut is_buf) = (0usize, [false; 4]);
        for (i, raw_p) in params_str.split(',').enumerate() {
            ensure!(i < 4, parse_err(line_no, "ABI <= 4 params"));
            arity = i + 1;
            let p = raw_p.trim();
            let (buf, name) = if let Some(n) =
                p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf "))
            {
                (true, n.trim())
            } else if let Some((v, _)) = p.split_once(':').filter(|(_, ty)| ty.trim() == "i64") {
                (false, v.trim())
            } else {
                return Err(parse_err(line_no, format!("bad param `{p}`")));
            };
            is_buf[i] = buf;
            let vn = validate_var_name(name, line_no)?;
            ensure!(
                self.slots.insert(vn.clone(), i).is_none(),
                parse_err(line_no, format!("dup param `{vn}`"))
            );
            self.defined.insert(vn);
        }
        verify_ssa_buffers_first_abi(&is_buf[..arity]).map_err(|_| {
            coded_err(
                "E_ABI_INTERLEAVED_PARAMS",
                line_no,
                "buffer params must precede scalar params",
            )
        })?;
        nssa_parser_core::check_nssa_block_param_bounds(arity, self.nesting_depth)
            .map_err(|_| parse_err(line_no, "bad param count"))?;
        self.def_init_bits = nssa_merkle_core::def_init_from_arity(arity)
            .map_err(|_| parse_err(line_no, "bad param count"))?;
        Ok((raw_fn.to_string(), arity))
    }
    fn parse_program(&mut self) -> Result<StoreWorldSsaProgram, AstError> {
        let mut entry_pre = StoreWorldEntryPre::default();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?;
                self.pos += 1;
            } else {
                ensure!(line != "@pre", parse_err(line_no, "empty `@pre`"));
                break;
            }
        }
        self.entry_pre = entry_pre.clone();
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
            entry_pre: &entry_pre,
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
            entry_pre,
            callees: self.callees.clone(),
            sw_callees: self.sw_callees.clone(),
            sw_imports: self.sw_imports.clone(),
            ssa_blake3,
            _def_init_checked: CheckedDefInit,
        })
    }
    fn parse_block(
        &mut self,
        mode: BlockMode,
    ) -> Result<(Vec<StoreWorldStmt>, Option<usize>, BlockClose), AstError> {
        let (is_top, mut stmts, mut ret_slot) = (
            mode == BlockMode::TopLevel,
            Vec::with_capacity(self.lines.len().saturating_sub(self.pos).min(64)),
            None,
        );
        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos += 1;
            if line == "}" {
                return Ok((stmts, ret_slot, BlockClose::Brace));
            }
            if let Some(ab) = line.strip_prefix('}') {
                ensure!(
                    !is_top,
                    coded_err(
                        "E_SW_TRAILING_SOURCE",
                        line_no,
                        format!("trailing `{line}`")
                    )
                );
                if mode == BlockMode::IfThen {
                    if let Some(ae) = ab.trim().strip_prefix("else") {
                        if ae.trim() == "{" {
                            return Ok((stmts, ret_slot, BlockClose::ElseBrace));
                        }
                        if let Some(r) = ae
                            .strip_prefix(char::is_whitespace)
                            .map(str::trim_start)
                            .and_then(|s| s.strip_prefix("if"))
                            .and_then(|s| s.strip_prefix(char::is_whitespace))
                        {
                            return Ok((
                                stmts,
                                ret_slot,
                                BlockClose::ElseIf {
                                    rest: r.trim_start().to_string(),
                                    line_no,
                                },
                            ));
                        }
                    }
                }
                return Err(parse_err(
                    line_no,
                    format!("unexpected after `}}`: `{line}`"),
                ));
            }
            ensure!(
                nssa_merkle_core::check_stmt_after_ret(is_top, ret_slot.is_some()).is_ok(),
                coded_err(
                    "E_SW_UNREACHABLE_AFTER_RET",
                    line_no,
                    format!("after `ret`: `{line}`")
                )
            );
            if let Some(arg) = line.strip_prefix("ret ") {
                ensure!(is_top, parse_err(line_no, "`ret` only top level"));
                ret_slot = Some(self.resolve_operand(arg, line_no, &mut stmts)?);
                continue;
            }
            let stmt = if let Some(rest) = line.strip_prefix("for ") {
                self.parse_for_stmt(rest, line_no, &mut stmts)?
            } else if let Some(rest) = line.strip_prefix("if ") {
                self.parse_if_stmt(rest, line_no, &mut stmts)?
            } else if let Some(arg) = line.strip_prefix("break_if ") {
                ensure!(
                    self.loop_depth != 0,
                    coded_err(
                        "E_SW_BREAK_OUTSIDE_LOOP",
                        line_no,
                        "`break_if` outside loop"
                    )
                );
                StoreWorldStmt::BreakIf {
                    cond_slot: self.resolve_operand(arg, line_no, &mut stmts)?,
                }
            } else if let Some(rest) = line.strip_prefix("buf.store_be.") {
                self.parse_mem_stmt(
                    MemAccessKind::Store,
                    ByteOrder::BigEndian,
                    rest,
                    line_no,
                    &mut stmts,
                )?
            } else if let Some(rest) = line.strip_prefix("buf.store.") {
                self.parse_mem_stmt(
                    MemAccessKind::Store,
                    ByteOrder::LittleEndian,
                    rest,
                    line_no,
                    &mut stmts,
                )?
            } else {
                let (l, r) = line
                    .strip_prefix("let mut ")
                    .or_else(|| line.strip_prefix("set "))
                    .unwrap_or(&line)
                    .split_once('=')
                    .ok_or_else(|| parse_err(line_no, format!("unrecognized `{line}`")))?;
                self.parse_assignment(l.trim(), r.trim(), line_no, &mut stmts)?
            };
            stmts.push(stmt);
        }
        Err(AstError::new("E_SW_PARSE", "unexpected EOF before `}`"))
    }
    fn parse_assignment(
        &mut self,
        lhs: &str,
        rhs: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, AstError> {
        if let Some(rest) = rhs.strip_prefix("call_sw ") {
            self.parse_call_stmt(CallKind::StoreWorld, lhs, rest.trim(), line_no, stmts)
        } else if let Some(rest) = rhs.strip_prefix("call ") {
            self.parse_call_stmt(CallKind::Builtin, lhs, rest.trim(), line_no, stmts)
        } else if let Some(rest) = rhs.strip_prefix("buf.load_be.") {
            self.parse_mem_stmt(
                MemAccessKind::Load(lhs),
                ByteOrder::BigEndian,
                rest,
                line_no,
                stmts,
            )
        } else if let Some(rest) = rhs.strip_prefix("buf.load.") {
            self.parse_mem_stmt(
                MemAccessKind::Load(lhs),
                ByteOrder::LittleEndian,
                rest,
                line_no,
                stmts,
            )
        } else if let Some(rest) = rhs.strip_prefix("i64.") {
            self.parse_i64_binop(lhs, rest, line_no, stmts)
        } else if let Some(s) = rhs
            .strip_prefix("copy ")
            .or_else(|| rhs.starts_with('%').then_some(rhs))
        {
            Ok(StoreWorldStmt::Copy {
                src: self.lookup_var(s.trim(), line_no)?,
                dst: self.define_var(lhs, line_no)?,
            })
        } else {
            Ok(StoreWorldStmt::SetConst {
                imm: parse_u64_imm(rhs.strip_prefix("const ").map_or(rhs, str::trim), line_no)?,
                dst: self.define_var(lhs, line_no)?,
            })
        }
    }
    fn parse_call_stmt(
        &mut self,
        kind: CallKind,
        lhs: &str,
        expr: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, AstError> {
        let (kstr, miss, acode) = match kind {
            CallKind::Builtin => ("call", "E_CALL_UNKNOWN_HASH", "E_CALL_ARITY_MISMATCH"),
            CallKind::StoreWorld => (
                "call_sw",
                "E_SW_CALLEE_UNKNOWN_HASH",
                "E_SW_CALLEE_ARITY_MISMATCH",
            ),
        };
        let (hp, open, close) = nssa_parser_core::find_call_parens_and_hash(expr.as_bytes())
            .map_err(|e| {
                if matches!(e, NssaParserCoreError::MissingCallHashBinding) {
                    coded_err(miss, line_no, format!("{kstr} missing `#<blake3>`"))
                } else {
                    parse_err(line_no, format!("malformed {kstr} `{expr}`"))
                }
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
                ensure!(args.len() < 4, coded_err(acode, line_no, "call >4 args"));
                args.push(self.resolve_operand(raw.trim(), line_no, stmts)?);
            }
        }
        let idx = self.next_callee_idx();
        match kind {
            CallKind::Builtin => {
                let r = self.resolver.resolve_builtin(sel, args.len(), idx)?;
                let h = r.raw_text_blake3.clone();
                let callee_idx = *self
                    .callee_by_hash
                    .entry(h.as_str().to_string())
                    .or_insert_with(|| {
                        self.callees.push(r);
                        idx
                    });
                Ok(StoreWorldStmt::Call {
                    dst: self.define_var(lhs, line_no)?,
                    callee_idx,
                    callee_hash: h,
                    args,
                })
            }
            CallKind::StoreWorld => {
                ensure!(
                    !args.is_empty(),
                    coded_err(acode, line_no, "call_sw 0 args")
                );
                let (callee_idx, callee_hash) =
                    match self.resolver.resolve_sw(sel, args.len(), idx)? {
                        ResolvedSwTarget::V2Import(imp) => {
                            self.check_sw_callee(
                                imp.arity,
                                args.len(),
                                &imp.entry_pre,
                                &imp.diagnostic_label,
                                line_no,
                            )?;
                            let (k, h) =
                                (imp.import_id_hex.to_bytes_32()?, imp.import_id_hex.clone());
                            (
                                *self.sw_import_by_id.entry(k).or_insert_with(|| {
                                    self.sw_imports.push(imp);
                                    idx
                                }),
                                h,
                            )
                        }
                        ResolvedSwTarget::V1Callee(swc) => {
                            self.check_sw_callee(
                                swc.arity,
                                args.len(),
                                &swc.entry_pre,
                                &swc.canonical_name,
                                line_no,
                            )?;
                            let (k, h) = (
                                (
                                    swc.ssa_blake3.as_str().to_string(),
                                    swc.raw_text_blake3.as_str().to_string(),
                                ),
                                swc.raw_text_blake3.clone(),
                            );
                            (
                                *self.sw_callee_by_hash.entry(k).or_insert_with(|| {
                                    self.sw_callees.push(swc);
                                    idx
                                }),
                                h,
                            )
                        }
                    };
                Ok(StoreWorldStmt::CallSW {
                    dst: self.define_var(lhs, line_no)?,
                    callee_idx,
                    callee_hash,
                    args,
                })
            }
        }
    }
    fn parse_mem_stmt(
        &mut self,
        access: MemAccessKind<'_>,
        order: ByteOrder,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, AstError> {
        let (rc, rest) = rest
            .strip_prefix("volatile.")
            .map_or((MemRegionClass::Ram, rest), |a| {
                (MemRegionClass::MmioVolatile, a)
            });
        let (w, ops) = rest
            .split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid mem op `{rest}`")))?;
        let (p, w): (Vec<&str>, &str) = (ops.split(',').collect(), w.trim());
        match access {
            MemAccessKind::Load(lhs) => {
                ensure!(
                    p.len() == 2,
                    parse_err(line_no, "buf.load expects `<base>, <idx>`")
                );
                let width = LoadWidth::parse_tok(w)
                    .ok_or_else(|| parse_err(line_no, format!("bad load width `{w}`")))?;
                let (base, idx, dst) = (
                    self.resolve_operand(p[0], line_no, stmts)?,
                    self.resolve_operand(p[1], line_no, stmts)?,
                    self.define_var(lhs, line_no)?,
                );
                Ok(match order {
                    ByteOrder::BigEndian => StoreWorldStmt::LoadBE {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    },
                    ByteOrder::LittleEndian => StoreWorldStmt::Load {
                        rc,
                        width,
                        dst,
                        base,
                        idx,
                    },
                })
            }
            MemAccessKind::Store => {
                ensure!(
                    p.len() == 3,
                    parse_err(line_no, "buf.store expects `<base>, <idx>, <val>`")
                );
                let width = StoreWidth::parse_tok(w)
                    .ok_or_else(|| parse_err(line_no, format!("bad store width `{w}`")))?;
                let (base, idx, val) = (
                    self.resolve_operand(p[0], line_no, stmts)?,
                    self.resolve_operand(p[1], line_no, stmts)?,
                    self.resolve_operand(p[2], line_no, stmts)?,
                );
                Ok(match order {
                    ByteOrder::BigEndian => StoreWorldStmt::StoreBE {
                        rc,
                        width,
                        base,
                        idx,
                        val,
                    },
                    ByteOrder::LittleEndian => StoreWorldStmt::Store {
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
        line_no: usize,
        stmts: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, AstError> {
        const OPS: &[(&str, ScalarBinOp, bool)] = &[
            ("add", ScalarBinOp::Add, false),
            ("sub", ScalarBinOp::Sub, false),
            ("mul", ScalarBinOp::Mul, false),
            ("and", ScalarBinOp::Band, false),
            ("or", ScalarBinOp::Bor, false),
            ("xor", ScalarBinOp::Bxor, false),
            ("shl", ScalarBinOp::Shl, false),
            ("shr", ScalarBinOp::Shr, false),
            ("eq", ScalarBinOp::Eq, false),
            ("ne", ScalarBinOp::Ne, false),
            ("ult", ScalarBinOp::Ult, false),
            ("ule", ScalarBinOp::Ule, false),
            ("ugt", ScalarBinOp::Ult, true),
            ("uge", ScalarBinOp::Ule, true),
            ("lt", ScalarBinOp::Slt, false),
            ("slt", ScalarBinOp::Slt, false),
            ("le", ScalarBinOp::Sle, false),
            ("sle", ScalarBinOp::Sle, false),
            ("gt", ScalarBinOp::Slt, true),
            ("sgt", ScalarBinOp::Slt, true),
            ("ge", ScalarBinOp::Sle, true),
            ("sge", ScalarBinOp::Sle, true),
        ];
        let (op_name, ops) = rest
            .split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid `i64.{rest}`")))?;
        let p: Vec<&str> = ops.split(',').collect();
        ensure!(
            p.len() == 2,
            parse_err(line_no, format!("`i64.{op_name}` expects 2 ops"))
        );
        let ((lhs, rhs), &(_, op, swap)) = (
            (
                self.resolve_operand(p[0], line_no, stmts)?,
                self.resolve_operand(p[1], line_no, stmts)?,
            ),
            OPS.iter()
                .find(|&&(k, _, _)| k == op_name.trim())
                .ok_or_else(|| parse_err(line_no, format!("unsupported `i64.{op_name}`")))?,
        );
        let (lhs, rhs) = if swap { (rhs, lhs) } else { (lhs, rhs) };
        Ok(StoreWorldStmt::BinOp {
            op,
            dst: self.define_var(lhs_var, line_no)?,
            lhs,
            rhs,
        })
    }
    fn with_nested_depth<T>(
        &mut self,
        line_no: usize,
        f: impl FnOnce(&mut Self) -> Result<T, AstError>,
    ) -> Result<T, AstError> {
        self.nesting_depth = nssa_merkle_core::check_enter_nesting_depth(self.nesting_depth)
            .map_err(|_| {
                coded_err(
                    "E_SW_NESTING_TOO_DEEP",
                    line_no,
                    format!("depth > {MAX_SW_NESTING_DEPTH}"),
                )
            })?;
        let res = f(self);
        self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth);
        res
    }
    fn parse_if_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, AstError> {
        let cond = self.resolve_operand(
            rest.strip_suffix('{')
                .ok_or_else(|| parse_err(line_no, "`if` must end `{`"))?
                .trim(),
            line_no,
            outer,
        )?;
        self.with_nested_depth(line_no, |p| {
            let ((pre_def, pre_bits), (then_stmts, _, close)) = (
                (p.defined.clone(), p.def_init_bits),
                p.parse_block(BlockMode::IfThen)?,
            );
            let (then_def, then_bits) = (p.defined.clone(), p.def_init_bits);
            p.defined = pre_def;
            p.def_init_bits = pre_bits;
            let else_body = match close {
                BlockClose::Brace => {
                    p.def_init_bits =
                        join_def_init_bits(then_bits, pre_bits, p.nesting_depth, line_no)?;
                    StoreWorldStmt::Nop
                }
                BlockClose::ElseBrace
                | BlockClose::ElseIf {
                    rest: _,
                    line_no: _,
                } => {
                    let es = match close {
                        BlockClose::ElseBrace => p.parse_block(BlockMode::ClosedOnly)?.0,
                        BlockClose::ElseIf {
                            rest: r,
                            line_no: ln,
                        } => {
                            let mut v = Vec::new();
                            let n = p.parse_if_stmt(&r, ln, &mut v)?;
                            v.push(n);
                            v
                        }
                        BlockClose::Brace => Vec::new(),
                    };
                    p.defined = then_def.intersection(&p.defined).cloned().collect();
                    p.def_init_bits =
                        join_def_init_bits(then_bits, p.def_init_bits, p.nesting_depth, line_no)?;
                    seq_sw_stmts(es)
                }
            };
            Ok(StoreWorldStmt::IfNz {
                cond,
                then_body: Box::new(seq_sw_stmts(then_stmts)),
                else_body: Box::new(else_body),
            })
        })
    }
    fn parse_for_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer: &mut Vec<StoreWorldStmt>,
    ) -> Result<StoreWorldStmt, AstError> {
        let (iter_raw, range_raw) = rest
            .strip_suffix('{')
            .ok_or_else(|| parse_err(line_no, "`for` must end `{`"))?
            .trim()
            .split_once(" in ")
            .ok_or_else(|| parse_err(line_no, "expected `for %i in 0..<n> {`"))?;
        let count_slot = self.resolve_operand(
            range_raw
                .trim()
                .strip_prefix("0..")
                .ok_or_else(|| parse_err(line_no, format!("`for` range `{range_raw}`")))?
                .trim(),
            line_no,
            outer,
        )?;
        let (pre_def, pre_bits) = (self.defined.clone(), self.def_init_bits);
        let iter_slot = self.define_var(iter_raw.trim(), line_no)?;
        if iter_slot == count_slot {
            self.defined = pre_def;
            self.def_init_bits = pre_bits;
            return Err(parse_err(line_no, "`for` iter == count"));
        }
        let (body_stmts, _, _) = self.with_nested_depth(line_no, |p| {
            p.loop_depth += 1;
            let r = p.parse_block(BlockMode::ClosedOnly);
            p.loop_depth -= 1;
            r
        })?;
        let out_bits = self.def_init_bits;
        self.defined = pre_def;
        self.def_init_bits = join_def_init_bits(out_bits, pre_bits, self.nesting_depth, line_no)?;
        Ok(StoreWorldStmt::ForLoop {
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
                NssaParserCoreError::TrailingSource => "E_SW_TRAILING_SOURCE",
                NssaParserCoreError::NestingDepthExceeded => "E_SW_NESTING_TOO_DEEP",
                NssaParserCoreError::UnreachableAfterRet => "E_SW_UNREACHABLE_AFTER_RET",
                NssaParserCoreError::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP",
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
