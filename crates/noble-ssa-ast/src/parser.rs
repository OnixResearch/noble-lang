#![forbid(unsafe_code)]
//! Deterministic `.nssa` `StoreWorld` parser (`parse_store_world_ssa`).

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::nssa_merkle_core::{self, NssaDefInitBitset, NSSA_MAX_SLOTS};
use noble_pcc_elf_core::tcb_parsers::nssa_parser_core::{self, NssaParserCoreError};
use crate::ast::{
    ensure, AstError, Blake3Hex, ByteOrder, CalleeLookup, CheckedDefInit, EmptyCalleeResolver, LoadWidth,
    MemRegionClass, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport, ResolvedSwTarget, ScalarBinOp,
    StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent,
    MAX_STORE_WORLD_SSA_BYTES, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS,
};
use crate::merkle::{compute_store_world_ssa_blake3, StoreWorldHashInputs};

fn parse_err(line_no: usize, msg: impl fmt::Display) -> AstError { AstError::new("E_SW_PARSE", format!("line {line_no}: {msg}")) }
pub fn coded_err(code: &str, line_no: usize, msg: impl fmt::Display) -> AstError { AstError::new(code, format!("line {line_no}: {msg}")) }
fn seq_sw_stmts_fuel(fuel: usize, stmts: &[StoreWorldStmt]) -> StoreWorldStmt {
    match stmts {
        [] => StoreWorldStmt::Nop, [s] => s.clone(),
        _ if fuel == 0 => stmts[1..].iter().fold(stmts[0].clone(), |acc, s| StoreWorldStmt::Pair(Box::new(acc), Box::new(s.clone()))),
        _ => { let m = stmts.len() / 2; StoreWorldStmt::Pair(Box::new(seq_sw_stmts_fuel(fuel - 1, &stmts[..m])), Box::new(seq_sw_stmts_fuel(fuel - 1, &stmts[m..]))) }
    }
}
pub fn seq_sw_stmts(stmts: Vec<StoreWorldStmt>) -> StoreWorldStmt { seq_sw_stmts_fuel(16, &stmts) }

pub fn validate_var_name(name: &str, line_no: usize) -> Result<String, AstError> {
    let t = name.trim();
    nssa_parser_core::validate_nssa_var_name(t.as_bytes()).map(|()| t.to_string()).map_err(|e| parse_err(line_no, if matches!(e, NssaParserCoreError::MissingVarPrefix) { format!("expected `%`, got `{t}`") } else { format!("invalid var `{t}`") }))
}
pub fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, AstError> {
    nssa_parser_core::parse_nssa_u64_imm(tok.as_bytes()).map_err(|e| parse_err(line_no, if matches!(e, NssaParserCoreError::LeadingPlusForbidden) { format!("leading `+` in `{tok}`") } else { format!("invalid imm `{tok}`") }))
}
fn parse_arg_idx(tok: &str, line_no: usize) -> Result<usize, AstError> {
    let s = tok.trim().replace('_', "");
    ensure!(!s.starts_with('-') && !s.starts_with('+'), parse_err(line_no, format!("negative @pre arg `{tok}`")));
    let raw = parse_u64_imm(&s, line_no)?;
    usize::try_from(raw).ok().filter(|&v| v < 4).ok_or_else(|| parse_err(line_no, format!("@pre arg {raw} OOB")))
}
fn check_lt_2p62(val: u64, label: &str, line_no: usize) -> Result<(), AstError> { ensure!(val < (1u64 << 62), parse_err(line_no, format!("{label} {val} >= 2^62"))); Ok(()) }
fn split_call_syntax<'a>(call_expr: &'a str, line_no: usize, kind: &str, missing_code: &str) -> Result<(&'a str, &'a str), AstError> {
    let (hp, open, close) = nssa_parser_core::find_call_parens_and_hash(call_expr.as_bytes()).map_err(|e| if matches!(e, NssaParserCoreError::MissingCallHashBinding) { coded_err(missing_code, line_no, format!("{kind} missing `#<blake3>`")) } else { parse_err(line_no, format!("malformed {kind} `{call_expr}`")) })?;
    let raw_sel = &call_expr[hp + 1..open];
    let sel = if kind == "call_sw" { call_expr[..open].trim().split_once('#').map_or(raw_sel, |(_, h)| h) } else { raw_sel.trim() };
    Ok((sel, call_expr[open + 1..close].trim()))
}
fn split_mem_op<'a>(rest: &'a str, expected_ops: usize, syntax_err: &str, line_no: usize) -> Result<(MemRegionClass, &'a str, Vec<&'a str>), AstError> {
    let (rc, rest) = rest.strip_prefix("volatile.").map_or((MemRegionClass::Ram, rest), |a| (MemRegionClass::MmioVolatile, a));
    let (w, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| parse_err(line_no, format!("invalid mem op `{rest}`")))?;
    let parts: Vec<&str> = ops.split(',').collect(); ensure!(parts.len() == expected_ops, parse_err(line_no, syntax_err)); Ok((rc, w.trim(), parts))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)] enum BlockMode { TopLevel, IfThen, ClosedOnly }
#[derive(Debug, PartialEq, Eq)] enum BlockClose { Brace, ElseBrace, ElseIf { rest: String, line_no: usize } }
struct SwParser<'a, R: CalleeLookup> {
    lines: Vec<(usize, String)>, pos: usize, resolver: &'a R, entry_pre: StoreWorldEntryPre,
    slots: BTreeMap<String, usize>, defined: BTreeSet<String>, def_init_bits: NssaDefInitBitset, nesting_depth: usize,
    loop_depth: usize, next_slot: usize, callees: Vec<ResolvedBuiltinCallee>, sw_callees: Vec<ResolvedSwCallee>,
    sw_imports: Vec<ResolvedSwImport>, callee_by_hash: BTreeMap<String, usize>,
    sw_callee_by_hash: BTreeMap<(String, String), usize>, sw_import_by_id: BTreeMap<[u8; 32], usize>,
}
impl<'a, R: CalleeLookup> SwParser<'a, R> {
    fn new(src: &str, resolver: &'a R) -> Self {
        let lines = src.lines().enumerate().filter_map(|(i, raw)| { let c = raw[..nssa_parser_core::strip_comment_end(raw.as_bytes())].trim(); (!c.is_empty()).then(|| (i + 1, c.to_string())) }).collect();
        Self { lines, pos: 0, resolver, entry_pre: StoreWorldEntryPre::default(), slots: BTreeMap::new(), defined: BTreeSet::new(), def_init_bits: nssa_merkle_core::def_init_empty(), nesting_depth: 0, loop_depth: 0, next_slot: 4, callees: Vec::new(), sw_callees: Vec::new(), sw_imports: Vec::new(), callee_by_hash: BTreeMap::new(), sw_callee_by_hash: BTreeMap::new(), sw_import_by_id: BTreeMap::new() }
    }
    fn next_unified_callee_idx(&self) -> usize { self.callees.len() + self.sw_callees.len() + self.sw_imports.len() }
    fn alloc_temp_slot(&mut self) -> usize { let s = self.next_slot; self.next_slot += 1; s }
    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        let slot = match self.slots.get(&key) { Some(&s) => s, None => { let s = self.alloc_temp_slot(); self.slots.insert(key.clone(), s); s } };
        if slot < NSSA_MAX_SLOTS { self.def_init_bits = nssa_merkle_core::def_init_define_slot(self.def_init_bits, slot).map_err(|_| parse_err(line_no, format!("slot {slot} > {NSSA_MAX_SLOTS}")))?; }
        self.defined.insert(key); Ok(slot)
    }
    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        let slot = self.defined.contains(&key).then(|| self.slots.get(&key).copied()).flatten().ok_or_else(|| coded_err("E_SW_UNINIT_VAR", line_no, format!("unassigned `{name}`")))?;
        if slot < NSSA_MAX_SLOTS { nssa_merkle_core::def_init_check_read(self.def_init_bits, slot).map_err(|_| coded_err("E_SW_UNINIT_VAR", line_no, format!("unassigned `{name}`")))?; }
        Ok(slot)
    }
    fn resolve_operand(&mut self, tok: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<usize, AstError> {
        let t = tok.trim(); if t.starts_with('%') { return self.lookup_var(t, line_no); }
        let (imm, tmp) = (parse_u64_imm(t, line_no)?, self.alloc_temp_slot()); stmts.push(StoreWorldStmt::SetConst { dst: tmp, imm }); Ok(tmp)
    }
    fn check_sw_callee(&self, exp_arity: usize, arity: usize, pre: &StoreWorldEntryPre, label: &str, line_no: usize) -> Result<(), AstError> {
        ensure!(exp_arity == arity, coded_err("E_SW_CALLEE_ARITY_MISMATCH", line_no, format!("`call_sw` `{label}` arity {arity} != {exp_arity}")));
        let is_mut = !pre.writable_const.is_empty() || !pre.writable_tables.is_empty();
        let has_w = !self.entry_pre.writable_const.is_empty() || !self.entry_pre.writable_tables.is_empty();
        ensure!(!is_mut || (self.entry_pre.has_world_token && has_w), coded_err("E_SW_WRITABLE_EXTENT_ESCAPE", line_no, format!("mutating `call_sw` `{label}` unbacked"))); Ok(())
    }
    fn resolve_sw_callee(&mut self, sel: &str, arity: usize, line_no: usize) -> Result<(usize, Blake3Hex), AstError> {
        let idx = self.next_unified_callee_idx();
        match self.resolver.resolve_sw(sel, arity, idx)? {
            ResolvedSwTarget::V2Import(imp) => { self.check_sw_callee(imp.arity, arity, &imp.entry_pre, &imp.diagnostic_label, line_no)?; let (k, h) = (imp.import_id_hex.to_bytes_32()?, imp.import_id_hex.clone()); Ok((*self.sw_import_by_id.entry(k).or_insert_with(|| { self.sw_imports.push(imp); idx }), h)) }
            ResolvedSwTarget::V1Callee(swc) => { self.check_sw_callee(swc.arity, arity, &swc.entry_pre, &swc.canonical_name, line_no)?; let (k, h) = ((swc.ssa_blake3.as_str().to_string(), swc.raw_text_blake3.as_str().to_string()), swc.raw_text_blake3.clone()); Ok((*self.sw_callee_by_hash.entry(k).or_insert_with(|| { self.sw_callees.push(swc); idx }), h)) }
        }
    }
    fn parse_pre_directive(ep: &mut StoreWorldEntryPre, rest: &str, line_no: usize) -> Result<(), AstError> {
        let t: Vec<&str> = rest.split_whitespace().collect();
        let &kind = t.first().ok_or_else(|| parse_err(line_no, "empty `@pre`"))?;
        let req = |n: usize| { ensure!(t.len() == n, parse_err(line_no, format!("`@pre {kind}` expects {n} tokens"))); Ok(()) };
        match kind {
            "readable_const" | "writable_const" => { req(3)?; let (a, n) = (parse_arg_idx(t[1], line_no)?, parse_u64_imm(t[2], line_no)?); check_lt_2p62(n, kind, line_no)?; if kind == "readable_const" { ep.readable_const.push((a, n)); } else { ep.writable_const.push((a, n)); } }
            "readable_slice" => { req(4)?; let (p, l, m) = (parse_arg_idx(t[1], line_no)?, parse_arg_idx(t[2], line_no)?, parse_u64_imm(t[3], line_no)?); check_lt_2p62(m, kind, line_no)?; ep.readable_slices.push((p, l, m)); }
            "writable_table" => { req(5)?; let ext = WritableTableExtent { ptr_arg: parse_arg_idx(t[1], line_no)?, cap_arg: parse_arg_idx(t[2], line_no)?, elem_stride: parse_u64_imm(t[3], line_no)?, max_cap: parse_u64_imm(t[4], line_no)? }; let _ = ext.stride_shift()?; ep.writable_tables.push(ext); }
            "arg_bounds" | "arg_bound" => { req(4)?; let (a, lo, hi) = (parse_arg_idx(t[1], line_no)?, parse_u64_imm(t[2], line_no)?, parse_u64_imm(t[3], line_no)?); ensure!(lo <= hi, parse_err(line_no, "arg_bounds lo > hi")); ep.arg_bounds.push((a, lo, hi)); }
            "has_world_token" => { req(2)?; ep.has_world_token = match t[1] { "true" => true, "false" => false, o => return Err(parse_err(line_no, format!("bad bool `{o}`"))) }; }
            o => return Err(parse_err(line_no, format!("unsupported `@pre` `{o}`"))),
        } Ok(())
    }
    fn parse_fn_header(&mut self) -> Result<(String, usize), AstError> {
        let (line_no, header) = self.lines.get(self.pos).cloned().ok_or_else(|| AstError::new("E_SW_PARSE", "empty .nssa source"))?;
        self.pos += 1;
        let rest = header.strip_prefix("fn ").ok_or_else(|| parse_err(line_no, "expected `fn ...`"))?;
        let (open, close) = (rest.find('(').ok_or_else(|| parse_err(line_no, "missing `(`"))?, rest.find(')').ok_or_else(|| parse_err(line_no, "missing `)`"))?);
        ensure!(close >= open, parse_err(line_no, "malformed params"));
        let (raw_fn_name, (ret_part, trailing)) = (rest[..open].trim(), rest[close + 1..].trim().split_once('{').ok_or_else(|| parse_err(line_no, "fn header must end with `{`"))?);
        nssa_parser_core::check_nssa_ident_and_nesting_depth(raw_fn_name.as_bytes(), self.nesting_depth, trailing.as_bytes()).map_err(|e| if matches!(e, NssaParserCoreError::NestingDepthExceeded) { coded_err("E_SW_NESTING_TOO_DEEP", line_no, format!("depth > {MAX_SW_NESTING_DEPTH}")) } else { parse_err(line_no, format!("bad fn header `{raw_fn_name}`")) })?;
        ensure!(ret_part.trim().strip_prefix("->").map(str::trim) == Some("i64"), parse_err(line_no, "must return `-> i64`"));
        let params_str = rest[open + 1..close].trim(); ensure!(!params_str.is_empty(), parse_err(line_no, "need 1..4 params"));
        let mut arity = 0usize;
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            ensure!(slot_idx < 4, parse_err(line_no, "ABI supports <= 4 params")); arity = slot_idx + 1; let p = raw_param.trim();
            let name = p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf ")).map(str::trim).or_else(|| p.split_once(':').and_then(|(v, ty)| (ty.trim() == "i64").then_some(v.trim()))).ok_or_else(|| parse_err(line_no, format!("bad param `{p}`")))?;
            let vname = validate_var_name(name, line_no)?;
            ensure!(self.slots.insert(vname.clone(), slot_idx).is_none(), parse_err(line_no, format!("dup param `{vname}`"))); self.defined.insert(vname);
        }
        nssa_parser_core::check_nssa_block_param_bounds(arity, self.nesting_depth).map_err(|_| parse_err(line_no, "bad param count"))?;
        self.def_init_bits = nssa_merkle_core::def_init_from_arity(arity).map_err(|_| parse_err(line_no, "bad param count"))?;
        Ok((raw_fn_name.to_string(), arity))
    }
    fn parse_program(&mut self) -> Result<StoreWorldSsaProgram, AstError> {
        let mut entry_pre = StoreWorldEntryPre::default();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") { Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?; self.pos += 1; continue; }
            ensure!(line != "@pre", parse_err(line_no, "empty `@pre`")); break;
        }
        self.entry_pre = entry_pre.clone();
        let (fn_name, arity) = self.parse_fn_header()?;
        let (stmts, ret_opt, _) = self.parse_block(BlockMode::TopLevel)?;
        ensure!(nssa_merkle_core::check_whole_input_exhausted(self.pos, self.lines.len()).is_ok(), { let (tl, tr) = self.lines.get(self.pos).map_or((0, ""), |(l, s)| (*l, s.as_str())); coded_err("E_SW_TRAILING_SOURCE", tl, format!("trailing `{tr}`")) });
        let (ret_slot, num_slots) = (ret_opt.ok_or_else(|| AstError::new("E_SW_PARSE", "missing `ret`"))?, self.next_slot.max(4));
        ensure!(num_slots <= MAX_SW_SLOTS, AstError::new("E_SW_PARSE", format!("{num_slots} slots > {MAX_SW_SLOTS}")));
        let frame_bytes = num_slots.checked_mul(8).map(|b| b.div_ceil(16).saturating_mul(16)).ok_or_else(|| AstError::new("E_SW_PARSE", "frame_bytes overflow"))?;
        let body = seq_sw_stmts(stmts);
        let ssa_blake3 = compute_store_world_ssa_blake3(StoreWorldHashInputs { arity, num_slots, frame_bytes, ret_slot, body: &body, entry_pre: &entry_pre, callees: &self.callees, sw_callees: &self.sw_callees, sw_imports: &self.sw_imports })?;
        Ok(StoreWorldSsaProgram { fn_name, arity, num_slots, frame_bytes, body, ret_slot, entry_pre, callees: self.callees.clone(), sw_callees: self.sw_callees.clone(), sw_imports: self.sw_imports.clone(), ssa_blake3, _def_init_checked: CheckedDefInit })
    }
    fn parse_close_brace(mode: BlockMode, line: &str, after_brace: &str, line_no: usize) -> Result<BlockClose, AstError> {
        ensure!(mode != BlockMode::TopLevel, coded_err("E_SW_TRAILING_SOURCE", line_no, format!("trailing `{line}`")));
        if mode == BlockMode::IfThen {
            if let Some(ae) = after_brace.strip_prefix("else") {
                if ae.trim() == "{" { return Ok(BlockClose::ElseBrace); }
                if let Some(r) = ae.strip_prefix(char::is_whitespace).map(str::trim_start).and_then(|s| s.strip_prefix("if")).and_then(|s| s.strip_prefix(char::is_whitespace)) { return Ok(BlockClose::ElseIf { rest: r.trim_start().to_string(), line_no }); }
            }
        }
        Err(parse_err(line_no, format!("unexpected tokens after `}}`: `{line}`")))
    }
    fn parse_block(&mut self, mode: BlockMode) -> Result<(Vec<StoreWorldStmt>, Option<usize>, BlockClose), AstError> {
        let (is_top, mut stmts, mut ret_slot) = (mode == BlockMode::TopLevel, Vec::with_capacity(self.lines.len().saturating_sub(self.pos).min(64)), None);
        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone(); self.pos += 1;
            if line == "}" { return Ok((stmts, ret_slot, BlockClose::Brace)); }
            if let Some(ab) = line.strip_prefix('}') { return Ok((stmts, ret_slot, Self::parse_close_brace(mode, &line, ab.trim(), line_no)?)); }
            ensure!(nssa_merkle_core::check_stmt_after_ret(is_top, ret_slot.is_some()).is_ok(), coded_err("E_SW_UNREACHABLE_AFTER_RET", line_no, format!("after `ret`: `{line}`")));
            if let Some(arg) = line.strip_prefix("ret ") { ensure!(is_top, parse_err(line_no, "`ret` only at top level")); ret_slot = Some(self.resolve_operand(arg, line_no, &mut stmts)?); }
            else if let Some(rest) = line.strip_prefix("for ") { let s = self.parse_for_stmt(rest, line_no, &mut stmts)?; stmts.push(s); }
            else if let Some(rest) = line.strip_prefix("if ") { let s = self.parse_if_stmt(rest, line_no, &mut stmts)?; stmts.push(s); }
            else if let Some(arg) = line.strip_prefix("break_if ") { ensure!(self.loop_depth != 0, coded_err("E_SW_BREAK_OUTSIDE_LOOP", line_no, "`break_if` outside loop")); let cond_slot = self.resolve_operand(arg, line_no, &mut stmts)?; stmts.push(StoreWorldStmt::BreakIf { cond_slot }); }
            else if let Some(rest) = line.strip_prefix("buf.store_be.") { self.parse_buf_store(ByteOrder::BigEndian, rest, line_no, &mut stmts)?; }
            else if let Some(rest) = line.strip_prefix("buf.store.") { self.parse_buf_store(ByteOrder::LittleEndian, rest, line_no, &mut stmts)?; }
            else { let (l, r) = line.strip_prefix("let mut ").or_else(|| line.strip_prefix("set ")).unwrap_or(&line).split_once('=').ok_or_else(|| parse_err(line_no, format!("unrecognized `{line}`")))?; self.parse_assignment(l.trim(), r.trim(), line_no, &mut stmts)?; }
        }
        Err(AstError::new("E_SW_PARSE", "unexpected EOF before `}`"))
    }
    fn parse_assignment(&mut self, lhs: &str, rhs: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        if let Some(rest) = rhs.strip_prefix("call_sw ") { let s = self.parse_call_sw_rhs(lhs, rest.trim(), line_no, stmts)?; stmts.push(s); }
        else if let Some(rest) = rhs.strip_prefix("call ") { let s = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?; stmts.push(s); }
        else if let Some(rest) = rhs.strip_prefix("buf.load_be.") { self.parse_buf_load(ByteOrder::BigEndian, lhs, rest, line_no, stmts)?; }
        else if let Some(rest) = rhs.strip_prefix("buf.load.") { self.parse_buf_load(ByteOrder::LittleEndian, lhs, rest, line_no, stmts)?; }
        else if let Some(rest) = rhs.strip_prefix("i64.") { self.parse_i64_binop(lhs, rest, line_no, stmts)?; }
        else if let Some(s) = rhs.strip_prefix("copy ").or_else(|| rhs.starts_with('%').then_some(rhs)) { let (src, dst) = (self.lookup_var(s.trim(), line_no)?, self.define_var(lhs, line_no)?); stmts.push(StoreWorldStmt::Copy { dst, src }); }
        else { let (imm, dst) = (parse_u64_imm(rhs.strip_prefix("const ").map_or(rhs, str::trim), line_no)?, self.define_var(lhs, line_no)?); stmts.push(StoreWorldStmt::SetConst { dst, imm }); }
        Ok(())
    }
    fn parse_call_head<'s>(&mut self, call_expr: &'s str, line_no: usize, kind: &str, miss: &str, arity_code: &str, stmts: &mut Vec<StoreWorldStmt>) -> Result<(&'s str, Vec<usize>), AstError> {
        let (sel, args_str) = split_call_syntax(call_expr, line_no, kind, miss)?;
        let mut arg_slots = Vec::with_capacity(4);
        if !args_str.is_empty() { for raw in args_str.split(',') { ensure!(arg_slots.len() < 4, coded_err(arity_code, line_no, "call >4 args")); arg_slots.push(self.resolve_operand(raw.trim(), line_no, stmts)?); } }
        Ok((sel, arg_slots))
    }
    fn parse_call_rhs(&mut self, lhs: &str, call_expr: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let (sel, args) = self.parse_call_head(call_expr, line_no, "call", "E_CALL_UNKNOWN_HASH", "E_CALL_ARITY_MISMATCH", stmts)?;
        let idx = self.next_unified_callee_idx(); let resolved = self.resolver.resolve_builtin(sel, args.len(), idx)?; let raw_hex = resolved.raw_text_blake3.clone();
        let callee_idx = *self.callee_by_hash.entry(raw_hex.as_str().to_string()).or_insert_with(|| { self.callees.push(resolved); idx });
        Ok(StoreWorldStmt::Call { dst: self.define_var(lhs, line_no)?, callee_idx, callee_hash: raw_hex, args })
    }
    fn parse_call_sw_rhs(&mut self, lhs: &str, call_expr: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let (sel, args) = self.parse_call_head(call_expr, line_no, "call_sw", "E_SW_CALLEE_UNKNOWN_HASH", "E_SW_CALLEE_ARITY_MISMATCH", stmts)?;
        ensure!(!args.is_empty(), coded_err("E_SW_CALLEE_ARITY_MISMATCH", line_no, "call_sw 0 args"));
        let (callee_idx, callee_hash) = self.resolve_sw_callee(sel, args.len(), line_no)?;
        Ok(StoreWorldStmt::CallSW { dst: self.define_var(lhs, line_no)?, callee_idx, callee_hash, args })
    }
    fn parse_buf_load(&mut self, order: ByteOrder, lhs: &str, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (rc, w, p) = split_mem_op(rest, 2, "buf.load expects `<base>, <idx>`", line_no)?;
        let width = match w { "u8" => LoadWidth::U8, "u16" => LoadWidth::U16, "u32" => LoadWidth::U32, "u64" => LoadWidth::U64, o => return Err(parse_err(line_no, format!("bad load width `{o}`"))) };
        let (base, idx, dst) = (self.resolve_operand(p[0], line_no, stmts)?, self.resolve_operand(p[1], line_no, stmts)?, self.define_var(lhs, line_no)?);
        stmts.push(match order { ByteOrder::BigEndian => StoreWorldStmt::LoadBE { rc, width, dst, base, idx }, ByteOrder::LittleEndian => StoreWorldStmt::Load { rc, width, dst, base, idx } }); Ok(())
    }
    fn parse_buf_store(&mut self, order: ByteOrder, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (rc, w, p) = split_mem_op(rest, 3, "buf.store expects `<base>, <idx>, <val>`", line_no)?;
        let width = match w { "u8" => StoreWidth::U8, "u16" => StoreWidth::U16, "u32" => StoreWidth::U32, "u64" => StoreWidth::U64, o => return Err(parse_err(line_no, format!("bad store width `{o}`"))) };
        let (base, idx, val) = (self.resolve_operand(p[0], line_no, stmts)?, self.resolve_operand(p[1], line_no, stmts)?, self.resolve_operand(p[2], line_no, stmts)?);
        stmts.push(match order { ByteOrder::BigEndian => StoreWorldStmt::StoreBE { rc, width, base, idx, val }, ByteOrder::LittleEndian => StoreWorldStmt::Store { rc, width, base, idx, val } }); Ok(())
    }
    fn parse_i64_binop(&mut self, lhs_var: &str, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (op_name, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| parse_err(line_no, format!("invalid `i64.{rest}`")))?;
        let p: Vec<&str> = ops.split(',').collect(); ensure!(p.len() == 2, parse_err(line_no, format!("`i64.{op_name}` expects 2 ops")));
        let (lhs, rhs) = (self.resolve_operand(p[0], line_no, stmts)?, self.resolve_operand(p[1], line_no, stmts)?);
        let (op, a, b) = match op_name.trim() {
            "add" => (ScalarBinOp::Add, lhs, rhs), "sub" => (ScalarBinOp::Sub, lhs, rhs), "mul" => (ScalarBinOp::Mul, lhs, rhs), "and" => (ScalarBinOp::Band, lhs, rhs), "or" => (ScalarBinOp::Bor, lhs, rhs), "xor" => (ScalarBinOp::Bxor, lhs, rhs),
            "shl" => (ScalarBinOp::Shl, lhs, rhs), "shr" => (ScalarBinOp::Shr, lhs, rhs), "eq" => (ScalarBinOp::Eq, lhs, rhs), "ne" => (ScalarBinOp::Ne, lhs, rhs), "ult" => (ScalarBinOp::Ult, lhs, rhs), "ule" => (ScalarBinOp::Ule, lhs, rhs),
            "ugt" => (ScalarBinOp::Ult, rhs, lhs), "uge" => (ScalarBinOp::Ule, rhs, lhs), "lt" | "slt" => (ScalarBinOp::Slt, lhs, rhs), "le" | "sle" => (ScalarBinOp::Sle, lhs, rhs), "gt" | "sgt" => (ScalarBinOp::Slt, rhs, lhs), "ge" | "sge" => (ScalarBinOp::Sle, rhs, lhs),
            o => return Err(parse_err(line_no, format!("unsupported `i64.{o}`"))),
        };
        stmts.push(StoreWorldStmt::BinOp { op, dst: self.define_var(lhs_var, line_no)?, lhs: a, rhs: b }); Ok(())
    }
    fn with_nested_depth<T>(&mut self, line_no: usize, f: impl FnOnce(&mut Self) -> Result<T, AstError>) -> Result<T, AstError> {
        self.nesting_depth = nssa_merkle_core::check_enter_nesting_depth(self.nesting_depth).map_err(|_| coded_err("E_SW_NESTING_TOO_DEEP", line_no, format!("depth > {MAX_SW_NESTING_DEPTH}")))?;
        let res = f(self); self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth); res
    }
    fn parse_if_stmt(&mut self, rest: &str, line_no: usize, outer: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let cond = self.resolve_operand(rest.strip_suffix('{').ok_or_else(|| parse_err(line_no, "`if` must end with `{`"))?.trim(), line_no, outer)?;
        self.with_nested_depth(line_no, |p| {
            let (pre_def, pre_bits) = (p.defined.clone(), p.def_init_bits);
            let (then_stmts, _, close) = p.parse_block(BlockMode::IfThen)?;
            let (then_def, then_bits) = (p.defined.clone(), p.def_init_bits); p.defined = pre_def; p.def_init_bits = pre_bits;
            let else_body = match close {
                BlockClose::Brace => { p.def_init_bits = nssa_merkle_core::def_init_merge_if_else(then_bits, pre_bits); StoreWorldStmt::Nop }
                BlockClose::ElseBrace | BlockClose::ElseIf { rest: _, line_no: _ } => {
                    let es = match close { BlockClose::ElseBrace => p.parse_block(BlockMode::ClosedOnly)?.0, BlockClose::ElseIf { rest: r, line_no: ln } => { let mut v = Vec::new(); let n = p.parse_if_stmt(&r, ln, &mut v)?; v.push(n); v } BlockClose::Brace => Vec::new() };
                    p.defined = then_def.intersection(&p.defined).cloned().collect(); p.def_init_bits = nssa_merkle_core::def_init_merge_if_else(then_bits, p.def_init_bits); seq_sw_stmts(es)
                }
            };
            Ok(StoreWorldStmt::IfNz { cond, then_body: Box::new(seq_sw_stmts(then_stmts)), else_body: Box::new(else_body) })
        })
    }
    fn parse_for_stmt(&mut self, rest: &str, line_no: usize, outer: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let (iter_raw, range_raw) = rest.strip_suffix('{').ok_or_else(|| parse_err(line_no, "`for` must end with `{`"))?.trim().split_once(" in ").ok_or_else(|| parse_err(line_no, "expected `for %i in 0..<n> {`"))?;
        let count_slot = self.resolve_operand(range_raw.trim().strip_prefix("0..").ok_or_else(|| parse_err(line_no, format!("`for` range `{range_raw}`")))?.trim(), line_no, outer)?;
        let (pre_def, pre_bits) = (self.defined.clone(), self.def_init_bits); let iter_slot = self.define_var(iter_raw.trim(), line_no)?;
        if iter_slot == count_slot { self.defined = pre_def; self.def_init_bits = pre_bits; return Err(parse_err(line_no, "`for` iter == count")); }
        let (body_stmts, _, _) = self.with_nested_depth(line_no, |p| { p.loop_depth += 1; let r = p.parse_block(BlockMode::ClosedOnly); p.loop_depth -= 1; r })?;
        let out_bits = self.def_init_bits; self.defined = pre_def; self.def_init_bits = nssa_merkle_core::def_init_after_for_loop(pre_bits, out_bits);
        Ok(StoreWorldStmt::ForLoop { count_slot, iter_slot, body: Box::new(seq_sw_stmts(body_stmts)) })
    }
}

pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(src: &str, resolver: &R) -> Result<StoreWorldSsaProgram, AstError> {
    if let Err(err) = nssa_parser_core::validate_nssa_source_envelope(src.as_bytes(), MAX_STORE_WORLD_SSA_BYTES).and_then(|()| nssa_parser_core::validate_nssa_source_structure(src.as_bytes()).map(|_| ())) {
        let code = match err { NssaParserCoreError::TrailingSource => "E_SW_TRAILING_SOURCE", NssaParserCoreError::NestingDepthExceeded => "E_SW_NESTING_TOO_DEEP", NssaParserCoreError::UnreachableAfterRet => "E_SW_UNREACHABLE_AFTER_RET", NssaParserCoreError::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP", _ => "E_SW_PARSE" };
        return Err(AstError::new(code, format!("StoreWorld .nssa Verus check failed: {err:?}")));
    }
    SwParser::new(src, resolver).parse_program()
}
pub fn parse_store_world_ssa(src: &str) -> Result<StoreWorldSsaProgram, AstError> { parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver) }
