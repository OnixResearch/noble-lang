#![forbid(unsafe_code)]
//! Deterministic `.nssa` `StoreWorld` parser (`parse_store_world_ssa`).
//!
//! Enforces whole-input exhaustion (`E_SW_TRAILING_SOURCE`), strictly terminal top-level `ret`
//! (`E_SW_UNREACHABLE_AFTER_RET`), definite assignment (`E_SW_UNINIT_VAR`), nesting cap
//! (`MAX_SW_NESTING_DEPTH = 64`), `break_if` loop containment (`E_SW_BREAK_OUTSIDE_LOOP`),
//! writable-extent escape guard (`E_SW_WRITABLE_EXTENT_ESCAPE`), and balanced `O(log N)` `Pair` trees.

use alloc::{boxed::Box, collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec::Vec};
use core::fmt;

use noble_pcc_elf_core::nssa_merkle_core::{self, NssaDefInitBitset, NSSA_MAX_SLOTS};
use noble_pcc_elf_core::tcb_parsers::nssa_parser_core::{
    self, NssaParserCoreError,
};

use crate::ast::{
    AstError, Blake3Hex, ByteOrder, CalleeLookup, CheckedDefInit, EmptyCalleeResolver, LoadWidth,
    MemRegionClass, ResolvedBuiltinCallee, ResolvedSwCallee, ResolvedSwImport, ResolvedSwTarget,
    ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    WritableTableExtent, MAX_STORE_WORLD_SSA_BYTES, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS,
};
use crate::merkle::{compute_store_world_ssa_blake3, StoreWorldHashInputs};

fn parse_err(line_no: usize, msg: impl fmt::Display) -> AstError {
    AstError::new("E_SW_PARSE", format!("line {line_no}: {msg}"))
}

pub(crate) fn coded_err(code: &str, line_no: usize, msg: impl fmt::Display) -> AstError {
    AstError::new(code, format!("line {line_no}: {msg}"))
}

fn seq_sw_stmts_fuel(fuel: usize, stmts: &[StoreWorldStmt]) -> StoreWorldStmt {
    match stmts {
        [] => StoreWorldStmt::Nop,
        [single] => single.clone(),
        _ if fuel == 0 => {
            let mut acc = stmts[0].clone();
            for s in &stmts[1..] {
                acc = StoreWorldStmt::Pair(Box::new(acc), Box::new(s.clone()));
            }
            acc
        }
        _ => {
            let mid = stmts.len() / 2;
            let left = seq_sw_stmts_fuel(fuel.saturating_sub(1), &stmts[..mid]);
            let right = seq_sw_stmts_fuel(fuel.saturating_sub(1), &stmts[mid..]);
            StoreWorldStmt::Pair(Box::new(left), Box::new(right))
        }
    }
}

/// Build a balanced binary `Pair` tree from a statement list (`O(log N)` AST depth).
pub fn seq_sw_stmts(stmts: Vec<StoreWorldStmt>) -> StoreWorldStmt {
    seq_sw_stmts_fuel(16, &stmts)
}

fn strip_comment(line: &str) -> &str {
    let end = nssa_parser_core::strip_comment_end(line.as_bytes());
    &line[..end]
}

fn validate_ident(name: &str, line_no: usize) -> Result<String, AstError> {
    let trimmed = name.trim();
    match nssa_parser_core::validate_nssa_ident(trimmed.as_bytes()) {
        Ok(()) => Ok(trimmed.to_string()),
        Err(NssaParserCoreError::EmptyIdent) => Err(parse_err(line_no, "empty function identifier")),
        Err(_) => Err(parse_err(line_no, format!("invalid function identifier `{trimmed}`"))),
    }
}

pub(crate) fn validate_var_name(name: &str, line_no: usize) -> Result<String, AstError> {
    let trimmed = name.trim();
    match nssa_parser_core::validate_nssa_var_name(trimmed.as_bytes()) {
        Ok(()) => Ok(trimmed.to_string()),
        Err(NssaParserCoreError::MissingVarPrefix) => Err(parse_err(
            line_no,
            format!("expected SSA variable starting with `%`, got `{trimmed}`"),
        )),
        Err(_) => Err(parse_err(line_no, format!("invalid SSA variable name `{trimmed}`"))),
    }
}

pub(crate) fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, AstError> {
    match nssa_parser_core::parse_nssa_u64_imm(tok.as_bytes()) {
        Ok(v) => Ok(v),
        Err(NssaParserCoreError::LeadingPlusForbidden) => {
            Err(parse_err(line_no, format!("leading `+` not permitted in immediate `{tok}`")))
        }
        Err(_) => Err(parse_err(line_no, format!("invalid integer immediate `{tok}`"))),
    }
}

fn parse_arg_idx(tok: &str, line_no: usize) -> Result<usize, AstError> {
    let s = tok.trim().replace('_', "");
    if s.starts_with('-') || s.starts_with('+') {
        return Err(parse_err(line_no, format!("@pre arg index `{tok}` must be non-negative")));
    }
    let raw = parse_u64_imm(&s, line_no)?;
    let v = usize::try_from(raw)
        .map_err(|_| parse_err(line_no, format!("@pre arg index {raw} out of range (0..4)")))?;
    if v >= 4 {
        return Err(parse_err(line_no, format!("@pre arg index {v} out of range (0..4)")));
    }
    Ok(v)
}

fn split_call_syntax<'a>(call_expr: &'a str, line_no: usize, kind: &str, missing_code: &str) -> Result<(&'a str, &'a str), AstError> {
    let (hash_pos, open, close) = match nssa_parser_core::find_call_parens_and_hash(call_expr.as_bytes()) {
        Ok(tuple) => tuple,
        Err(NssaParserCoreError::MissingCallHashBinding) => {
            return Err(coded_err(
                missing_code,
                line_no,
                format!("{kind} target `{call_expr}` missing mandatory `#<blake3>` hash binding"),
            ));
        }
        Err(_) => return Err(parse_err(line_no, format!("malformed {kind} expression `{call_expr}`"))),
    };
    let target = call_expr[..open].trim();
    let hash_selector = &call_expr[hash_pos.saturating_add(1)..open];
    let hash_selector = if kind == "call_sw" {
        // Preserve exact target trim semantics: slice past `#` inside `target`.
        target.split_once('#').map_or(hash_selector, |(_, h)| h)
    } else {
        hash_selector.trim()
    };
    Ok((hash_selector, call_expr[open.saturating_add(1)..close].trim()))
}

fn strip_region_class(rest: &str) -> (MemRegionClass, &str) {
    match rest.strip_prefix("volatile.") {
        Some(after) => (MemRegionClass::MmioVolatile, after),
        None => (MemRegionClass::Ram, rest),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockMode { TopLevel, IfThen, ClosedOnly }

#[derive(Debug, PartialEq, Eq)]
enum BlockClose { Brace, ElseBrace, ElseIf { rest: String, line_no: usize } }

struct SwParser<'a, R: CalleeLookup> {
    lines: Vec<(usize, String)>, pos: usize, resolver: &'a R, entry_pre: StoreWorldEntryPre,
    #[cfg(feature = "experimental-vcgen-annotations")]
    vcgen: crate::vcgen_annotations::VcGenParserState,
    slots: BTreeMap<String, usize>, defined: BTreeSet<String>, def_init_bits: NssaDefInitBitset, nesting_depth: usize,
    loop_depth: usize, next_slot: usize, callees: Vec<ResolvedBuiltinCallee>,
    sw_callees: Vec<ResolvedSwCallee>, sw_imports: Vec<ResolvedSwImport>,
    callee_by_hash: BTreeMap<String, usize>, sw_callee_by_hash: BTreeMap<(String, String), usize>,
    sw_import_by_id: BTreeMap<[u8; 32], usize>,
}

impl<'a, R: CalleeLookup> SwParser<'a, R> {
    fn new(src: &str, resolver: &'a R) -> Self {
        let cap = src.len().saturating_div(16).clamp(16, 4096);
        let mut lines = Vec::with_capacity(cap);
        for (idx, raw) in src.lines().enumerate() {
            let clean = strip_comment(raw).trim();
            if !clean.is_empty() { lines.push((idx.saturating_add(1), clean.to_string())); }
        }
        Self {
            lines, pos: 0, resolver, entry_pre: StoreWorldEntryPre::default(),
            #[cfg(feature = "experimental-vcgen-annotations")]
            vcgen: crate::vcgen_annotations::VcGenParserState::default(),
            slots: BTreeMap::new(), defined: BTreeSet::new(), def_init_bits: nssa_merkle_core::def_init_empty(), nesting_depth: 0, loop_depth: 0,
            next_slot: 4, callees: Vec::new(), sw_callees: Vec::new(), sw_imports: Vec::new(),
            callee_by_hash: BTreeMap::new(), sw_callee_by_hash: BTreeMap::new(),
            sw_import_by_id: BTreeMap::new(),
        }
    }

    fn next_unified_callee_idx(&self) -> usize {
        self.callees.len().saturating_add(self.sw_callees.len()).saturating_add(self.sw_imports.len())
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        s
    }

    fn define_var(&mut self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        let slot = if let Some(&s) = self.slots.get(&key) {
            s
        } else {
            let s = self.alloc_temp_slot();
            self.slots.insert(key.clone(), s);
            s
        };
        if slot < NSSA_MAX_SLOTS {
            self.def_init_bits = nssa_merkle_core::def_init_define_slot(self.def_init_bits, slot)
                .map_err(|_| parse_err(line_no, format!("slot {slot} exceeds cap {NSSA_MAX_SLOTS}")))?;
        }
        self.defined.insert(key);
        Ok(slot)
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, AstError> {
        let key = validate_var_name(name, line_no)?;
        if !self.defined.contains(&key) {
            return Err(coded_err("E_SW_UNINIT_VAR", line_no, format!("read of unassigned SSA variable `{name}`")));
        }
        let slot = self.slots.get(&key).copied()
            .ok_or_else(|| coded_err("E_SW_UNINIT_VAR", line_no, format!("undefined SSA variable `{name}`")))?;
        if slot < NSSA_MAX_SLOTS {
            nssa_merkle_core::def_init_check_read(self.def_init_bits, slot)
                .map_err(|_| coded_err("E_SW_UNINIT_VAR", line_no, format!("read of unassigned SSA variable `{name}`")))?;
        }
        Ok(slot)
    }

    fn resolve_operand(&mut self, tok: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<usize, AstError> {
        let t = tok.trim();
        if t.starts_with('%') {
            self.lookup_var(t, line_no)
        } else {
            let imm = parse_u64_imm(t, line_no)?;
            let tmp = self.alloc_temp_slot();
            stmts.push(StoreWorldStmt::SetConst { dst: tmp, imm });
            Ok(tmp)
        }
    }

    fn check_mutating_callee(&self, callee_pre: &StoreWorldEntryPre, label: &str, line_no: usize) -> Result<(), AstError> {
        let is_mutating = !callee_pre.writable_const.is_empty() || !callee_pre.writable_tables.is_empty();
        if is_mutating {
            let has_writable = !self.entry_pre.writable_const.is_empty() || !self.entry_pre.writable_tables.is_empty();
            if !self.entry_pre.has_world_token || !has_writable {
                return Err(coded_err(
                    "E_SW_WRITABLE_EXTENT_ESCAPE",
                    line_no,
                    format!("`call_sw` to mutating callee `{label}` requires caller world token and writable extent/table"),
                ));
            }
        }
        Ok(())
    }

    fn resolve_builtin_callee(&mut self, hash_selector: &str, arity: usize) -> Result<(usize, Blake3Hex), AstError> {
        let idx = self.next_unified_callee_idx();
        let resolved = self.resolver.resolve_builtin(hash_selector, arity, idx)?;
        let raw_hex = resolved.raw_text_blake3.clone();
        if let Some(&existing_idx) = self.callee_by_hash.get(raw_hex.as_str()) {
            return Ok((existing_idx, raw_hex));
        }
        self.callee_by_hash.insert(raw_hex.as_str().to_string(), idx);
        self.callees.push(resolved);
        Ok((idx, raw_hex))
    }

    fn resolve_sw_callee(&mut self, hash_selector: &str, arity: usize, line_no: usize) -> Result<(usize, Blake3Hex), AstError> {
        let idx = self.next_unified_callee_idx();
        match self.resolver.resolve_sw(hash_selector, arity, idx)? {
            ResolvedSwTarget::V2Import(imp) => {
                if imp.arity != arity {
                    return Err(coded_err(
                        "E_SW_CALLEE_ARITY_MISMATCH", line_no,
                        format!("`call_sw` to `{}` passes {arity} args, contract expects {}", imp.diagnostic_label, imp.arity),
                    ));
                }
                self.check_mutating_callee(&imp.entry_pre, &imp.diagnostic_label, line_no)?;
                let import_bytes = imp.import_id_hex.to_bytes_32()?;
                let import_hex = imp.import_id_hex.clone();
                if let Some(&existing_idx) = self.sw_import_by_id.get(&import_bytes) {
                    return Ok((existing_idx, import_hex));
                }
                self.sw_import_by_id.insert(import_bytes, idx);
                self.sw_imports.push(imp);
                Ok((idx, import_hex))
            }
            ResolvedSwTarget::V1Callee(swc) => {
                if swc.arity != arity {
                    return Err(coded_err(
                        "E_SW_CALLEE_ARITY_MISMATCH", line_no,
                        format!("`call_sw` to `{}` passes {arity} args, callee expects {}", swc.canonical_name, swc.arity),
                    ));
                }
                self.check_mutating_callee(&swc.entry_pre, &swc.canonical_name, line_no)?;
                let key = (swc.ssa_blake3.as_str().to_string(), swc.raw_text_blake3.as_str().to_string());
                let raw_hex = swc.raw_text_blake3.clone();
                if let Some(&existing_idx) = self.sw_callee_by_hash.get(&key) {
                    return Ok((existing_idx, raw_hex));
                }
                self.sw_callee_by_hash.insert(key, idx);
                self.sw_callees.push(swc);
                Ok((idx, raw_hex))
            }
        }
    }

    fn parse_pre_directive(entry_pre: &mut StoreWorldEntryPre, rest: &str, line_no: usize) -> Result<(), AstError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let Some(&kind) = tokens.first() else {
            return Err(parse_err(line_no, "empty `@pre` directive"));
        };
        match kind {
            "readable_const" | "writable_const" => {
                if tokens.len() != 3 {
                    return Err(parse_err(line_no, format!("expected `@pre {kind} <arg_idx> <bytes>`")));
                }
                let a = parse_arg_idx(tokens[1], line_no)?;
                let n = parse_u64_imm(tokens[2], line_no)?;
                if n >= (1u64 << 62) {
                    return Err(parse_err(line_no, format!("{kind} size {n} must be < 2^62")));
                }
                if kind == "readable_const" { entry_pre.readable_const.push((a, n)); }
                else { entry_pre.writable_const.push((a, n)); }
            }
            "readable_slice" => {
                if tokens.len() != 4 {
                    return Err(parse_err(line_no, "expected `@pre readable_slice <ptr_arg> <len_arg> <max_len>`"));
                }
                let (p, l, m) = (parse_arg_idx(tokens[1], line_no)?, parse_arg_idx(tokens[2], line_no)?, parse_u64_imm(tokens[3], line_no)?);
                if m >= (1u64 << 62) {
                    return Err(parse_err(line_no, format!("readable_slice max_len {m} must be < 2^62")));
                }
                entry_pre.readable_slices.push((p, l, m));
            }
            "writable_table" => {
                if tokens.len() != 5 {
                    return Err(parse_err(line_no, "expected `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`"));
                }
                let ext = WritableTableExtent {
                    ptr_arg: parse_arg_idx(tokens[1], line_no)?,
                    cap_arg: parse_arg_idx(tokens[2], line_no)?,
                    elem_stride: parse_u64_imm(tokens[3], line_no)?,
                    max_cap: parse_u64_imm(tokens[4], line_no)?,
                };
                let _shift = ext.stride_shift()?;
                entry_pre.writable_tables.push(ext);
            }
            "arg_bounds" | "arg_bound" => {
                if tokens.len() != 4 {
                    return Err(parse_err(line_no, "expected `@pre arg_bounds <arg_idx> <lo> <hi>`"));
                }
                let (a, lo, hi) = (parse_arg_idx(tokens[1], line_no)?, parse_u64_imm(tokens[2], line_no)?, parse_u64_imm(tokens[3], line_no)?);
                if lo > hi {
                    return Err(parse_err(line_no, format!("arg_bounds lo ({lo}) > hi ({hi})")));
                }
                entry_pre.arg_bounds.push((a, lo, hi));
            }
            "has_world_token" => {
                if tokens.len() != 2 {
                    return Err(parse_err(line_no, "expected `@pre has_world_token <true|false>`"));
                }
                entry_pre.has_world_token = match tokens[1] {
                    "true" => true,
                    "false" => false,
                    other => return Err(parse_err(line_no, format!("expected true|false, got `{other}`"))),
                };
            }
            other => return Err(parse_err(line_no, format!("unsupported `@pre` directive `{other}`"))),
        }
        Ok(())
    }

    fn parse_fn_header(&mut self) -> Result<(String, usize), AstError> {
        let (line_no, header) = self.lines.get(self.pos).cloned()
            .ok_or_else(|| AstError::new("E_SW_PARSE", "empty StoreWorld .nssa source"))?;
        self.pos = self.pos.saturating_add(1);

        let rest = header.strip_prefix("fn ")
            .ok_or_else(|| parse_err(line_no, "expected `fn <name>(...) -> i64 {`"))?;
        let open_paren = rest.find('(').ok_or_else(|| parse_err(line_no, "missing `(` in fn header"))?;
        let close_paren = rest.find(')').ok_or_else(|| parse_err(line_no, "missing `)` in fn header"))?;
        if close_paren < open_paren {
            return Err(parse_err(line_no, "malformed parameter list in fn header"));
        }
        let fn_name = validate_ident(&rest[..open_paren], line_no)?;
        let ret_part = rest[close_paren.saturating_add(1)..].trim().strip_suffix('{')
            .ok_or_else(|| parse_err(line_no, "function header must end with `{`"))?;
        let ret_ty = ret_part.trim().strip_prefix("->").map(str::trim)
            .ok_or_else(|| parse_err(line_no, "function header must specify `-> i64 {`"))?;
        if ret_ty != "i64" {
            return Err(parse_err(line_no, format!("StoreWorld functions must return `i64`, got `{ret_ty}`")));
        }

        let params_str = rest[open_paren.saturating_add(1)..close_paren].trim();
        if params_str.is_empty() {
            return Err(parse_err(line_no, "function must declare 1..4 parameters"));
        }
        let mut arity = 0usize;
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            if slot_idx >= 4 {
                return Err(parse_err(line_no, "System V ABI supports at most 4 parameters"));
            }
            arity = slot_idx.saturating_add(1);
            let p = raw_param.trim();
            let name = if let Some(v) = p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf ")) {
                v.trim()
            } else if let Some((v, ty)) = p.split_once(':') {
                if ty.trim() != "i64" {
                    return Err(parse_err(line_no, format!("unsupported parameter type `{}`", ty.trim())));
                }
                v.trim()
            } else {
                return Err(parse_err(line_no, format!("invalid parameter syntax `{p}`")));
            };
            let vname = validate_var_name(name, line_no)?;
            if self.slots.insert(vname.clone(), slot_idx).is_some() {
                return Err(parse_err(line_no, format!("duplicate parameter `{vname}`")));
            }
            self.defined.insert(vname);
        }
        self.def_init_bits = nssa_merkle_core::def_init_from_arity(arity)
            .map_err(|_| parse_err(line_no, "function must declare 1..4 parameters"))?;
        Ok((fn_name, arity))
    }

    fn parse_program(&mut self) -> Result<StoreWorldSsaProgram, AstError> {
        let mut entry_pre = StoreWorldEntryPre::default();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?;
                self.pos = self.pos.saturating_add(1);
                continue;
            } else if line == "@pre" {
                return Err(parse_err(line_no, "empty `@pre` directive"));
            }
            #[cfg(feature = "experimental-vcgen-annotations")]
            if self.vcgen.try_parse_top_directive(&line, line_no)? == crate::vcgen_annotations::DirectiveStep::Handled {
                self.pos = self.pos.saturating_add(1);
                continue;
            }
            break;
        }
        self.entry_pre = entry_pre.clone();
        let (fn_name, arity) = self.parse_fn_header()?;
        #[cfg(feature = "experimental-vcgen-annotations")]
        self.vcgen.finish_posts(&self.slots, &self.defined)?;
        let (stmts, ret_opt, _close) = self.parse_block(BlockMode::TopLevel)?;
        if nssa_merkle_core::check_whole_input_exhausted(self.pos, self.lines.len()).is_err() {
            let (trail_line, trailing) = self.lines.get(self.pos).map_or((0, ""), |(l, s)| (*l, s.as_str()));
            return Err(coded_err(
                "E_SW_TRAILING_SOURCE", trail_line,
                format!("unexpected trailing source after top-level `}}`: `{trailing}`"),
            ));
        }
        let ret_slot = ret_opt
            .ok_or_else(|| AstError::new("E_SW_PARSE", "function body missing terminal `ret <operand>`"))?;
        let num_slots = self.next_slot.max(4);
        if num_slots > MAX_SW_SLOTS {
            return Err(AstError::new("E_SW_PARSE", format!("function uses {num_slots} slots (exceeds cap {MAX_SW_SLOTS})")));
        }
        let frame_bytes = num_slots.checked_mul(8).map(|b| b.div_ceil(16).saturating_mul(16))
            .ok_or_else(|| AstError::new("E_SW_PARSE", "frame_bytes overflow"))?;
        let body = seq_sw_stmts(stmts);
        let ssa_blake3 = compute_store_world_ssa_blake3(StoreWorldHashInputs {
            arity, num_slots, frame_bytes, ret_slot, body: &body, entry_pre: &entry_pre,
            callees: &self.callees, sw_callees: &self.sw_callees, sw_imports: &self.sw_imports,
        })?;
        Ok(StoreWorldSsaProgram {
            fn_name, arity, num_slots, frame_bytes, body, ret_slot, entry_pre,
            #[cfg(feature = "experimental-vcgen-annotations")]
            postconditions: self.vcgen.postconditions.clone(),
            #[cfg(feature = "experimental-vcgen-annotations")]
            loop_invariants: self.vcgen.loop_invariants.clone(),
            callees: self.callees.clone(), sw_callees: self.sw_callees.clone(),
            sw_imports: self.sw_imports.clone(), ssa_blake3, _def_init_checked: CheckedDefInit,
        })
    }

    fn parse_close_brace(mode: BlockMode, line: &str, after_brace: &str, line_no: usize) -> Result<BlockClose, AstError> {
        match mode {
            BlockMode::TopLevel => Err(coded_err(
                "E_SW_TRAILING_SOURCE", line_no,
                format!("unexpected trailing source after top-level `}}`: `{line}`"),
            )),
            BlockMode::ClosedOnly => Err(parse_err(line_no, format!("unexpected tokens after `}}`: `{line}`"))),
            BlockMode::IfThen => {
                if let Some(after_else) = after_brace.strip_prefix("else") {
                    if after_else.trim() == "{" {
                        return Ok(BlockClose::ElseBrace);
                    }
                    if let Some(else_if_rest) = after_else
                        .strip_prefix(char::is_whitespace)
                        .map(str::trim_start)
                        .and_then(|s| s.strip_prefix("if"))
                        .and_then(|s| s.strip_prefix(char::is_whitespace))
                    {
                        return Ok(BlockClose::ElseIf { rest: else_if_rest.trim_start().to_string(), line_no });
                    }
                }
                Err(parse_err(line_no, format!("unexpected tokens after `}}`: `{line}`")))
            }
        }
    }

    fn parse_block(&mut self, mode: BlockMode) -> Result<(Vec<StoreWorldStmt>, Option<usize>, BlockClose), AstError> {
        let is_top_level = mode == BlockMode::TopLevel;
        let mut stmts = Vec::with_capacity(self.lines.len().saturating_sub(self.pos).min(64));
        let mut ret_slot: Option<usize> = None;
        #[cfg(feature = "experimental-vcgen-annotations")]
        let mut pending_invs: Vec<(usize, String)> = Vec::new();
        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos = self.pos.saturating_add(1);
            if line == "}" {
                #[cfg(feature = "experimental-vcgen-annotations")]
                crate::vcgen_annotations::VcGenParserState::check_no_orphan_invs(&pending_invs)?;
                return Ok((stmts, ret_slot, BlockClose::Brace));
            }
            if let Some(after_brace) = line.strip_prefix('}') {
                #[cfg(feature = "experimental-vcgen-annotations")]
                crate::vcgen_annotations::VcGenParserState::check_no_orphan_invs(&pending_invs)?;
                let close = Self::parse_close_brace(mode, &line, after_brace.trim(), line_no)?;
                return Ok((stmts, ret_slot, close));
            }
            if nssa_merkle_core::check_stmt_after_ret(is_top_level, ret_slot.is_some()).is_err() {
                return Err(coded_err("E_SW_UNREACHABLE_AFTER_RET", line_no, format!("statement `{line}` after terminal `ret` is unreachable")));
            }
            #[cfg(feature = "experimental-vcgen-annotations")]
            if self.vcgen.try_parse_block_directive(&line, line_no, &mut pending_invs)? == crate::vcgen_annotations::DirectiveStep::Handled {
                continue;
            }
            if let Some(rest) = line.strip_prefix("for ") {
                #[cfg(feature = "experimental-vcgen-annotations")]
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts, core::mem::take(&mut pending_invs))?;
                #[cfg(not(feature = "experimental-vcgen-annotations"))]
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }
            #[cfg(feature = "experimental-vcgen-annotations")]
            crate::vcgen_annotations::VcGenParserState::check_no_orphan_invs(&pending_invs)?;
            if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(parse_err(line_no, "`ret` is only permitted at function top level"));
                }
                ret_slot = Some(self.resolve_operand(arg, line_no, &mut stmts)?);
            } else if line == "ret" {
                return Err(parse_err(line_no, "`ret` requires a return operand"));
            } else if let Some(rest) = line.strip_prefix("if ") {
                let stmt = self.parse_if_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
            } else if line == "break_if" {
                return Err(parse_err(line_no, "`break_if` requires a condition operand"));
            } else if let Some(arg) = line.strip_prefix("break_if ") {
                if self.loop_depth == 0 {
                    return Err(coded_err("E_SW_BREAK_OUTSIDE_LOOP", line_no, "`break_if` is only permitted inside a `for` loop"));
                }
                let cond_slot = self.resolve_operand(arg, line_no, &mut stmts)?;
                stmts.push(StoreWorldStmt::BreakIf { cond_slot });
            } else if let Some(rest) = line.strip_prefix("buf.store_be.") {
                self.parse_buf_store(ByteOrder::BigEndian, rest, line_no, &mut stmts)?;
            } else if let Some(rest) = line.strip_prefix("buf.store.") {
                self.parse_buf_store(ByteOrder::LittleEndian, rest, line_no, &mut stmts)?;
            } else {
                let assign_line = line.strip_prefix("let mut ").or_else(|| line.strip_prefix("set ")).unwrap_or(&line);
                let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') else {
                    return Err(parse_err(line_no, format!("unrecognized statement `{line}`")));
                };
                self.parse_assignment(lhs_raw.trim(), rhs_raw.trim(), line_no, &mut stmts)?;
            }
        }
        Err(AstError::new("E_SW_PARSE", "unexpected EOF before closing `}`"))
    }

    fn parse_assignment(&mut self, lhs: &str, rhs: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        if let Some(rest) = rhs.strip_prefix("call_sw ") {
            let stmt = self.parse_call_sw_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
        } else if let Some(rest) = rhs.strip_prefix("call ") {
            let stmt = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
        } else if let Some(rest) = rhs.strip_prefix("buf.load_be.") {
            self.parse_buf_load(ByteOrder::BigEndian, lhs, rest, line_no, stmts)?;
        } else if let Some(rest) = rhs.strip_prefix("buf.load.") {
            self.parse_buf_load(ByteOrder::LittleEndian, lhs, rest, line_no, stmts)?;
        } else if let Some(rest) = rhs.strip_prefix("i64.") {
            self.parse_i64_binop(lhs, rest, line_no, stmts)?;
        } else if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_u64_imm(imm_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::SetConst { dst, imm });
        } else if let Some(src_str) = rhs.strip_prefix("copy ") {
            let src = self.lookup_var(src_str.trim(), line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
        } else if rhs.starts_with('%') {
            let src = self.lookup_var(rhs, line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::Copy { dst, src });
        } else {
            let imm = parse_u64_imm(rhs, line_no)?;
            let dst = self.define_var(lhs, line_no)?;
            stmts.push(StoreWorldStmt::SetConst { dst, imm });
        }
        Ok(())
    }

    fn parse_call_args(&mut self, args_str: &str, line_no: usize, err_code: &str, stmts: &mut Vec<StoreWorldStmt>) -> Result<Vec<usize>, AstError> {
        let mut arg_slots = Vec::with_capacity(4);
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                if arg_slots.len() >= 4 {
                    return Err(coded_err(err_code, line_no, "call passes >4 args (System V ABI max is 4)"));
                }
                arg_slots.push(self.resolve_operand(raw_arg.trim(), line_no, stmts)?);
            }
        }
        Ok(arg_slots)
    }

    fn parse_call_rhs(&mut self, lhs: &str, call_expr: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let (hash_selector, args_str) = split_call_syntax(call_expr, line_no, "call", "E_CALL_UNKNOWN_HASH")?;
        let args = self.parse_call_args(args_str, line_no, "E_CALL_ARITY_MISMATCH", stmts)?;
        let (callee_idx, callee_hash) = self.resolve_builtin_callee(hash_selector, args.len())?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::Call { dst, callee_idx, callee_hash, args })
    }

    fn parse_call_sw_rhs(&mut self, lhs: &str, call_expr: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let (hash_selector, args_str) = split_call_syntax(call_expr, line_no, "call_sw", "E_SW_CALLEE_UNKNOWN_HASH")?;
        let args = self.parse_call_args(args_str, line_no, "E_SW_CALLEE_ARITY_MISMATCH", stmts)?;
        if args.is_empty() {
            return Err(coded_err("E_SW_CALLEE_ARITY_MISMATCH", line_no, "call_sw passes 0 args (System V ABI requires 1..=4)"));
        }
        let (callee_idx, callee_hash) = self.resolve_sw_callee(hash_selector, args.len(), line_no)?;
        let dst = self.define_var(lhs, line_no)?;
        Ok(StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args })
    }

    fn parse_buf_load(&mut self, order: ByteOrder, lhs: &str, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (rc, rest) = strip_region_class(rest);
        let (width_tok, ops) = rest.split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid load syntax `{rest}`")))?;
        let width = match width_tok.trim() {
            "u8" => LoadWidth::U8, "u16" => LoadWidth::U16, "u32" => LoadWidth::U32, "u64" => LoadWidth::U64,
            other => return Err(parse_err(line_no, format!("unsupported load width `{other}`"))),
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(parse_err(line_no, "buf.load expects `<base>, <idx>`"));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let dst = self.define_var(lhs, line_no)?;
        match order {
            ByteOrder::BigEndian => stmts.push(StoreWorldStmt::LoadBE { rc, width, dst, base, idx }),
            ByteOrder::LittleEndian => stmts.push(StoreWorldStmt::Load { rc, width, dst, base, idx }),
        }
        Ok(())
    }

    fn parse_buf_store(&mut self, order: ByteOrder, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (rc, rest) = strip_region_class(rest);
        let (width_tok, ops) = rest.split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid store syntax `{rest}`")))?;
        let width = match width_tok.trim() {
            "u8" => StoreWidth::U8, "u16" => StoreWidth::U16, "u32" => StoreWidth::U32, "u64" => StoreWidth::U64,
            other => return Err(parse_err(line_no, format!("unsupported store width `{other}`"))),
        };
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 3 {
            return Err(parse_err(line_no, "buf.store expects `<base>, <idx>, <val>`"));
        }
        let base = self.resolve_operand(parts[0], line_no, stmts)?;
        let idx = self.resolve_operand(parts[1], line_no, stmts)?;
        let val = self.resolve_operand(parts[2], line_no, stmts)?;
        match order {
            ByteOrder::BigEndian => stmts.push(StoreWorldStmt::StoreBE { rc, width, base, idx, val }),
            ByteOrder::LittleEndian => stmts.push(StoreWorldStmt::Store { rc, width, base, idx, val }),
        }
        Ok(())
    }

    fn parse_i64_binop(&mut self, lhs_var: &str, rest: &str, line_no: usize, stmts: &mut Vec<StoreWorldStmt>) -> Result<(), AstError> {
        let (op_name, ops) = rest.split_once(char::is_whitespace)
            .ok_or_else(|| parse_err(line_no, format!("invalid `i64.{rest}`")))?;
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 2 {
            return Err(parse_err(line_no, format!("`i64.{op_name}` expects two comma-separated operands")));
        }
        let lhs = self.resolve_operand(parts[0], line_no, stmts)?;
        let rhs = self.resolve_operand(parts[1], line_no, stmts)?;
        let (op, a, b) = match op_name.trim() {
            "add" => (ScalarBinOp::Add, lhs, rhs), "sub" => (ScalarBinOp::Sub, lhs, rhs),
            "mul" => (ScalarBinOp::Mul, lhs, rhs), "and" => (ScalarBinOp::Band, lhs, rhs),
            "or" => (ScalarBinOp::Bor, lhs, rhs), "xor" => (ScalarBinOp::Bxor, lhs, rhs),
            "shl" => (ScalarBinOp::Shl, lhs, rhs), "shr" => (ScalarBinOp::Shr, lhs, rhs),
            "eq" => (ScalarBinOp::Eq, lhs, rhs), "ne" => (ScalarBinOp::Ne, lhs, rhs),
            "ult" => (ScalarBinOp::Ult, lhs, rhs), "ule" => (ScalarBinOp::Ule, lhs, rhs),
            "ugt" => (ScalarBinOp::Ult, rhs, lhs), "uge" => (ScalarBinOp::Ule, rhs, lhs),
            "lt" | "slt" => (ScalarBinOp::Slt, lhs, rhs), "le" | "sle" => (ScalarBinOp::Sle, lhs, rhs),
            "gt" | "sgt" => (ScalarBinOp::Slt, rhs, lhs), "ge" | "sge" => (ScalarBinOp::Sle, rhs, lhs),
            other => return Err(parse_err(line_no, format!("unsupported binary op `i64.{other}`"))),
        };
        let dst = self.define_var(lhs_var, line_no)?;
        stmts.push(StoreWorldStmt::BinOp { op, dst, lhs: a, rhs: b });
        Ok(())
    }

    fn parse_if_stmt(&mut self, rest: &str, line_no: usize, outer_stmts: &mut Vec<StoreWorldStmt>) -> Result<StoreWorldStmt, AstError> {
        let next_depth = nssa_merkle_core::check_enter_nesting_depth(self.nesting_depth).map_err(|_| {
            coded_err("E_SW_NESTING_TOO_DEEP", line_no, format!("control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"))
        })?;
        let cond_str = rest.strip_suffix('{')
            .ok_or_else(|| parse_err(line_no, "`if` header must end with `{`"))?
            .trim();
        let cond = self.resolve_operand(cond_str, line_no, outer_stmts)?;

        let pre_defined = self.defined.clone();
        let pre_bits = self.def_init_bits;
        self.nesting_depth = next_depth;
        let (then_stmts, _, close) = match self.parse_block(BlockMode::IfThen) {
            Ok(v) => v,
            Err(e) => { self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth); return Err(e); }
        };
        let then_defined = self.defined.clone();
        let then_bits = self.def_init_bits;

        let else_body = match close {
            BlockClose::Brace => {
                self.defined = pre_defined;
                self.def_init_bits = nssa_merkle_core::def_init_merge_if_else(then_bits, pre_bits);
                StoreWorldStmt::Nop
            }
            BlockClose::ElseBrace => {
                self.defined = pre_defined;
                self.def_init_bits = pre_bits;
                let (else_stmts, _, _) = match self.parse_block(BlockMode::ClosedOnly) {
                    Ok(v) => v,
                    Err(e) => { self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth); return Err(e); }
                };
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
                self.def_init_bits = nssa_merkle_core::def_init_merge_if_else(then_bits, self.def_init_bits);
                seq_sw_stmts(else_stmts)
            }
            BlockClose::ElseIf { rest: else_if_rest, line_no: else_if_line } => {
                self.defined = pre_defined;
                self.def_init_bits = pre_bits;
                let mut else_stmts = Vec::new();
                let nested = match self.parse_if_stmt(&else_if_rest, else_if_line, &mut else_stmts) {
                    Ok(stmt) => stmt,
                    Err(e) => { self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth); return Err(e); }
                };
                else_stmts.push(nested);
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
                self.def_init_bits = nssa_merkle_core::def_init_merge_if_else(then_bits, self.def_init_bits);
                seq_sw_stmts(else_stmts)
            }
        };
        self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth);
        Ok(StoreWorldStmt::IfNz { cond, then_body: Box::new(seq_sw_stmts(then_stmts)), else_body: Box::new(else_body) })
    }

    fn parse_for_stmt(
        &mut self, rest: &str, line_no: usize, outer_stmts: &mut Vec<StoreWorldStmt>,
        #[cfg(feature = "experimental-vcgen-annotations")] pending_invs: Vec<(usize, String)>,
    ) -> Result<StoreWorldStmt, AstError> {
        let next_depth = nssa_merkle_core::check_enter_nesting_depth(self.nesting_depth).map_err(|_| {
            coded_err("E_SW_NESTING_TOO_DEEP", line_no, format!("control-flow nesting depth exceeds maximum {MAX_SW_NESTING_DEPTH}"))
        })?;
        let header = rest.strip_suffix('{').ok_or_else(|| parse_err(line_no, "`for` header must end with `{`"))?.trim();
        let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| parse_err(line_no, "expected `for %i in 0..<count> {`"))?;
        let count_tok = range_raw.trim().strip_prefix("0..").ok_or_else(|| parse_err(line_no, format!("`for` range must start with `0..`, got `{range_raw}`")))?;
        let count_slot = self.resolve_operand(count_tok.trim(), line_no, outer_stmts)?;
        let pre_defined = self.defined.clone();
        let pre_bits = self.def_init_bits;
        let iter_slot = self.define_var(iter_raw.trim(), line_no)?;
        if iter_slot == count_slot {
            self.defined = pre_defined;
            self.def_init_bits = pre_bits;
            return Err(parse_err(line_no, "`for` iterator slot must differ from count slot"));
        }
        #[cfg(feature = "experimental-vcgen-annotations")]
        self.vcgen.finish_loop_invs(pending_invs, iter_slot, count_slot, &self.slots, &self.defined)?;
        self.nesting_depth = next_depth;
        self.loop_depth = self.loop_depth.saturating_add(1);
        let body_res = self.parse_block(BlockMode::ClosedOnly);
        self.loop_depth = self.loop_depth.saturating_sub(1);
        self.nesting_depth = nssa_merkle_core::exit_nesting_depth(self.nesting_depth);
        let (body_stmts, _, _) = body_res?;
        let body_out_bits = self.def_init_bits;
        self.defined = pre_defined;
        self.def_init_bits = nssa_merkle_core::def_init_after_for_loop(pre_bits, body_out_bits);
        Ok(StoreWorldStmt::ForLoop { count_slot, iter_slot, body: Box::new(seq_sw_stmts(body_stmts)) })
    }
}

/// Parse a `StoreWorld` `.nssa` source string using a caller-supplied [`CalleeLookup`] resolver.
pub fn parse_store_world_ssa_with_resolver<R: CalleeLookup>(
    src: &str, resolver: &R,
) -> Result<StoreWorldSsaProgram, AstError> {
    if let Err(err) = nssa_parser_core::validate_nssa_source_envelope(src.as_bytes(), MAX_STORE_WORLD_SSA_BYTES)
        .and_then(|()| nssa_parser_core::validate_nssa_source_structure(src.as_bytes()).map(|_| ()))
    {
        let code = match err {
            NssaParserCoreError::TrailingSource => "E_SW_TRAILING_SOURCE",
            NssaParserCoreError::NestingDepthExceeded => "E_SW_NESTING_TOO_DEEP",
            NssaParserCoreError::UnreachableAfterRet => "E_SW_UNREACHABLE_AFTER_RET",
            NssaParserCoreError::BreakOutsideLoop => "E_SW_BREAK_OUTSIDE_LOOP",
            NssaParserCoreError::SourceTooLarge | NssaParserCoreError::InvalidUtf8 | NssaParserCoreError::EmptyIdent | NssaParserCoreError::InvalidIdent | NssaParserCoreError::MissingVarPrefix | NssaParserCoreError::InvalidVarName | NssaParserCoreError::InvalidImmediate | NssaParserCoreError::LeadingPlusForbidden | NssaParserCoreError::UnmatchedCloseBrace | NssaParserCoreError::UnclosedBlock | NssaParserCoreError::RetNotAtTopLevel | NssaParserCoreError::MissingTopLevelRet | NssaParserCoreError::MalformedCallSyntax | NssaParserCoreError::MissingCallHashBinding | NssaParserCoreError::TooManyArgs | NssaParserCoreError::ZeroSwCallArgs => "E_SW_PARSE",
        };
        return Err(AstError::new(code, format!("StoreWorld .nssa source failed Verus structural validation: {err:?}")));
    }
    SwParser::new(src, resolver).parse_program()
}

/// Parse a leaf `StoreWorld` `.nssa` source string (zero external `call`/`call_sw` edges).
pub fn parse_store_world_ssa(src: &str) -> Result<StoreWorldSsaProgram, AstError> {
    parse_store_world_ssa_with_resolver(src, &EmptyCalleeResolver)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pass3_p1_parse_store_world_runs_verus_structural_gate_before_recursion() {
        let mut deep_else_if = String::from("fn chain(%a: i64) -> i64 {\n  if %a {\n    %x = const 1\n");
        for _ in 0..64 {
            deep_else_if.push_str("  } else if %a {\n    %x = const 2\n");
        }
        deep_else_if.push_str("  }\n  ret %a\n}\n");
        let err = parse_store_world_ssa(&deep_else_if).expect_err("65-branch else-if must fail");
        assert_eq!(err.code, "E_SW_NESTING_TOO_DEEP");

        let nested_trailing = "fn f(%a: i64) -> i64 {\n  if %a {\n    %x = const 1\n  } junk\n  ret %a\n}\n";
        let err = parse_store_world_ssa(nested_trailing).expect_err("nested trailing must fail");
        assert_eq!(err.code, "E_SW_TRAILING_SOURCE");
    }
}
