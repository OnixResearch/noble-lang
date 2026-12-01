#![forbid(unsafe_code)]
//! NSSA-1B: Scalar-with-`call` Noble SSA IR, Parser, Alpha-Normalized BLAKE3 Identity,
//! Hash-Bound Callee Resolver, and Exact Reference Interpreter.
//!
//! 100% aligned with `X86_64CallLinkSem.lean` (`ScalarBinOp`, `LoadWidth`, `ScalarCallStmt`,
//! `ScalarCallProg`, `LinkEntry`).

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::callees::{eval_builtin_callee, BuiltinCalleeKind, CalleeRecord, CalleeRegistry};
use crate::error::{blake3_domain, CallError, NSSA1_CALL_MERKLE_DOMAIN};

/// Exact binary operators supported by `X86_64CallLinkSem.ScalarBinOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ScalarBinOp {
    Add,
    Sub,
    Mul,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}

impl ScalarBinOp {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Add => ".add",
            Self::Sub => ".sub",
            Self::Mul => ".mul",
            Self::Band => ".band",
            Self::Bor => ".bor",
            Self::Bxor => ".bxor",
            Self::Shl => ".shl",
            Self::Shr => ".shr",
            Self::Eq => ".eq",
            Self::Ne => ".ne",
            Self::Ult => ".ult",
            Self::Ule => ".ule",
            Self::Slt => ".slt",
            Self::Sle => ".sle",
        }
    }

    pub fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
            Self::Band => 4,
            Self::Bor => 5,
            Self::Bxor => 6,
            Self::Shl => 7,
            Self::Shr => 8,
            Self::Eq => 9,
            Self::Ne => 10,
            Self::Ult => 11,
            Self::Ule => 12,
            Self::Slt => 13,
            Self::Sle => 14,
        }
    }

    pub fn eval(self, a: u64, b: u64) -> u64 {
        match self {
            Self::Add => a.wrapping_add(b),
            Self::Sub => a.wrapping_sub(b),
            Self::Mul => a.wrapping_mul(b),
            Self::Band => a & b,
            Self::Bor => a | b,
            Self::Bxor => a ^ b,
            Self::Shl => a.wrapping_shl((b & 63) as u32),
            Self::Shr => a.wrapping_shr((b & 63) as u32),
            Self::Eq => u64::from(a == b),
            Self::Ne => u64::from(a != b),
            Self::Ult => u64::from(a < b),
            Self::Ule => u64::from(a <= b),
            Self::Slt => u64::from((a as i64) < (b as i64)),
            Self::Sle => u64::from((a as i64) <= (b as i64)),
        }
    }
}

/// Exact memory load widths supported by `X86_64CallLinkSem.LoadWidth`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LoadWidth {
    U8,
    U16,
    U32,
    U64,
}

impl LoadWidth {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::U8 => ".u8",
            Self::U16 => ".u16",
            Self::U32 => ".u32",
            Self::U64 => ".u64",
        }
    }

    pub fn canonical_tag(self) -> u8 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 3,
            Self::U64 => 4,
        }
    }

    pub fn byte_len(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

/// Exact statement AST matching `X86_64CallLinkSem.ScalarCallStmt`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScalarCallStmt {
    Nop,
    SetConst {
        dst: usize,
        imm: u64,
    },
    Copy {
        dst: usize,
        src: usize,
    },
    BinOp {
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    Load {
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
    },
    Call {
        dst: usize,
        callee_idx: usize,
        callee_hash: String,
        args: Vec<usize>,
    },
    IfNz {
        cond: usize,
        then_body: Box<ScalarCallStmt>,
        else_body: Box<ScalarCallStmt>,
    },
    ForLoop {
        count_slot: usize,
        iter_slot: usize,
        body: Box<ScalarCallStmt>,
    },
    Pair(Box<ScalarCallStmt>, Box<ScalarCallStmt>),
}

impl ScalarCallStmt {
    /// Build a balanced binary `Pair` tree (`O(log N)` AST depth for `nanoda_bin` 8 MB stack!).
    pub fn seq_balanced(stmts: Vec<ScalarCallStmt>) -> ScalarCallStmt {
        let non_nop: Vec<ScalarCallStmt> = stmts
            .into_iter()
            .filter(|s| !matches!(s, ScalarCallStmt::Nop))
            .collect();
        fn build(slice: &[ScalarCallStmt]) -> ScalarCallStmt {
            match slice.len() {
                0 => ScalarCallStmt::Nop,
                1 => slice[0].clone(),
                n => {
                    let mid = n / 2;
                    ScalarCallStmt::Pair(Box::new(build(&slice[..mid])), Box::new(build(&slice[mid..])))
                }
            }
        }
        build(&non_nop)
    }

    /// Count leaf statements in this tree (for diagnostics).
    pub fn stmt_count(&self) -> usize {
        match self {
            Self::Nop => 0,
            Self::SetConst { .. }
            | Self::Copy { .. }
            | Self::BinOp { .. }
            | Self::Load { .. }
            | Self::Call { .. } => 1,
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => 1 + then_body.stmt_count() + else_body.stmt_count(),
            Self::ForLoop { body, .. } => 1 + body.stmt_count(),
            Self::Pair(a, b) => a.stmt_count() + b.stmt_count(),
        }
    }

    /// Count call sites in this tree.
    pub fn call_count(&self) -> usize {
        match self {
            Self::Call { .. } => 1,
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => then_body.call_count() + else_body.call_count(),
            Self::ForLoop { body, .. } => body.call_count(),
            Self::Pair(a, b) => a.call_count() + b.call_count(),
            _ => 0,
        }
    }
}

/// Resolved callee entry attached to a parsed `ScalarCallModule`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedCallee {
    pub callee_idx: usize,
    pub kind: BuiltinCalleeKind,
    pub canonical_name: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub lean_contract_ident: String,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub text_bytes: Vec<u8>,
}

impl ResolvedCallee {
    fn from_record(callee_idx: usize, rec: &CalleeRecord) -> Self {
        Self {
            callee_idx,
            kind: rec.kind,
            canonical_name: rec.canonical_name.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            lean_contract_ident: rec.lean_contract_ident.clone(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            text_bytes: rec.text_bytes.clone(),
        }
    }
}

/// Parameter kind annotation from `.nssa` header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ParamKind {
    BufU8,
    BufU64,
    I64,
}

/// Parsed parameter descriptor.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamDesc {
    pub name: String,
    pub kind: ParamKind,
    pub slot: usize,
}

/// Exact program structure matching `X86_64CallLinkSem.ScalarCallProg`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalarCallProg {
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub body: ScalarCallStmt,
    pub ret_slot: usize,
}

/// Full parsed + hash-resolved Noble SSA caller unit ready for x86_64 compilation & linking.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedScalarCallFn {
    pub fn_name: String,
    pub params: Vec<ParamDesc>,
    pub prog: ScalarCallProg,
    pub callees: Vec<ResolvedCallee>,
    /// Canonical alpha-normalized Unison-style BLAKE3 identity (independent of var/fn names).
    pub canonical_ssa_blake3: String,
}

/// Compute canonical alpha-normalized BLAKE3 of a `ScalarCallProg` + resolved callees.
///
/// Renaming variables, renaming the function, changing whitespace, or changing comments yields
/// the exact same 64-hex BLAKE3 digest!
pub fn compute_canonical_prog_blake3(prog: &ScalarCallProg, callees: &[ResolvedCallee]) -> String {
    let mut buf = Vec::with_capacity(512);
    buf.extend_from_slice(&(prog.num_slots as u32).to_le_bytes());
    buf.extend_from_slice(&(prog.frame_bytes as u32).to_le_bytes());
    buf.extend_from_slice(&(prog.ret_slot as u32).to_le_bytes());
    buf.extend_from_slice(&(callees.len() as u32).to_le_bytes());
    for c in callees {
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes());
        buf.push(0);
    }
    fn encode_stmt(stmt: &ScalarCallStmt, out: &mut Vec<u8>) {
        match stmt {
            ScalarCallStmt::Nop => out.push(0x00),
            ScalarCallStmt::SetConst { dst, imm } => {
                out.push(0x01);
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&imm.to_le_bytes());
            }
            ScalarCallStmt::Copy { dst, src } => {
                out.push(0x02);
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*src as u32).to_le_bytes());
            }
            ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
                out.push(0x03);
                out.push(op.canonical_tag());
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*lhs as u32).to_le_bytes());
                out.extend_from_slice(&(*rhs as u32).to_le_bytes());
            }
            ScalarCallStmt::Load {
                width,
                dst,
                base,
                idx,
            } => {
                out.push(0x04);
                out.push(width.canonical_tag());
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*base as u32).to_le_bytes());
                out.extend_from_slice(&(*idx as u32).to_le_bytes());
            }
            ScalarCallStmt::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => {
                out.push(0x05);
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*callee_idx as u32).to_le_bytes());
                out.extend_from_slice(callee_hash.as_bytes());
                out.push(0);
                out.extend_from_slice(&(args.len() as u32).to_le_bytes());
                for &a in args {
                    out.extend_from_slice(&(a as u32).to_le_bytes());
                }
            }
            ScalarCallStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                out.push(0x06);
                out.extend_from_slice(&(*cond as u32).to_le_bytes());
                encode_stmt(then_body, out);
                encode_stmt(else_body, out);
            }
            ScalarCallStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                out.push(0x07);
                out.extend_from_slice(&(*count_slot as u32).to_le_bytes());
                out.extend_from_slice(&(*iter_slot as u32).to_le_bytes());
                encode_stmt(body, out);
            }
            ScalarCallStmt::Pair(a, b) => {
                out.push(0x08);
                encode_stmt(a, out);
                encode_stmt(b, out);
            }
        }
    }
    encode_stmt(&prog.body, &mut buf);
    blake3_domain(NSSA1_CALL_MERKLE_DOMAIN, &buf)
}

// ============================================================================
// Recursive-Descent Parser for Noble SSA-with-`call` (`.nssa`)
// ============================================================================

struct Parser<'a> {
    lines: Vec<(usize, String)>,
    pos: usize,
    registry: &'a CalleeRegistry,
    slots: BTreeMap<String, usize>,
    next_slot: usize,
    callees: Vec<ResolvedCallee>,
    callee_by_raw_hash: BTreeMap<String, usize>,
}

impl<'a> Parser<'a> {
    fn new(source: &str, registry: &'a CalleeRegistry) -> Self {
        let mut lines = Vec::new();
        for (idx, raw) in source.lines().enumerate() {
            let stripped = strip_line_comment(raw).trim();
            if !stripped.is_empty() {
                lines.push((idx + 1, stripped.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            registry,
            slots: BTreeMap::new(),
            next_slot: 4, // slots 0..3 reserved for System V args (rdi, rsi, rdx, rcx)
            callees: Vec::new(),
            callee_by_raw_hash: BTreeMap::new(),
        }
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    fn get_or_alloc_var(&mut self, name: &str) -> Result<usize, CallError> {
        let key = validate_var_name(name)?;
        if let Some(&s) = self.slots.get(&key) {
            return Ok(s);
        }
        let s = self.next_slot;
        self.next_slot += 1;
        self.slots.insert(key, s);
        Ok(s)
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_var_name(name)?;
        self.slots.get(&key).copied().ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: undefined SSA variable `{name}`"),
            )
        })
    }

    fn resolve_operand(
        &mut self,
        tok: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<usize, CallError> {
        let t = tok.trim();
        if t.starts_with('%') {
            self.lookup_var(t, line_no)
        } else {
            let imm = parse_u64_imm(t, line_no)?;
            let tmp = self.alloc_temp_slot();
            stmts.push(ScalarCallStmt::SetConst { dst: tmp, imm });
            Ok(tmp)
        }
    }

    fn resolve_callee_entry(
        &mut self,
        hash_selector: &str,
        arity: usize,
    ) -> Result<(usize, String), CallError> {
        let rec = self.registry.resolve_by_hash(hash_selector, arity)?;
        if let Some(&idx) = self.callee_by_raw_hash.get(&rec.raw_text_blake3) {
            return Ok((idx, rec.raw_text_blake3.clone()));
        }
        let idx = self.callees.len();
        self.callees.push(ResolvedCallee::from_record(idx, rec));
        self.callee_by_raw_hash
            .insert(rec.raw_text_blake3.clone(), idx);
        Ok((idx, rec.raw_text_blake3.clone()))
    }

    fn parse_function(&mut self) -> Result<ParsedScalarCallFn, CallError> {
        let (line_no, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| CallError::new("E_CALL_PARSE", "empty .nssa source"))?;
        self.pos += 1;

        let rest = header.strip_prefix("fn ").ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `fn <name>(...) -> i64 {{`"),
            )
        })?;
        let open_paren = rest.find('(').ok_or_else(|| {
            CallError::new("E_CALL_PARSE", format!("line {line_no}: missing `(`"))
        })?;
        let close_paren = rest.find(')').ok_or_else(|| {
            CallError::new("E_CALL_PARSE", format!("line {line_no}: missing `)`"))
        })?;
        let fn_name = rest[..open_paren].trim().to_string();
        if fn_name.is_empty() {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: empty function name"),
            ));
        }
        let after_paren = rest[close_paren + 1..].trim();
        if !after_paren.ends_with('{') {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: function header must end with `{{`"),
            ));
        }

        let params_str = rest[open_paren + 1..close_paren].trim();
        let mut params = Vec::new();
        if !params_str.is_empty() {
            for (slot_idx, raw_param) in params_str.split(',').enumerate() {
                if slot_idx >= 4 {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: System V ABI supports at most 4 parameters"),
                    ));
                }
                let p = raw_param.trim();
                let (kind, name) = if let Some(v) = p.strip_prefix("buf.u8 ") {
                    (ParamKind::BufU8, v.trim())
                } else if let Some(v) = p.strip_prefix("buf ") {
                    (ParamKind::BufU64, v.trim())
                } else if let Some((v, ty)) = p.split_once(':') {
                    let ty = ty.trim();
                    if ty != "i64" {
                        return Err(CallError::new(
                            "E_CALL_PARSE",
                            format!("line {line_no}: unsupported param type `{ty}`"),
                        ));
                    }
                    (ParamKind::I64, v.trim())
                } else {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: invalid parameter syntax `{p}`"),
                    ));
                };
                let vname = validate_var_name(name)?;
                if self.slots.insert(vname.clone(), slot_idx).is_some() {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: duplicate parameter `{vname}`"),
                    ));
                }
                params.push(ParamDesc {
                    name: vname,
                    kind,
                    slot: slot_idx,
                });
            }
        }

        let (stmts, ret_opt) = self.parse_block(true)?;
        let ret_slot = ret_opt.ok_or_else(|| {
            CallError::new("E_CALL_PARSE", "function body missing `ret <operand>`")
        })?;

        let num_slots = self.next_slot.max(4);
        let raw_frame = num_slots * 8;
        let frame_bytes = (raw_frame + 15) & !15;
        let body = ScalarCallStmt::seq_balanced(stmts);
        let prog = ScalarCallProg {
            num_slots,
            frame_bytes,
            body,
            ret_slot,
        };
        let canonical_ssa_blake3 = compute_canonical_prog_blake3(&prog, &self.callees);
        Ok(ParsedScalarCallFn {
            fn_name,
            params,
            prog,
            callees: self.callees.clone(),
            canonical_ssa_blake3,
        })
    }

    /// Parse statements until `}` (or `yield` in expression blocks, or `ret` at top-level).
    /// Returns `(stmts, optional_yield_or_ret_slot)`.
    fn parse_block(
        &mut self,
        is_top_level: bool,
    ) -> Result<(Vec<ScalarCallStmt>, Option<usize>), CallError> {
        let mut stmts = Vec::new();
        let mut yield_or_ret: Option<usize> = None;

        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos += 1;

            if line == "}" {
                return Ok((stmts, yield_or_ret));
            }
            if line.starts_with("} else") {
                // Handled by caller (`if`), rewind one line.
                self.pos -= 1;
                return Ok((stmts, yield_or_ret));
            }

            if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `ret` only allowed at function top level"),
                    ));
                }
                let s = self.resolve_operand(arg, line_no, &mut stmts)?;
                yield_or_ret = Some(s);
                continue;
            }

            if let Some(arg) = line.strip_prefix("yield ") {
                if is_top_level {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `yield` only allowed inside `if`/`iterate`"),
                    ));
                }
                let s = self.resolve_operand(arg, line_no, &mut stmts)?;
                yield_or_ret = Some(s);
                continue;
            }

            // `if <cond> {` (statement form without assignment)
            if let Some(rest) = line.strip_prefix("if ") {
                let stmt = self.parse_if_stmt(rest, line_no, None, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }

            // `for %i in 0..<count> {`
            if let Some(rest) = line.strip_prefix("for ") {
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }

            // `set %var = <rhs>` or `%var = <rhs>`
            let assign_line = line.strip_prefix("set ").unwrap_or(&line);
            if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
                let lhs = lhs_raw.trim();
                let rhs = rhs_raw.trim();
                self.parse_assignment(lhs, rhs, line_no, &mut stmts)?;
                continue;
            }

            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: unrecognized statement `{line}`"),
            ));
        }

        Err(CallError::new("E_CALL_PARSE", "unexpected EOF before `}`"))
    }

    fn parse_assignment(
        &mut self,
        lhs: &str,
        rhs: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<(), CallError> {
        // Check `if <cond> {` expression form: `%dst = if %cond { ... yield X } else { ... yield Y }`
        if let Some(rest) = rhs.strip_prefix("if ") {
            let dst = self.get_or_alloc_var(lhs)?;
            let stmt = self.parse_if_stmt(rest, line_no, Some(dst), stmts)?;
            stmts.push(stmt);
            return Ok(());
        }

        // Check `iterate <count> (%i, %acc = <init>) { ... yield <next> }`
        if let Some(rest) = rhs.strip_prefix("iterate ") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_iterate_stmt(rest, line_no, dst, stmts)?;
            return Ok(());
        }

        // Check `call @name#<hash>(args...)` or `call #<hash>(args...)`
        if let Some(rest) = rhs.strip_prefix("call ") {
            let stmt = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
            return Ok(());
        }

        // Check `buf.load.* <base>, <idx>`
        if let Some(rest) = rhs.strip_prefix("buf.load.") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_buf_load(dst, rest, line_no, stmts)?;
            return Ok(());
        }

        // Check `i64.<op> <a >, <b>`
        if let Some(rest) = rhs.strip_prefix("i64.") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_i64_binop(dst, rest, line_no, stmts)?;
            return Ok(());
        }

        // Check `const <imm>`
        if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_u64_imm(imm_str.trim(), line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::SetConst { dst, imm });
            return Ok(());
        }

        // Check `copy %src`
        if let Some(src_str) = rhs.strip_prefix("copy ") {
            let src = self.lookup_var(src_str.trim(), line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::Copy { dst, src });
            return Ok(());
        }

        // Plain `%dst = %src` or `%dst = <imm>`
        if rhs.starts_with('%') {
            let src = self.lookup_var(rhs, line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::Copy { dst, src });
            return Ok(());
        }

        let imm = parse_u64_imm(rhs, line_no)?;
        let dst = self.get_or_alloc_var(lhs)?;
        stmts.push(ScalarCallStmt::SetConst { dst, imm });
        Ok(())
    }

    fn parse_call_rhs(
        &mut self,
        lhs: &str,
        call_expr: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<ScalarCallStmt, CallError> {
        let open = call_expr.find('(').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `(` in call `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `)` in call `{call_expr}`"),
            )
        })?;
        let target = call_expr[..open].trim();
        let hash_selector = if let Some((_, h)) = target.split_once('#') {
            h.trim()
        } else {
            return Err(CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "line {line_no}: call target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            ));
        };

        let args_str = call_expr[open + 1..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                let s = self.resolve_operand(raw_arg.trim(), line_no, stmts)?;
                arg_slots.push(s);
            }
        }
        if arg_slots.len() > 4 {
            return Err(CallError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "line {line_no}: call passes {} args (System V ABI max is 4)",
                    arg_slots.len()
                ),
            ));
        }

        let (callee_idx, callee_hash) = self.resolve_callee_entry(hash_selector, arg_slots.len())?;
        let dst = self.get_or_alloc_var(lhs)?;
        Ok(ScalarCallStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args: arg_slots,
        })
    }

    fn parse_buf_load(
        &mut self,
        dst: usize,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<(), CallError> {
        let (kind, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid `buf.load.{rest}`"),
            )
        })?;
        let (base_tok, idx_tok) = ops.split_once(',').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `buf.load.{kind}` expects `base, idx`"),
            )
        })?;
        let base = self.resolve_operand(base_tok, line_no, stmts)?;
        let idx = self.resolve_operand(idx_tok, line_no, stmts)?;

        match kind.trim() {
            "u8" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U8,
                dst,
                base,
                idx,
            }),
            "u16" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U16,
                dst,
                base,
                idx,
            }),
            "u32" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U32,
                dst,
                base,
                idx,
            }),
            "u64" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U64,
                dst,
                base,
                idx,
            }),
            "u16be" => {
                // Desugar cleanly to 2x `load.u8` + `(b0 << 8) | b1` (zero extra Lean opcodes!).
                let b0 = self.alloc_temp_slot();
                let c1 = self.alloc_temp_slot();
                let idx1 = self.alloc_temp_slot();
                let b1 = self.alloc_temp_slot();
                let c8 = self.alloc_temp_slot();
                let hi = self.alloc_temp_slot();
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b0,
                    base,
                    idx,
                });
                stmts.push(ScalarCallStmt::SetConst { dst: c1, imm: 1 });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx1,
                    lhs: idx,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b1,
                    base,
                    idx: idx1,
                });
                stmts.push(ScalarCallStmt::SetConst { dst: c8, imm: 8 });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: hi,
                    lhs: b0,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst,
                    lhs: hi,
                    rhs: b1,
                });
            }
            "u32be" => {
                let c8 = self.alloc_temp_slot();
                let c1 = self.alloc_temp_slot();
                let b0 = self.alloc_temp_slot();
                let idx1 = self.alloc_temp_slot();
                let b1 = self.alloc_temp_slot();
                let idx2 = self.alloc_temp_slot();
                let b2 = self.alloc_temp_slot();
                let idx3 = self.alloc_temp_slot();
                let b3 = self.alloc_temp_slot();
                let acc1 = self.alloc_temp_slot();
                let acc2 = self.alloc_temp_slot();
                let acc3 = self.alloc_temp_slot();
                let acc4 = self.alloc_temp_slot();
                let acc5 = self.alloc_temp_slot();
                stmts.push(ScalarCallStmt::SetConst { dst: c8, imm: 8 });
                stmts.push(ScalarCallStmt::SetConst { dst: c1, imm: 1 });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b0,
                    base,
                    idx,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx1,
                    lhs: idx,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b1,
                    base,
                    idx: idx1,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: acc1,
                    lhs: b0,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst: acc2,
                    lhs: acc1,
                    rhs: b1,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx2,
                    lhs: idx1,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b2,
                    base,
                    idx: idx2,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: acc3,
                    lhs: acc2,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst: acc4,
                    lhs: acc3,
                    rhs: b2,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx3,
                    lhs: idx2,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b3,
                    base,
                    idx: idx3,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: acc5,
                    lhs: acc4,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst,
                    lhs: acc5,
                    rhs: b3,
                });
            }
            other => {
                return Err(CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: unsupported load width `buf.load.{other}`"),
                ));
            }
        }
        Ok(())
    }

    fn parse_i64_binop(
        &mut self,
        dst: usize,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<(), CallError> {
        let (op_name, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid `i64.{rest}`"),
            )
        })?;
        let (lhs_tok, rhs_tok) = ops.split_once(',').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `i64.{op_name}` expects two comma-separated operands"),
            )
        })?;
        let lhs = self.resolve_operand(lhs_tok, line_no, stmts)?;
        let rhs = self.resolve_operand(rhs_tok, line_no, stmts)?;

        let (op, a, b) = match op_name.trim() {
            "add" => (ScalarBinOp::Add, lhs, rhs),
            "sub" => (ScalarBinOp::Sub, lhs, rhs),
            "mul" => (ScalarBinOp::Mul, lhs, rhs),
            "and" => (ScalarBinOp::Band, lhs, rhs),
            "or" => (ScalarBinOp::Bor, lhs, rhs),
            "xor" => (ScalarBinOp::Bxor, lhs, rhs),
            "shl" => (ScalarBinOp::Shl, lhs, rhs),
            "shr" => (ScalarBinOp::Shr, lhs, rhs),
            "eq" => (ScalarBinOp::Eq, lhs, rhs),
            "ne" => (ScalarBinOp::Ne, lhs, rhs),
            "ult" => (ScalarBinOp::Ult, lhs, rhs),
            "ule" => (ScalarBinOp::Ule, lhs, rhs),
            "ugt" => (ScalarBinOp::Ult, rhs, lhs),
            "uge" => (ScalarBinOp::Ule, rhs, lhs),
            "lt" | "slt" => (ScalarBinOp::Slt, lhs, rhs),
            "le" | "sle" => (ScalarBinOp::Sle, lhs, rhs),
            "gt" | "sgt" => (ScalarBinOp::Slt, rhs, lhs),
            "ge" | "sge" => (ScalarBinOp::Sle, rhs, lhs),
            other => {
                return Err(CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: unsupported binary op `i64.{other}`"),
                ));
            }
        };
        stmts.push(ScalarCallStmt::BinOp {
            op,
            dst,
            lhs: a,
            rhs: b,
        });
        Ok(())
    }

    fn parse_if_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        yield_dst: Option<usize>,
        outer_stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<ScalarCallStmt, CallError> {
        let cond_str = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `if` header must end with `{{`"),
                )
            })?
            .trim();
        let cond = self.resolve_operand(cond_str, line_no, outer_stmts)?;
        let (mut then_stmts, then_yield) = self.parse_block(false)?;
        if let Some(dst) = yield_dst {
            let y = then_yield.ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: value-producing `if` missing `yield` in then-branch"),
                )
            })?;
            then_stmts.push(ScalarCallStmt::Copy { dst, src: y });
        }

        // Check for `} else {`
        let else_body = if let Some((_, next_line)) = self.lines.get(self.pos) {
            if next_line == "} else {" {
                self.pos += 1;
                let (mut else_stmts, else_yield) = self.parse_block(false)?;
                if let Some(dst) = yield_dst {
                    let y = else_yield.ok_or_else(|| {
                        CallError::new(
                            "E_CALL_PARSE",
                            format!(
                                "line {line_no}: value-producing `if` missing `yield` in else-branch"
                            ),
                        )
                    })?;
                    else_stmts.push(ScalarCallStmt::Copy { dst, src: y });
                }
                ScalarCallStmt::seq_balanced(else_stmts)
            } else {
                if yield_dst.is_some() {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: value-producing `if` requires `}} else {{`"),
                    ));
                }
                ScalarCallStmt::Nop
            }
        } else {
            ScalarCallStmt::Nop
        };

        Ok(ScalarCallStmt::IfNz {
            cond,
            then_body: Box::new(ScalarCallStmt::seq_balanced(then_stmts)),
            else_body: Box::new(else_body),
        })
    }

    fn parse_for_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer_stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<ScalarCallStmt, CallError> {
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `for` header must end with `{{`"),
                )
            })?
            .trim();
        let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `for %i in 0..<count> {{`"),
            )
        })?;
        let count_tok = range_raw
            .trim()
            .strip_prefix("0..")
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `for` range must be `0..<count>`"),
                )
            })?
            .trim();
        let count_slot_raw = self.resolve_operand(count_tok, line_no, outer_stmts)?;
        let iter_slot = self.get_or_alloc_var(iter_raw.trim())?;
        // Ensure `iter_slot != count_slot` (required by `X86_64CallLinkSem.forLoop`!)
        let count_slot = if count_slot_raw == iter_slot {
            let tmp = self.alloc_temp_slot();
            outer_stmts.push(ScalarCallStmt::Copy {
                dst: tmp,
                src: count_slot_raw,
            });
            tmp
        } else {
            count_slot_raw
        };
        let (body_stmts, _) = self.parse_block(false)?;
        Ok(ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(ScalarCallStmt::seq_balanced(body_stmts)),
        })
    }

    fn parse_iterate_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        dst: usize,
        outer_stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<(), CallError> {
        // Syntax: `iterate <count> (%i, %acc = <init>) { ... yield <next> }`
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `iterate` header must end with `{{`"),
                )
            })?
            .trim();
        let open = header.find('(').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `(` in iterate header"),
            )
        })?;
        let close = header.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `)` in iterate header"),
            )
        })?;
        let count_tok = header[..open].trim();
        let inner = header[open + 1..close].trim();
        let (iter_raw, acc_part) = inner.split_once(',').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `(%i, %acc = <init>)` in iterate"),
            )
        })?;
        let (acc_raw, init_raw) = acc_part.split_once('=').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `%acc = <init>` in iterate"),
            )
        })?;

        let count_slot_raw = self.resolve_operand(count_tok, line_no, outer_stmts)?;
        let init_slot = self.resolve_operand(init_raw.trim(), line_no, outer_stmts)?;
        let iter_slot = self.get_or_alloc_var(iter_raw.trim())?;
        let acc_slot = self.get_or_alloc_var(acc_raw.trim())?;

        // Copy count into dedicated slot so `iter_slot != count_slot` and mutations cannot alias it.
        let count_slot = self.alloc_temp_slot();
        outer_stmts.push(ScalarCallStmt::Copy {
            dst: count_slot,
            src: count_slot_raw,
        });
        outer_stmts.push(ScalarCallStmt::Copy {
            dst: acc_slot,
            src: init_slot,
        });

        let (mut body_stmts, body_yield) = self.parse_block(false)?;
        let next_slot = body_yield.ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `iterate` body missing `yield <next>`"),
            )
        })?;
        body_stmts.push(ScalarCallStmt::Copy {
            dst: acc_slot,
            src: next_slot,
        });
        outer_stmts.push(ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(ScalarCallStmt::seq_balanced(body_stmts)),
        });
        outer_stmts.push(ScalarCallStmt::Copy {
            dst,
            src: acc_slot,
        });
        Ok(())
    }
}

fn strip_line_comment(line: &str) -> &str {
    if let Some((head, _)) = line.split_once("//") {
        head
    } else {
        line
    }
}

fn validate_var_name(name: &str) -> Result<String, CallError> {
    let t = name.trim();
    if !t.starts_with('%') || t.len() < 2 {
        return Err(CallError::new(
            "E_CALL_PARSE",
            format!("invalid SSA variable name `{name}` (must start with `%`)"),
        ));
    }
    if !t[1..]
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(CallError::new(
            "E_CALL_PARSE",
            format!("invalid characters in SSA variable `{name}`"),
        ));
    }
    Ok(t.to_string())
}

fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, CallError> {
    let t = tok.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|_| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid hex literal `{tok}`"),
            )
        })
    } else if let Some(neg) = t.strip_prefix('-') {
        let v = neg.parse::<u64>().map_err(|_| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid negative literal `{tok}`"),
            )
        })?;
        Ok(0u64.wrapping_sub(v))
    } else {
        t.parse::<u64>().map_err(|_| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid integer literal `{tok}`"),
            )
        })
    }
}

/// Parse a Noble SSA-with-`call` function and resolve every `call` site strictly by BLAKE3 hash.
pub fn parse_nssa_call_fn(
    source: &str,
    registry: &CalleeRegistry,
) -> Result<ParsedScalarCallFn, CallError> {
    let mut p = Parser::new(source, registry);
    p.parse_function()
}

// ============================================================================
// Exact Reference Interpreter for `ParsedScalarCallFn`
// ============================================================================

/// Evaluate a parsed `ScalarCallProg` directly on flat byte memory + 4 System V arguments,
/// returning exact 64-bit `rax` (bit-exact with `X86_64CallLinkSem` & live Zen 5 silicon!).
pub fn eval_scalar_call_fn(
    parsed: &ParsedScalarCallFn,
    args: [u64; 4],
    mem: &mut [u8],
) -> Result<u64, CallError> {
    let mut slots = vec![0u64; parsed.prog.num_slots];
    slots[0] = args[0];
    slots[1] = args[1];
    slots[2] = args[2];
    slots[3] = args[3];

    eval_stmt(&parsed.prog.body, &mut slots, &parsed.callees, mem)?;
    Ok(slots[parsed.prog.ret_slot])
}

fn eval_stmt(
    stmt: &ScalarCallStmt,
    slots: &mut [u64],
    callees: &[ResolvedCallee],
    mem: &mut [u8],
) -> Result<(), CallError> {
    match stmt {
        ScalarCallStmt::Nop => Ok(()),
        ScalarCallStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Ok(())
        }
        ScalarCallStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Ok(())
        }
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = op.eval(slots[*lhs], slots[*rhs]);
            Ok(())
        }
        ScalarCallStmt::Load {
            width,
            dst,
            base,
            idx,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]) as usize;
            let len = width.byte_len();
            let slice = mem.get(addr..addr.saturating_add(len)).ok_or_else(|| {
                CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "load {:?} at [{addr}, +{len}) out of bounds ({})",
                        width,
                        mem.len()
                    ),
                )
            })?;
            let val = match width {
                LoadWidth::U8 => u64::from(slice[0]),
                LoadWidth::U16 => u64::from(u16::from_le_bytes([slice[0], slice[1]])),
                LoadWidth::U32 => {
                    u64::from(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
                }
                LoadWidth::U64 => u64::from_le_bytes([
                    slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
                ]),
            };
            slots[*dst] = val;
            Ok(())
        }
        ScalarCallStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let callee = callees.get(*callee_idx).ok_or_else(|| {
                CallError::new(
                    "E_CALL_UNKNOWN_HASH",
                    format!("callee index {callee_idx} out of range"),
                )
            })?;
            if callee.raw_text_blake3 != *callee_hash {
                return Err(CallError::new(
                    "E_CALL_CALLEE_HASH_MISMATCH",
                    format!(
                        "call site hash `{callee_hash}` != linked callee hash `{}`",
                        callee.raw_text_blake3
                    ),
                ));
            }
            let call_args: Vec<u64> = args.iter().map(|&s| slots[s]).collect();
            let ret = eval_builtin_callee(callee.kind, &call_args, mem)?;
            slots[*dst] = ret;
            Ok(())
        }
        ScalarCallStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_stmt(then_body, slots, callees, mem)
            } else {
                eval_stmt(else_body, slots, callees, mem)
            }
        }
        ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            slots[*iter_slot] = 0;
            loop {
                if slots[*iter_slot] >= slots[*count_slot] {
                    break;
                }
                eval_stmt(body, slots, callees, mem)?;
                slots[*iter_slot] = slots[*iter_slot].wrapping_add(1);
            }
            Ok(())
        }
        ScalarCallStmt::Pair(a, b) => {
            eval_stmt(a, slots, callees, mem)?;
            eval_stmt(b, slots, callees, mem)
        }
    }
}
