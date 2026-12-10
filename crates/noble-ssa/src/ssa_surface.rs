use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::affine_check::{
    audit_lowered_llvm_provenance, AffineProofCertificate, LlvmProvenanceAudit,
};
use crate::ir::{
    blake3_domain, AARCH64_DARWIN_DATALAYOUT, AARCH64_DARWIN_TRIPLE, X86_64_DATALAYOUT,
    X86_64_TRIPLE,
};

/// Exact source-order parameter kind retained before buffer/scalar partitioning (`R42-P1-D`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub enum OrderedSsaParamKind {
    BufWord64,
    BufU8,
    I64,
    F64,
    Other(String),
}

/// A single function parameter in exact source declaration order (`R42-P1-D`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct OrderedSsaParam {
    pub name: String,
    pub kind: OrderedSsaParamKind,
}

/// Artifacts emitted by Noble's explicit ANF/SSA surface view (`noble-ssa/0`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NobleSsaArtifacts {
    pub schema: String,
    pub fn_name: String,
    pub num_buffers: usize,
    pub num_inputs: usize,
    /// Exact source-order parameter vector retained from the parsed AST (`R42-P1-D`).
    #[serde(default = "crate::serde_default_vec")]
    pub ordered_params: Vec<OrderedSsaParam>,
    /// Alpha-normalized canonical BLAKE3 digest: renaming `%a, %b, %tmp` -> `%x, %y, %z`
    /// produces the EXACT same digest so surface names never pollute `noble-codebase` hashes!
    pub alpha_normalized_source: String,
    pub alpha_normalized_blake3: String,
    pub raw_source_blake3: String,
    /// Optional `ngraph-ir/0` elaboration when the function is a pure acyclic `i64` DAG.
    pub ngraph_ir_elaboration: Option<String>,
    pub affine_cert: AffineProofCertificate,
    pub llvm_audit: LlvmProvenanceAudit,
    pub llvm_x86_64_ir: String,
    pub llvm_aarch64_darwin_ir: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SsaTy {
    I64,
    F64,
    Sum,
    Pair,
}

#[derive(Clone, Debug)]
enum SsaVal {
    I64(String),
    F64(String),
    Sum { tag: String, payload: String },
    Pair(Box<SsaVal>, Box<SsaVal>),
}

impl SsaVal {
    fn ty(&self) -> SsaTy {
        match self {
            SsaVal::I64(_) => SsaTy::I64,
            SsaVal::F64(_) => SsaTy::F64,
            SsaVal::Sum { .. } => SsaTy::Sum,
            SsaVal::Pair(_, _) => SsaTy::Pair,
        }
    }
}

#[derive(Clone, Debug)]
enum Operand {
    Var(String),
    Int(i64),
    Float(f64),
}

#[derive(Clone, Debug)]
enum SsaStmt {
    Assign {
        dst: String,
        op: String,
        args: Vec<Operand>,
    },
    Unpair {
        left: String,
        right: String,
        src: String,
    },
    BufLoad {
        dst: String,
        buf: String,
        idx: Operand,
        is_f64: bool,
    },
    BufStore {
        buf: String,
        idx: Operand,
        val: Operand,
        is_f64: bool,
    },
    If {
        dst: String,
        cond: Operand,
        then_body: Vec<SsaStmt>,
        then_yield: Operand,
        else_body: Vec<SsaStmt>,
        else_yield: Operand,
    },
    Case {
        dst: String,
        scrutinee: String,
        inl_var: String,
        inl_body: Vec<SsaStmt>,
        inl_yield: Operand,
        inr_var: String,
        inr_body: Vec<SsaStmt>,
        inr_yield: Operand,
    },
    /// Counted loop with optional explicit SSA accumulator block arg:
    /// `iterate %n (%i) { ... }` or `%out = iterate %n (%i, %acc = 0) { ... yield %acc_next }`
    Iterate {
        dst: Option<String>,
        count: Operand,
        idx_var: String,
        acc_init: Option<(String, Operand)>,
        body: Vec<SsaStmt>,
        acc_yield: Option<Operand>,
    },
    Ret(Operand),
}

#[derive(Clone, Debug)]
struct SsaFunction {
    name: String,
    ordered_params: Vec<OrderedSsaParam>,
    buf_params: Vec<String>,
    scalar_params: Vec<(String, SsaTy)>,
    ret_ty: SsaTy,
    stmts: Vec<SsaStmt>,
}

/// Validates strict Noble ASCII function identifier rules (`^[A-Za-z_][A-Za-z0-9_]*$`).
pub(crate) fn is_valid_noble_fn_ident(name: &str) -> bool {
    let bytes = name.as_bytes();
    let Some((&first, rest)) = bytes.split_first() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_')
        && rest.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockKind {
    TopLevelFn,
    YieldingBranch,
    VoidLoopBody,
}

fn tokenize_ssa(src: &str) -> Vec<String> {
    let mut toks = Vec::with_capacity(src.len().saturating_div(4).max(16));
    for line in src.lines() {
        let code = line.split("//").next().unwrap_or(line);
        let code = code.split('#').next().unwrap_or(code);
        let bytes = code.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let b = bytes[i];
            if b.is_ascii_whitespace() {
                i = i.saturating_add(1);
                continue;
            }
            if bytes[i..].starts_with(b"->") {
                toks.push("->".into());
                i = i.saturating_add(2);
                continue;
            }
            if bytes[i..].starts_with(b"=>") {
                toks.push("=>".into());
                i = i.saturating_add(2);
                continue;
            }
            if matches!(b, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';') {
                toks.push((b as char).to_string());
                i = i.saturating_add(1);
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i];
                if c.is_ascii_whitespace()
                    || matches!(c, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';')
                {
                    break;
                }
                if bytes[i..].starts_with(b"->") || bytes[i..].starts_with(b"=>") {
                    break;
                }
                i = i.saturating_add(code[i..].chars().next().map_or(1, char::len_utf8));
            }
            toks.push(code[start..i].to_string());
        }
    }
    toks
}

struct Parser<'a> {
    toks: &'a [String],
    pos: usize,
    all_defined_vars: BTreeSet<String>,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(String::as_str)
    }

    fn next(&mut self) -> Result<String, String> {
        let t = self
            .toks
            .get(self.pos)
            .ok_or_else(|| "unexpected end of noble-ssa/0 input".to_string())?
            .clone();
        self.pos = self.pos.saturating_add(1);
        Ok(t)
    }

    fn expect(&mut self, expected: &str) -> Result<(), String> {
        let got = self.next()?;
        if got != expected {
            return Err(format!("expected `{expected}`, got `{got}`"));
        }
        Ok(())
    }

    fn skip_semis(&mut self) {
        while self.peek() == Some(";") {
            self.pos = self.pos.saturating_add(1);
        }
    }

    fn define_var(&mut self, name: &str) -> Result<(), String> {
        if !name.starts_with('%') {
            return Err(format!("SSA binding `{name}` must start with `%`"));
        }
        if !self.all_defined_vars.insert(name.to_string()) {
            return Err(format!(
                "E_SSA_REDEF: SSA value `{name}` already defined (single assignment only — no shadowing or mutation!)"
            ));
        }
        Ok(())
    }

    fn parse_ty(&mut self) -> Result<SsaTy, String> {
        match self.next()?.as_str() {
            "i64" => Ok(SsaTy::I64),
            "f64" => Ok(SsaTy::F64),
            other => Err(format!("unsupported noble-ssa/0 type `{other}`")),
        }
    }

    fn parse_operand(&mut self) -> Result<Operand, String> {
        let tok = self.next()?;
        if tok.starts_with('%') {
            return Ok(Operand::Var(tok));
        }
        if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            let u =
                u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex literal `{tok}`"))?;
            return Ok(Operand::Int(u as i64));
        }
        if let Ok(v) = tok.parse::<i64>() {
            return Ok(Operand::Int(v));
        }
        if let Ok(f) = tok.parse::<f64>() {
            return Ok(Operand::Float(f));
        }
        Err(format!("invalid operand `{tok}`"))
    }

    fn parse_fn(&mut self) -> Result<SsaFunction, String> {
        self.expect("fn")?;
        let name = self.next()?;
        if !is_valid_noble_fn_ident(&name) {
            return Err(format!(
                "E_INVALID_FN_NAME: invalid function name `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$)"
            ));
        }
        self.expect("(")?;
        let mut ordered_params = Vec::with_capacity(8);
        let mut buf_params = Vec::with_capacity(8);
        let mut scalar_params = Vec::with_capacity(8);
        let mut seen_non_buf = false;
        while self.peek() != Some(")") {
            if self.peek() == Some("buf") || self.peek() == Some("buf.u8") {
                if seen_non_buf {
                    return Err(format!(
                        "E_ABI_INTERLEAVED_PARAMS: buffer parameter in function `{name}` must precede all scalar/value parameters"
                    ));
                }
                let kw = self.next()?;
                if kw == "buf.u8" {
                    return Err(
                        "E_ABI_UNSUPPORTED_BUF_U8: `buf.u8` is not supported in `noble-ssa/0` surface (use `nssa_module`)"
                            .to_string(),
                    );
                }
                let bname = self.next()?;
                self.define_var(&bname)?;
                ordered_params.push(OrderedSsaParam {
                    name: bname.clone(),
                    kind: OrderedSsaParamKind::BufWord64,
                });
                buf_params.push(bname);
            } else {
                seen_non_buf = true;
                let pname = self.next()?;
                self.define_var(&pname)?;
                self.expect(":")?;
                let ty = self.parse_ty()?;
                let ordered_kind = match ty {
                    SsaTy::I64 => OrderedSsaParamKind::I64,
                    SsaTy::F64 => OrderedSsaParamKind::F64,
                    SsaTy::Sum => OrderedSsaParamKind::Other("Sum".to_string()),
                    SsaTy::Pair => OrderedSsaParamKind::Other("Pair".to_string()),
                };
                ordered_params.push(OrderedSsaParam {
                    name: pname.clone(),
                    kind: ordered_kind,
                });
                scalar_params.push((pname, ty));
            }
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let ret_ty = self.parse_ty()?;
        let (stmts, _) = self.parse_block(BlockKind::TopLevelFn)?;
        Ok(SsaFunction {
            name,
            ordered_params,
            buf_params,
            scalar_params,
            ret_ty,
            stmts,
        })
    }

    fn parse_block(
        &mut self,
        block_kind: BlockKind,
    ) -> Result<(Vec<SsaStmt>, Option<Operand>), String> {
        self.expect("{")?;
        let mut stmts = Vec::with_capacity(16);
        let mut yielded = None;
        let mut seen_ret = false;
        loop {
            self.skip_semis();
            match self.peek() {
                Some("}") => {
                    if block_kind == BlockKind::TopLevelFn && !seen_ret {
                        return Err(
                            "E_MISSING_RET: top-level function body must end with `ret`".to_string(),
                        );
                    }
                    self.next()?;
                    break;
                }
                Some("yield") => {
                    if block_kind != BlockKind::YieldingBranch {
                        return Err(
                            "E_UNEXPECTED_YIELD: `yield` is only permitted at the end of a yielding branch or accumulator loop body"
                                .into(),
                        );
                    }
                    self.next()?;
                    yielded = Some(self.parse_operand()?);
                    self.skip_semis();
                    match self.peek() {
                        Some("}") => {
                            self.next()?;
                            break;
                        }
                        Some(tok) => {
                            return Err(format!(
                                "E_UNREACHABLE_AFTER_YIELD: unexpected token `{tok}` after `yield` (expected `}}`)"
                            ));
                        }
                        None => {
                            return Err(
                                "E_UNREACHABLE_AFTER_YIELD: unexpected EOF after `yield` (expected `}`)"
                                    .into(),
                            );
                        }
                    }
                }
                Some("ret") => {
                    if block_kind != BlockKind::TopLevelFn {
                        return Err(
                            "E_NESTED_RET_FORBIDDEN: `ret` is only permitted as the final statement of a top-level function body"
                                .into(),
                        );
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    stmts.push(SsaStmt::Ret(op));
                    seen_ret = true;
                    self.skip_semis();
                    match self.peek() {
                        Some("}") => {
                            self.next()?;
                            break;
                        }
                        Some(tok) => {
                            return Err(format!(
                                "E_UNREACHABLE_AFTER_RET: unexpected token `{tok}` after `ret` (expected `}}`)"
                            ));
                        }
                        None => {
                            return Err(
                                "E_UNREACHABLE_AFTER_RET: unexpected EOF after `ret` (expected `}`)"
                                    .into(),
                            );
                        }
                    }
                }
                Some("buf.store") | Some("fbuf.store") => {
                    let is_f64 = self.next()? == "fbuf.store";
                    let buf = self.next()?;
                    self.expect(",")?;
                    let idx = self.parse_operand()?;
                    self.expect(",")?;
                    let val = self.parse_operand()?;
                    stmts.push(SsaStmt::BufStore {
                        buf,
                        idx,
                        val,
                        is_f64,
                    });
                }
                Some("iterate") => {
                    stmts.push(self.parse_iterate(None)?);
                }
                Some("(") => {
                    // `(%a, %b) = unpair %p`
                    self.next()?;
                    let left = self.next()?;
                    self.define_var(&left)?;
                    self.expect(",")?;
                    let right = self.next()?;
                    self.define_var(&right)?;
                    self.expect(")")?;
                    self.expect("=")?;
                    self.expect("unpair")?;
                    let src = self.next()?;
                    stmts.push(SsaStmt::Unpair { left, right, src });
                }
                Some(tok) if tok.starts_with('%') => {
                    let dst = self.next()?;
                    self.define_var(&dst)?;
                    self.expect("=")?;
                    match self.peek() {
                        Some("if") => {
                            self.next()?;
                            let cond = self.parse_operand()?;
                            let (then_body, ty) = self.parse_block(BlockKind::YieldingBranch)?;
                            self.expect("else")?;
                            let (else_body, ey) = self.parse_block(BlockKind::YieldingBranch)?;
                            let then_yield = ty.ok_or_else(|| {
                                "expected `yield <val>` at end of `if` then-branch".to_string()
                            })?;
                            let else_yield = ey.ok_or_else(|| {
                                "expected `yield <val>` at end of `if` else-branch".to_string()
                            })?;
                            stmts.push(SsaStmt::If {
                                dst,
                                cond,
                                then_body,
                                then_yield,
                                else_body,
                                else_yield,
                            });
                        }
                        Some("case") => {
                            self.next()?;
                            let scrutinee = self.next()?;
                            self.expect("{")?;
                            self.expect("inl")?;
                            self.expect("(")?;
                            let inl_var = self.next()?;
                            self.define_var(&inl_var)?;
                            self.expect(")")?;
                            self.expect("=>")?;
                            let (inl_body, iy) = self.parse_block(BlockKind::YieldingBranch)?;
                            self.skip_semis();
                            self.expect("inr")?;
                            self.expect("(")?;
                            let inr_var = self.next()?;
                            self.define_var(&inr_var)?;
                            self.expect(")")?;
                            self.expect("=>")?;
                            let (inr_body, ry) = self.parse_block(BlockKind::YieldingBranch)?;
                            self.skip_semis();
                            self.expect("}")?;
                            let inl_yield = iy.ok_or_else(|| {
                                "expected `yield <val>` at end of `case` inl-branch".to_string()
                            })?;
                            let inr_yield = ry.ok_or_else(|| {
                                "expected `yield <val>` at end of `case` inr-branch".to_string()
                            })?;
                            stmts.push(SsaStmt::Case {
                                dst,
                                scrutinee,
                                inl_var,
                                inl_body,
                                inl_yield,
                                inr_var,
                                inr_body,
                                inr_yield,
                            });
                        }
                        Some("iterate") => {
                            stmts.push(self.parse_iterate(Some(dst))?);
                        }
                        Some("buf.load") | Some("fbuf.load") => {
                            let is_f64 = self.next()? == "fbuf.load";
                            let buf = self.next()?;
                            self.expect(",")?;
                            let idx = self.parse_operand()?;
                            stmts.push(SsaStmt::BufLoad {
                                dst,
                                buf,
                                idx,
                                is_f64,
                            });
                        }
                        Some(_) => {
                            let op = self.next()?;
                            let mut args = Vec::new();
                            if !matches!(self.peek(), None | Some("}") | Some(";")) {
                                args.push(self.parse_operand()?);
                                while self.peek() == Some(",") {
                                    self.next()?;
                                    args.push(self.parse_operand()?);
                                }
                            }
                            stmts.push(SsaStmt::Assign { dst, op, args });
                        }
                        None => return Err("unexpected EOF after `=`".into()),
                    }
                }
                other => return Err(format!("unexpected token in noble-ssa/0 block: {other:?}")),
            }
        }
        if block_kind == BlockKind::YieldingBranch && yielded.is_none() {
            return Err("expected `yield <val>` at end of branch block".into());
        }
        if block_kind == BlockKind::TopLevelFn && !seen_ret {
            return Err("E_MISSING_RET: top-level function body must end with `ret`".to_string());
        }
        Ok((stmts, yielded))
    }

    fn parse_iterate(&mut self, dst: Option<String>) -> Result<SsaStmt, String> {
        self.expect("iterate")?;
        let count = self.parse_operand()?;
        self.expect("(")?;
        let idx_var = self.next()?;
        self.define_var(&idx_var)?;
        let mut acc_init = None;
        if self.peek() == Some(",") {
            self.next()?;
            let acc_var = self.next()?;
            self.define_var(&acc_var)?;
            self.expect("=")?;
            let init_val = self.parse_operand()?;
            acc_init = Some((acc_var, init_val));
        }
        self.expect(")")?;
        let block_kind = if acc_init.is_some() {
            BlockKind::YieldingBranch
        } else {
            BlockKind::VoidLoopBody
        };
        let (body, acc_yield) = self.parse_block(block_kind)?;
        Ok(SsaStmt::Iterate {
            dst,
            count,
            idx_var,
            acc_init,
            body,
            acc_yield,
        })
    }
}

/// Alpha-normalizes all `%name` tokens in definition order into `%0`, `%1`, `%2`, ...
/// so renaming SSA variables preserves the exact canonical digest in `noble-codebase`!
pub fn alpha_normalize_ssa(src: &str) -> String {
    let toks = tokenize_ssa(src);
    let mut map: BTreeMap<String, String> = BTreeMap::new();
    let mut out = Vec::with_capacity(toks.len());
    for t in toks {
        if t.starts_with('%') {
            let next_id = map.len();
            let norm = map
                .entry(t)
                .or_insert_with(|| format!("%{next_id}"))
                .clone();
            out.push(norm);
        } else {
            out.push(t);
        }
    }
    out.join(" ")
}

/// Elaborates pure acyclic `i64` SSA functions directly to canonical `ngraph-ir/0`!
fn try_elaborate_to_ngraph(f: &SsaFunction) -> Option<String> {
    if !f.buf_params.is_empty() || f.ret_ty != SsaTy::I64 {
        return None;
    }
    if f.scalar_params.iter().any(|(_, ty)| *ty != SsaTy::I64) {
        return None;
    }
    let mut lines = vec![
        "ngraph-ir/0 ngraph-i64/0".to_string(),
        format!("subject authored-name {}", f.name),
    ];
    for _ in &f.scalar_params {
        lines.push("slot input i64".to_string());
    }
    let mut ids: BTreeMap<String, usize> = f
        .scalar_params
        .iter()
        .enumerate()
        .map(|(slot, (name, _))| {
            lines.push(format!("%{slot} = input {slot}"));
            (name.clone(), slot)
        })
        .collect();
    let mut next_id = f.scalar_params.len();
    let resolve = |op: &Operand,
                   ids: &BTreeMap<String, usize>,
                   lines: &mut Vec<String>,
                   next_id: &mut usize|
     -> Option<usize> {
        match op {
            Operand::Var(v) => ids.get(v).copied(),
            Operand::Int(c) => {
                let id = *next_id;
                *next_id = (*next_id).saturating_add(1);
                lines.push(format!("%{id} = const i64 {c}"));
                Some(id)
            }
            Operand::Float(_) => None,
        }
    };
    let mut ret_id = None;
    let max_ids = f.scalar_params.len().saturating_add(f.stmts.len());
    for stmt in &f.stmts {
        match stmt {
            SsaStmt::Assign { dst, op, args } => {
                if !matches!(op.as_str(), "i64.add" | "i64.sub" | "i64.mul") {
                    return None;
                }
                let [lhs_op, rhs_op] = args.as_slice() else {
                    return None;
                };
                let a = resolve(lhs_op, &ids, &mut lines, &mut next_id)?;
                let b = resolve(rhs_op, &ids, &mut lines, &mut next_id)?;
                let id = next_id;
                next_id = next_id.saturating_add(1);
                lines.push(format!("%{id} = {op} %{a} %{b}"));
                if ids.len() >= max_ids {
                    return None;
                }
                ids.insert(dst.clone(), id);
            }
            SsaStmt::Ret(op) => {
                ret_id = Some(resolve(op, &ids, &mut lines, &mut next_id)?);
            }
            _ => return None,
        }
    }
    lines.push(format!("out %{}", ret_id?));
    Some(lines.join("\n") + "\n")
}

struct SsaEmitter {
    body: String,
    next_tmp: usize,
    next_lbl: usize,
    cur_block: String,
    buf_map: BTreeMap<String, usize>,
    uses_fabs: bool,
    uses_loop_vec: bool,
    linear_ops_checked: usize,
}

impl SsaEmitter {
    fn new(buf_params: &[String]) -> Self {
        let buf_map: BTreeMap<String, usize> = buf_params
            .iter()
            .enumerate()
            .map(|(i, b)| (b.clone(), i))
            .collect();
        Self {
            body: String::new(),
            next_tmp: 0,
            next_lbl: 0,
            cur_block: "entry".into(),
            buf_map,
            uses_fabs: false,
            uses_loop_vec: false,
            linear_ops_checked: 0,
        }
    }

    fn fresh(&mut self, p: &str) -> String {
        let id = self.next_tmp;
        self.next_tmp = self.next_tmp.saturating_add(1);
        format!("%{p}{id}")
    }

    fn fresh_lbl(&mut self, p: &str) -> String {
        let id = self.next_lbl;
        self.next_lbl = self.next_lbl.saturating_add(1);
        format!("{p}_{id}")
    }

    fn emit(&mut self, line: &str) {
        self.body.push_str("  ");
        self.body.push_str(line);
        self.body.push('\n');
    }

    fn emit_lbl(&mut self, lbl: &str) {
        self.body.push_str(lbl);
        self.body.push_str(":\n");
        self.cur_block = lbl.to_string();
    }

    fn eval_op(&self, op: &Operand, env: &BTreeMap<String, SsaVal>) -> Result<SsaVal, String> {
        match op {
            Operand::Var(v) => env
                .get(v)
                .cloned()
                .ok_or_else(|| format!("E_SSA_UNDEF: undefined SSA value `{v}`")),
            Operand::Int(c) => Ok(SsaVal::I64(c.to_string())),
            Operand::Float(f) => Ok(SsaVal::F64(format!("0x{:016X}", f.to_bits()))),
        }
    }

    fn expect_i64(&self, op: &Operand, env: &BTreeMap<String, SsaVal>) -> Result<String, String> {
        match self.eval_op(op, env)? {
            SsaVal::I64(v) => Ok(v),
            other => Err(format!("expected i64 operand, got {other:?}")),
        }
    }

    fn expect_f64(&self, op: &Operand, env: &BTreeMap<String, SsaVal>) -> Result<String, String> {
        match self.eval_op(op, env)? {
            SsaVal::F64(v) => Ok(v),
            other => Err(format!("expected f64 operand, got {other:?}")),
        }
    }

    fn merge_val(&mut self, a: SsaVal, b: SsaVal, ba: &str, bb: &str) -> Result<SsaVal, String> {
        match (a, b) {
            (SsaVal::I64(x), SsaVal::I64(y)) => {
                let p = self.fresh("phi_");
                self.emit(&format!("{p} = phi i64 [ {x}, %{ba} ], [ {y}, %{bb} ]"));
                Ok(SsaVal::I64(p))
            }
            (SsaVal::F64(x), SsaVal::F64(y)) => {
                let p = self.fresh("fphi_");
                self.emit(&format!("{p} = phi double [ {x}, %{ba} ], [ {y}, %{bb} ]"));
                Ok(SsaVal::F64(p))
            }
            (
                SsaVal::Sum {
                    tag: t1,
                    payload: p1,
                },
                SsaVal::Sum {
                    tag: t2,
                    payload: p2,
                },
            ) => {
                let tp = self.fresh("tphi_");
                let pp = self.fresh("pphi_");
                self.emit(&format!("{tp} = phi i1 [ {t1}, %{ba} ], [ {t2}, %{bb} ]"));
                self.emit(&format!("{pp} = phi i64 [ {p1}, %{ba} ], [ {p2}, %{bb} ]"));
                Ok(SsaVal::Sum {
                    tag: tp,
                    payload: pp,
                })
            }
            (SsaVal::Pair(a1, a2), SsaVal::Pair(b1, b2)) => {
                let m1 = self.merge_val(*a1, *b1, ba, bb)?;
                let m2 = self.merge_val(*a2, *b2, ba, bb)?;
                Ok(SsaVal::Pair(Box::new(m1), Box::new(m2)))
            }
            (x, y) => Err(format!("branch yield type mismatch: {x:?} vs {y:?}")),
        }
    }

    fn expect_unary<'a>(op: &str, args: &'a [Operand]) -> Result<&'a Operand, String> {
        match args {
            [a] => Ok(a),
            _ => Err(format!(
                "E_OP_ARITY: `{op}` expects 1 operand, got {}",
                args.len()
            )),
        }
    }

    fn expect_binary<'a>(
        op: &str,
        args: &'a [Operand],
    ) -> Result<(&'a Operand, &'a Operand), String> {
        match args {
            [a, b] => Ok((a, b)),
            _ => Err(format!(
                "E_OP_ARITY: `{op}` expects 2 operands, got {}",
                args.len()
            )),
        }
    }

    fn emit_stmts(
        &mut self,
        stmts: &[SsaStmt],
        env: &mut BTreeMap<String, SsaVal>,
    ) -> Result<Option<SsaVal>, String> {
        for stmt in stmts {
            match stmt {
                SsaStmt::Assign { dst, op, args } => {
                    let val = match op.as_str() {
                        "i64.add" | "i64.sub" | "i64.mul" | "i64.and" | "i64.or" | "i64.xor" => {
                            let (lhs, rhs) = Self::expect_binary(op, args)?;
                            let llvm = match op.as_str() {
                                "i64.add" => "add",
                                "i64.sub" => "sub",
                                "i64.mul" => "mul",
                                "i64.and" => "and",
                                "i64.or" => "or",
                                _ => "xor",
                            };
                            let a = self.expect_i64(lhs, env)?;
                            let b = self.expect_i64(rhs, env)?;
                            let r = self.fresh("v_");
                            self.emit(&format!("{r} = {llvm} i64 {a}, {b}"));
                            SsaVal::I64(r)
                        }
                        "i64.shl" | "i64.shr" => {
                            let (lhs, rhs) = Self::expect_binary(op, args)?;
                            let llvm = if op == "i64.shl" { "shl" } else { "lshr" };
                            let a = self.expect_i64(lhs, env)?;
                            let b = self.expect_i64(rhs, env)?;
                            let m = self.fresh("m_");
                            let r = self.fresh("v_");
                            self.emit(&format!("{m} = and i64 {b}, 63"));
                            self.emit(&format!("{r} = {llvm} i64 {a}, {m}"));
                            SsaVal::I64(r)
                        }
                        "i64.neg" => {
                            let arg = Self::expect_unary(op, args)?;
                            let a = self.expect_i64(arg, env)?;
                            let r = self.fresh("v_");
                            self.emit(&format!("{r} = sub i64 0, {a}"));
                            SsaVal::I64(r)
                        }
                        "i64.eq" | "i64.lt" | "i64.gt" | "i64.ult" => {
                            let (lhs, rhs) = Self::expect_binary(op, args)?;
                            let pred = match op.as_str() {
                                "i64.eq" => "eq",
                                "i64.lt" => "slt",
                                "i64.gt" => "sgt",
                                _ => "ult",
                            };
                            let a = self.expect_i64(lhs, env)?;
                            let b = self.expect_i64(rhs, env)?;
                            let c = self.fresh("c_");
                            let r = self.fresh("z_");
                            self.emit(&format!("{c} = icmp {pred} i64 {a}, {b}"));
                            self.emit(&format!("{r} = zext i1 {c} to i64"));
                            SsaVal::I64(r)
                        }
                        "f64.add" | "f64.sub" | "f64.mul" | "f64.div" => {
                            let (lhs, rhs) = Self::expect_binary(op, args)?;
                            let llvm = match op.as_str() {
                                "f64.add" => "fadd",
                                "f64.sub" => "fsub",
                                "f64.mul" => "fmul",
                                _ => "fdiv",
                            };
                            let a = self.expect_f64(lhs, env)?;
                            let b = self.expect_f64(rhs, env)?;
                            let r = self.fresh("fv_");
                            self.emit(&format!("{r} = {llvm} double {a}, {b}"));
                            SsaVal::F64(r)
                        }
                        "f64.abs" => {
                            let arg = Self::expect_unary(op, args)?;
                            let a = self.expect_f64(arg, env)?;
                            let r = self.fresh("fv_");
                            self.uses_fabs = true;
                            self.emit(&format!("{r} = call double @llvm.fabs.f64(double {a})"));
                            SsaVal::F64(r)
                        }
                        "i64.to_f64" => {
                            let arg = Self::expect_unary(op, args)?;
                            let a = self.expect_i64(arg, env)?;
                            let r = self.fresh("fv_");
                            self.emit(&format!("{r} = sitofp i64 {a} to double"));
                            SsaVal::F64(r)
                        }
                        "f64.to_i64" => {
                            let arg = Self::expect_unary(op, args)?;
                            let a = self.expect_f64(arg, env)?;
                            let r = self.fresh("iv_");
                            self.emit(&format!("{r} = fptosi double {a} to i64"));
                            SsaVal::I64(r)
                        }
                        "inl" => {
                            let arg = Self::expect_unary(op, args)?;
                            SsaVal::Sum {
                                tag: "0".into(),
                                payload: self.expect_i64(arg, env)?,
                            }
                        }
                        "inr" => {
                            let arg = Self::expect_unary(op, args)?;
                            SsaVal::Sum {
                                tag: "1".into(),
                                payload: self.expect_i64(arg, env)?,
                            }
                        }
                        "pair" => {
                            let (lhs, rhs) = Self::expect_binary(op, args)?;
                            let a = self.eval_op(lhs, env)?;
                            let b = self.eval_op(rhs, env)?;
                            SsaVal::Pair(Box::new(a), Box::new(b))
                        }
                        other => return Err(format!("unsupported noble-ssa/0 op `{other}`")),
                    };
                    env.insert(dst.clone(), val);
                }
                SsaStmt::Unpair { left, right, src } => match env.get(src).cloned() {
                    Some(SsaVal::Pair(a, b)) => {
                        env.insert(left.clone(), *a);
                        env.insert(right.clone(), *b);
                    }
                    other => return Err(format!("`unpair` expected Pair, got {other:?}")),
                },
                SsaStmt::BufLoad {
                    dst,
                    buf,
                    idx,
                    is_f64,
                } => {
                    let b_idx = *self
                        .buf_map
                        .get(buf)
                        .ok_or_else(|| format!("unknown buffer `{buf}`"))?;
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                    let iv = self.expect_i64(idx, env)?;
                    let ptr = self.fresh("gep_");
                    let val = self.fresh("ld_");
                    let ty = if *is_f64 { "double" } else { "i64" };
                    self.emit(&format!(
                        "{ptr} = getelementptr inbounds {ty}, ptr %buf_{b_idx}, i64 {iv}"
                    ));
                    self.emit(&format!("{val} = load {ty}, ptr {ptr}, align 8"));
                    env.insert(
                        dst.clone(),
                        if *is_f64 {
                            SsaVal::F64(val)
                        } else {
                            SsaVal::I64(val)
                        },
                    );
                }
                SsaStmt::BufStore {
                    buf,
                    idx,
                    val,
                    is_f64,
                } => {
                    let b_idx = *self
                        .buf_map
                        .get(buf)
                        .ok_or_else(|| format!("unknown buffer `{buf}`"))?;
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                    let iv = self.expect_i64(idx, env)?;
                    let ptr = self.fresh("gep_");
                    if *is_f64 {
                        let fv = self.expect_f64(val, env)?;
                        self.emit(&format!(
                            "{ptr} = getelementptr inbounds double, ptr %buf_{b_idx}, i64 {iv}"
                        ));
                        self.emit(&format!("store double {fv}, ptr {ptr}, align 8"));
                    } else {
                        let vv = self.expect_i64(val, env)?;
                        self.emit(&format!(
                            "{ptr} = getelementptr inbounds i64, ptr %buf_{b_idx}, i64 {iv}"
                        ));
                        self.emit(&format!("store i64 {vv}, ptr {ptr}, align 8"));
                    }
                }
                SsaStmt::If {
                    dst,
                    cond,
                    then_body,
                    then_yield,
                    else_body,
                    else_yield,
                } => {
                    let cv = self.expect_i64(cond, env)?;
                    let c1 = self.fresh("c_");
                    let l_then = self.fresh_lbl("if_then");
                    let l_else = self.fresh_lbl("if_else");
                    let l_join = self.fresh_lbl("if_join");
                    self.emit(&format!("{c1} = icmp ne i64 {cv}, 0"));
                    self.emit(&format!("br i1 {c1}, label %{l_then}, label %{l_else}"));

                    let mut t_env = env.clone();
                    self.emit_lbl(&l_then);
                    self.emit_stmts(then_body, &mut t_env)?;
                    let tv = self.eval_op(then_yield, &t_env)?;
                    let t_end = self.cur_block.clone();
                    self.emit(&format!("br label %{l_join}"));

                    let mut e_env = env.clone();
                    self.emit_lbl(&l_else);
                    self.emit_stmts(else_body, &mut e_env)?;
                    let ev = self.eval_op(else_yield, &e_env)?;
                    let e_end = self.cur_block.clone();
                    self.emit(&format!("br label %{l_join}"));

                    self.emit_lbl(&l_join);
                    let merged = self.merge_val(tv, ev, &t_end, &e_end)?;
                    env.insert(dst.clone(), merged);
                }
                SsaStmt::Case {
                    dst,
                    scrutinee,
                    inl_var,
                    inl_body,
                    inl_yield,
                    inr_var,
                    inr_body,
                    inr_yield,
                } => {
                    let (tag, payload) = match env.get(scrutinee).cloned() {
                        Some(SsaVal::Sum { tag, payload }) => (tag, payload),
                        other => return Err(format!("`case` expected Sum ADT, got {other:?}")),
                    };
                    let l_inl = self.fresh_lbl("case_inl");
                    let l_inr = self.fresh_lbl("case_inr");
                    let l_join = self.fresh_lbl("case_join");
                    self.emit(&format!("br i1 {tag}, label %{l_inr}, label %{l_inl}"));

                    let mut l_env = env.clone();
                    l_env.insert(inl_var.clone(), SsaVal::I64(payload.clone()));
                    self.emit_lbl(&l_inl);
                    self.emit_stmts(inl_body, &mut l_env)?;
                    let lv = self.eval_op(inl_yield, &l_env)?;
                    let l_end = self.cur_block.clone();
                    self.emit(&format!("br label %{l_join}"));

                    let mut r_env = env.clone();
                    r_env.insert(inr_var.clone(), SsaVal::I64(payload));
                    self.emit_lbl(&l_inr);
                    self.emit_stmts(inr_body, &mut r_env)?;
                    let rv = self.eval_op(inr_yield, &r_env)?;
                    let r_end = self.cur_block.clone();
                    self.emit(&format!("br label %{l_join}"));

                    self.emit_lbl(&l_join);
                    let merged = self.merge_val(lv, rv, &l_end, &r_end)?;
                    env.insert(dst.clone(), merged);
                }
                SsaStmt::Iterate {
                    dst,
                    count,
                    idx_var,
                    acc_init,
                    body,
                    acc_yield,
                } => {
                    let cnt = self.expect_i64(count, env)?;
                    let pre_blk = self.cur_block.clone();
                    let l_hdr = self.fresh_lbl("iter_hdr");
                    let l_body = self.fresh_lbl("iter_body");
                    let l_exit = self.fresh_lbl("iter_exit");
                    let idx_phi = self.fresh("i_");
                    let idx_next = self.fresh("i_next_");
                    let cmp = self.fresh("ic_");

                    let acc_phi = acc_init.as_ref().map(|_| self.fresh("acc_"));
                    let init_v = match acc_init {
                        Some((_, init_op)) => Some(self.expect_i64(init_op, env)?),
                        None => None,
                    };

                    // Pre-compile body to capture backedge SSA value and end block cleanly
                    let mut sub = SsaEmitter {
                        body: String::new(),
                        next_tmp: self.next_tmp,
                        next_lbl: self.next_lbl,
                        cur_block: l_body.clone(),
                        buf_map: self.buf_map.clone(),
                        uses_fabs: self.uses_fabs,
                        uses_loop_vec: self.uses_loop_vec,
                        linear_ops_checked: self.linear_ops_checked,
                    };
                    let mut b_env = env.clone();
                    b_env.insert(idx_var.clone(), SsaVal::I64(idx_phi.clone()));
                    if let (Some((acc_name, _)), Some(ap)) = (acc_init, &acc_phi) {
                        b_env.insert(acc_name.clone(), SsaVal::I64(ap.clone()));
                    }
                    sub.emit_stmts(body, &mut b_env)?;
                    let next_acc = match acc_yield {
                        Some(yop) => Some(sub.expect_i64(yop, &b_env)?),
                        None => None,
                    };
                    let body_end = sub.cur_block.clone();
                    self.next_tmp = sub.next_tmp;
                    self.next_lbl = sub.next_lbl;
                    self.uses_fabs = sub.uses_fabs;
                    self.linear_ops_checked = sub.linear_ops_checked;
                    self.uses_loop_vec = true;

                    self.emit(&format!("br label %{l_hdr}"));
                    self.emit_lbl(&l_hdr);
                    self.emit(&format!(
                        "{idx_phi} = phi i64 [ 0, %{pre_blk} ], [ {idx_next}, %{body_end} ]"
                    ));
                    if let (Some(ap), Some(iv), Some(nv)) = (&acc_phi, &init_v, &next_acc) {
                        self.emit(&format!(
                            "{ap} = phi i64 [ {iv}, %{pre_blk} ], [ {nv}, %{body_end} ]"
                        ));
                    }
                    self.emit(&format!("{cmp} = icmp slt i64 {idx_phi}, {cnt}"));
                    self.emit(&format!("br i1 {cmp}, label %{l_body}, label %{l_exit}"));

                    self.emit_lbl(&l_body);
                    self.body.push_str(&sub.body);
                    self.emit(&format!("{idx_next} = add nuw nsw i64 {idx_phi}, 1"));
                    self.emit(&format!("br label %{l_hdr}, !llvm.loop !0"));

                    self.emit_lbl(&l_exit);
                    if let (Some(d), Some(ap)) = (dst, acc_phi) {
                        env.insert(d.clone(), SsaVal::I64(ap));
                    }
                }
                SsaStmt::Ret(op) => {
                    return Ok(Some(self.eval_op(op, env)?));
                }
            }
        }
        Ok(None)
    }
}

/// Parses, alpha-normalizes, affine-checks, lowers, and LLVM-provenance-audits a `noble-ssa/0` function!
pub fn lower_noble_ssa_to_native_llvm(ssa_source: &str) -> Result<NobleSsaArtifacts, String> {
    let toks = tokenize_ssa(ssa_source);
    let mut parser = Parser {
        toks: &toks,
        pos: 0,
        all_defined_vars: BTreeSet::new(),
    };
    let func = parser.parse_fn()?;
    parser.skip_semis();
    if parser.pos != parser.toks.len() {
        let next_tok = parser.toks[parser.pos].as_str();
        return Err(format!(
            "E_SURFACE_TRAILING_TOKENS: unexpected trailing token `{next_tok}` after function `{}` (multi-function sources must use `nssa_module`)",
            func.name
        ));
    }

    let alpha_src = alpha_normalize_ssa(ssa_source);
    let alpha_b3 = blake3_domain("noble-ssa-alpha/v1", alpha_src.as_bytes());
    let raw_b3 = blake3_domain("noble-ssa-raw/v1", ssa_source.as_bytes());
    let ngraph_elab = try_elaborate_to_ngraph(&func);

    let mut emitter = SsaEmitter::new(&func.buf_params);
    let mut env: BTreeMap<String, SsaVal> = func
        .scalar_params
        .iter()
        .enumerate()
        .map(|(idx, (pname, ty))| {
            let val = match ty {
                SsaTy::I64 => Ok(SsaVal::I64(format!("%in_{idx}"))),
                SsaTy::F64 => Ok(SsaVal::F64(format!("%in_{idx}"))),
                SsaTy::Sum | SsaTy::Pair => Err(format!(
                    "noble-ssa/0 scalar param `{pname}` has unsupported non-scalar type {ty:?}"
                )),
            }?;
            Ok((pname.clone(), val))
        })
        .collect::<Result<_, String>>()?;

    let ret_val = emitter
        .emit_stmts(&func.stmts, &mut env)?
        .ok_or_else(|| format!("noble-ssa/0 function `{}` missing `ret`", func.name))?;
    if ret_val.ty() != func.ret_ty {
        return Err(format!(
            "noble-ssa/0 function `{}` return type mismatch: expected {:?}, got {:?}",
            func.name,
            func.ret_ty,
            ret_val.ty()
        ));
    }
    let (ret_ty_str, ret_name) = match ret_val {
        SsaVal::I64(v) => ("i64", v),
        SsaVal::F64(v) => ("double", v),
        _ => return Err("noble-ssa/0 function must return scalar i64 or f64".into()),
    };

    // Upstream affine buffer certificate (buffer params are syntactically disjoint & non-duplicable in noble-ssa/0)
    let cert_payload = format!(
        "noble-ssa-affine|{}|bufs={}|ops={}|alpha={alpha_b3}",
        func.name,
        func.buf_params.len(),
        emitter.linear_ops_checked
    );
    let affine_cert = AffineProofCertificate {
        schema: "noble-affine-cert/v1".to_string(),
        fn_name: func.name.clone(),
        num_buffers: func.buf_params.len(),
        proven_disjoint_buffers: true,
        linear_ops_checked: emitter.linear_ops_checked,
        dup_copy_checks: 0,
        certificate_blake3: blake3_domain("noble-affine-cert/v1", cert_payload.as_bytes()),
    };

    let mut args: Vec<String> = (0..func.buf_params.len())
        .map(|b| format!("ptr noalias noundef align 8 %buf_{b}"))
        .collect();
    for (idx, (_, ty)) in func.scalar_params.iter().enumerate() {
        let t = match ty {
            SsaTy::I64 => "i64",
            SsaTy::F64 => "double",
            SsaTy::Sum | SsaTy::Pair => {
                return Err(format!("noble-ssa/0 scalar param {idx} has unsupported type {ty:?}"))
            }
        };
        args.push(format!("{t} %in_{idx}"));
    }
    let decls = if emitter.uses_fabs {
        "declare double @llvm.fabs.f64(double)\n\n"
    } else {
        ""
    };
    let meta = if emitter.uses_loop_vec {
        "\n!0 = distinct !{!0, !1, !2}\n!1 = !{!\"llvm.loop.vectorize.enable\", i1 true}\n!2 = !{!\"llvm.loop.interleave.count\", i32 4}\n"
    } else {
        ""
    };

    let render = |triple: &str, dl: &str| {
        format!(
            "; Noble explicit SSA surface (`noble-ssa/0`, alpha_blake3={alpha_b3})\n\
target datalayout = \"{dl}\"\n\
target triple = \"{triple}\"\n\n\
{decls}define {ret_ty_str} @{}({}) {{\n\
entry:\n\
{}  ret {ret_ty_str} {ret_name}\n\
}}\n{meta}",
            func.name,
            args.join(", "),
            emitter.body
        )
    };
    let x86_ir = render(X86_64_TRIPLE, X86_64_DATALAYOUT);
    let arm_ir = render(AARCH64_DARWIN_TRIPLE, AARCH64_DARWIN_DATALAYOUT);
    let llvm_audit = audit_lowered_llvm_provenance(&x86_ir, Some(&affine_cert))?;

    Ok(NobleSsaArtifacts {
        schema: "noble-ssa-llvm/v1".to_string(),
        fn_name: func.name,
        num_buffers: func.buf_params.len(),
        num_inputs: func.scalar_params.len(),
        ordered_params: func.ordered_params,
        alpha_normalized_source: alpha_src,
        alpha_normalized_blake3: alpha_b3,
        raw_source_blake3: raw_b3,
        ngraph_ir_elaboration: ngraph_elab,
        affine_cert,
        llvm_audit,
        llvm_x86_64_ir: x86_ir,
        llvm_aarch64_darwin_ir: arm_ir,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn noble_ssa_alpha_normalizes_enforces_single_assignment_and_lowers() {
        let s1 = r#"
fn rwkv7_offset_poly(%a: i64, %b: i64) -> i64 {
  %m = i64.mul %b, 26
  %s = i64.add %a, %m
  %r = i64.mul %s, 65536
  ret %r
}
"#;
        let s2 = r#"
fn rwkv7_offset_poly(%x: i64, %y: i64) -> i64 {
  %prod = i64.mul %y, 26
  %sum = i64.add %x, %prod
  %out = i64.mul %sum, 65536
  ret %out
}
"#;
        let a1 = lower_noble_ssa_to_native_llvm(s1).unwrap();
        let a2 = lower_noble_ssa_to_native_llvm(s2).unwrap();
        assert_eq!(a1.alpha_normalized_blake3, a2.alpha_normalized_blake3);
        assert_ne!(a1.raw_source_blake3, a2.raw_source_blake3);
        assert!(a1
            .ngraph_ir_elaboration
            .as_deref()
            .unwrap()
            .contains("i64.mul"));

        // Redefinition / shadowing MUST be refused fail-closed!
        let bad_redef = r#"
fn bad(%x: i64) -> i64 {
  %x = i64.add %x, 1
  ret %x
}
"#;
        assert!(lower_noble_ssa_to_native_llvm(bad_redef)
            .unwrap_err()
            .contains("E_SSA_REDEF"));

        // Full ADT + buffer AVX-512 loop in noble-ssa/0
        let buf_ssa = r#"
fn noble_ssa_buf_adt(buf %b0, %n: i64) -> i64 {
  iterate %n (%i) {
    %x = buf.load %b0, %i
    %is_neg = i64.lt %x, 0
    %tag = if %is_neg {
      %l = inl %x
      yield %l
    } else {
      %r = inr %x
      yield %r
    }
    %y = case %tag {
      inl(%p) => { %t1 = i64.mul %p, 4; %v1 = i64.add %t1, 7; yield %v1 }
      inr(%q) => { %t2 = i64.mul %q, 8; %v2 = i64.add %t2, 11; yield %v2 }
    }
    buf.store %b0, %i, %y
  }
  ret 0
}
"#;
        let bart = lower_noble_ssa_to_native_llvm(buf_ssa).unwrap();
        assert!(bart.affine_cert.proven_disjoint_buffers);
        assert!(bart.llvm_audit.passed);
        assert!(bart
            .llvm_x86_64_ir
            .contains("ptr noalias noundef align 8 %buf_0"));
        assert!(bart.llvm_x86_64_ir.contains("!llvm.loop !0"));
    }

    #[test]
    fn r42_p1_d_retains_exact_source_order_params() {
        // 1. Interleaved scalar-before-buffer MUST fail closed with `E_ABI_INTERLEAVED_PARAMS`!
        let interleaved = r#"
fn interleaved(%a: i64, buf %b0, %f: f64, buf %b1) -> i64 {
  %x = buf.load %b0, %a
  %fi = f64.to_i64 %f
  %s = i64.add %x, %fi
  buf.store %b1, 0, %s
  ret %s
}
"#;
        let err = lower_noble_ssa_to_native_llvm(interleaved)
            .expect_err("interleaved scalar-before-buffer MUST fail closed");
        assert!(
            err.contains("E_ABI_INTERLEAVED_PARAMS"),
            "expected E_ABI_INTERLEAVED_PARAMS, got: {err}"
        );

        let interleaved_u8 = "fn bad(%a: i64, buf.u8 %b0) -> i64 { ret %a }";
        let err_u8 = lower_noble_ssa_to_native_llvm(interleaved_u8)
            .expect_err("interleaved scalar-before-buf.u8 MUST fail closed");
        assert!(
            err_u8.contains("E_ABI_INTERLEAVED_PARAMS"),
            "expected E_ABI_INTERLEAVED_PARAMS, got: {err_u8}"
        );

        // 2. Valid buffers-first signatures with mixed scalar kinds retain exact `ordered_params`!
        let src_a = r#"
fn ordered_a(buf %b0, buf %b1, %a: i64, %f: f64) -> i64 {
  %x = buf.load %b0, %a
  %fi = f64.to_i64 %f
  %s = i64.add %x, %fi
  buf.store %b1, 0, %s
  ret %s
}
"#;
        let src_b = r#"
fn ordered_b(buf %b0, buf %b1, %f: f64, %a: i64) -> i64 {
  %x = buf.load %b0, %a
  %fi = f64.to_i64 %f
  %s = i64.add %x, %fi
  buf.store %b1, 0, %s
  ret %s
}
"#;
        let art_a = lower_noble_ssa_to_native_llvm(src_a).expect("buffers-first a must lower");
        let art_b = lower_noble_ssa_to_native_llvm(src_b).expect("buffers-first b must lower");
        assert_eq!(art_a.num_buffers, 2);
        assert_eq!(art_a.num_inputs, 2);
        assert_eq!(
            art_a.ordered_params,
            vec![
                OrderedSsaParam {
                    name: "%b0".to_string(),
                    kind: OrderedSsaParamKind::BufWord64,
                },
                OrderedSsaParam {
                    name: "%b1".to_string(),
                    kind: OrderedSsaParamKind::BufWord64,
                },
                OrderedSsaParam {
                    name: "%a".to_string(),
                    kind: OrderedSsaParamKind::I64,
                },
                OrderedSsaParam {
                    name: "%f".to_string(),
                    kind: OrderedSsaParamKind::F64,
                },
            ]
        );
        assert_eq!(
            art_b.ordered_params,
            vec![
                OrderedSsaParam {
                    name: "%b0".to_string(),
                    kind: OrderedSsaParamKind::BufWord64,
                },
                OrderedSsaParam {
                    name: "%b1".to_string(),
                    kind: OrderedSsaParamKind::BufWord64,
                },
                OrderedSsaParam {
                    name: "%f".to_string(),
                    kind: OrderedSsaParamKind::F64,
                },
                OrderedSsaParam {
                    name: "%a".to_string(),
                    kind: OrderedSsaParamKind::I64,
                },
            ]
        );
        assert_ne!(art_a.ordered_params, art_b.ordered_params);
    }

    #[test]
    fn r44_p1_1_rejects_invalid_fn_names() {
        for (label, bad_src) in [
            ("quoted string", r#"fn "foo @bar("(%x: i64) -> i64 { ret %x }"#),
            ("at-prefix", "fn @evil(%x: i64) -> i64 { ret %x }"),
            ("at-infix", "fn foo@bar(%x: i64) -> i64 { ret %x }"),
            ("digit-start", "fn 1bad(%x: i64) -> i64 { ret %x }"),
            ("hyphen", "fn foo-bar(%x: i64) -> i64 { ret %x }"),
            ("dot", "fn foo.bar(%x: i64) -> i64 { ret %x }"),
            ("percent", "fn %f(%x: i64) -> i64 { ret %x }"),
        ] {
            let err = lower_noble_ssa_to_native_llvm(bad_src)
                .expect_err(&format!("{label} MUST fail closed with E_INVALID_FN_NAME"));
            assert!(
                err.contains("E_INVALID_FN_NAME"),
                "expected E_INVALID_FN_NAME for {label}, got: {err}"
            );
        }
    }

    #[test]
    fn r44_p1_5_enforces_single_final_top_level_ret_and_final_yield() {
        for (label, bad_src, expected_code) in [
            (
                "two ret statements",
                "fn f(%x: i64) -> i64 { ret 1; ret 2 }",
                "E_UNREACHABLE_AFTER_RET",
            ),
            (
                "stmt after ret",
                "fn f(%x: i64) -> i64 { ret %x\n %y = i64.add %x, 1 }",
                "E_UNREACHABLE_AFTER_RET",
            ),
            (
                "nested ret inside if then-branch",
                "fn f(%c: i64) -> i64 { %r = if %c { ret 1 } else { yield 2 }\n ret %r }",
                "E_NESTED_RET_FORBIDDEN",
            ),
            (
                "nested ret inside void iterate",
                "fn f(buf %b, %n: i64) -> i64 { iterate %n (%i) { ret 1 }\n ret 0 }",
                "E_NESTED_RET_FORBIDDEN",
            ),
            (
                "nested ret inside accumulator iterate",
                "fn f(%n: i64) -> i64 { %s = iterate %n (%i, %a = 0) { ret %a }\n ret %s }",
                "E_NESTED_RET_FORBIDDEN",
            ),
            (
                "stmt after yield in if",
                "fn f(%c: i64) -> i64 { %r = if %c { yield 1; %z = i64.add %c, 1 } else { yield 2 }\n ret %r }",
                "E_UNREACHABLE_AFTER_YIELD",
            ),
            (
                "two yields in if",
                "fn f(%c: i64) -> i64 { %r = if %c { yield 1; yield 2 } else { yield 3 }\n ret %r }",
                "E_UNREACHABLE_AFTER_YIELD",
            ),
            (
                "yield in top-level fn",
                "fn f(%x: i64) -> i64 { yield %x }",
                "E_UNEXPECTED_YIELD",
            ),
            (
                "yield in void iterate",
                "fn f(%n: i64) -> i64 { iterate %n (%i) { yield %i }\n ret 0 }",
                "E_UNEXPECTED_YIELD",
            ),
        ] {
            let err = lower_noble_ssa_to_native_llvm(bad_src)
                .expect_err(&format!("{label} MUST fail closed with {expected_code}"));
            assert!(
                err.contains(expected_code),
                "expected {expected_code} for {label}, got: {err}"
            );
        }
    }

    #[test]
    fn r44_p2_3_utf8_lexer_never_panics() {
        let valid_comment = "fn f(buf %b) -> i64 { // é🚀λ\n  ret 0\n}";
        assert!(lower_noble_ssa_to_native_llvm(valid_comment).is_ok());

        for bad_utf8 in [
            "fn f(buf %b) -> i64 { é }",
            "é",
            "->é",
            "|é",
            "é->a",
            "aé=>b",
            "fn é() -> i64 { ret 0 }",
            "fn f(%x: i64) -> i64 { %a = i64.add %x, 🚀->1\n ret %a }",
        ] {
            let _ = tokenize_ssa(bad_utf8);
            assert!(
                lower_noble_ssa_to_native_llvm(bad_utf8).is_err(),
                "invalid UTF-8 input `{bad_utf8}` must return Err without panicking"
            );
        }
    }

    #[test]
    fn r42_p2_a_rejects_trailing_tokens_and_multifunction_sources() {
        let two_fns = r#"
fn first(%x: i64) -> i64 {
  %r = i64.add %x, 1
  ret %r
}

fn second(%y: i64) -> i64 {
  ret %y
}
"#;
        let err = lower_noble_ssa_to_native_llvm(two_fns)
            .expect_err("2-function source MUST be rejected by ssa_surface");
        assert!(
            err.contains("E_SURFACE_TRAILING_TOKENS"),
            "expected E_SURFACE_TRAILING_TOKENS, got: {err}"
        );

        let trailing_junk = "fn only(%x: i64) -> i64 { ret %x } bogus_token";
        let err2 = lower_noble_ssa_to_native_llvm(trailing_junk)
            .expect_err("trailing garbage token MUST be rejected");
        assert!(
            err2.contains("E_SURFACE_TRAILING_TOKENS"),
            "expected E_SURFACE_TRAILING_TOKENS, got: {err2}"
        );

        // Trailing semicolons after a single function are cleanly skipped.
        let with_semi = "fn only(%x: i64) -> i64 { ret %x };;";
        assert!(lower_noble_ssa_to_native_llvm(with_semi).is_ok());
    }

    #[test]
    fn r42_p2_b_rejects_malformed_op_arity_without_panicking() {
        let cases = [
            (
                "binary i64.add with 1 arg",
                "fn f(%a: i64) -> i64 { %x = i64.add %a; ret %x }",
            ),
            (
                "binary i64.add with 0 args",
                "fn f(%a: i64) -> i64 { %x = i64.add; ret %a }",
            ),
            (
                "binary i64.add with 3 args",
                "fn f(%a: i64) -> i64 { %x = i64.add %a, 1, 2; ret %x }",
            ),
            (
                "binary i64.shl with 1 arg",
                "fn f(%a: i64) -> i64 { %x = i64.shl %a; ret %x }",
            ),
            (
                "binary i64.eq with 1 arg",
                "fn f(%a: i64) -> i64 { %x = i64.eq %a; ret %x }",
            ),
            (
                "unary i64.neg with 2 args",
                "fn f(%a: i64) -> i64 { %x = i64.neg %a, 1; ret %x }",
            ),
            (
                "unary i64.neg with 0 args",
                "fn f(%a: i64) -> i64 { %x = i64.neg; ret %a }",
            ),
            (
                "binary f64.add with 1 arg",
                "fn f(%a: f64) -> f64 { %x = f64.add %a; ret %x }",
            ),
            (
                "unary f64.abs with 2 args",
                "fn f(%a: f64) -> f64 { %x = f64.abs %a, %a; ret %x }",
            ),
            (
                "unary i64.to_f64 with 2 args",
                "fn f(%a: i64) -> f64 { %x = i64.to_f64 %a, 1; ret %x }",
            ),
            (
                "unary f64.to_i64 with 2 args",
                "fn f(%a: f64) -> i64 { %x = f64.to_i64 %a, %a; ret %x }",
            ),
            (
                "unary inl with 2 args",
                "fn f(%a: i64) -> i64 { %x = inl %a, 1; ret %a }",
            ),
            (
                "unary inr with 0 args",
                "fn f(%a: i64) -> i64 { %x = inr; ret %a }",
            ),
            (
                "binary pair with 1 arg",
                "fn f(%a: i64) -> i64 { %p = pair %a; ret %a }",
            ),
        ];
        for (label, src) in cases {
            let err = lower_noble_ssa_to_native_llvm(src)
                .expect_err(&format!("{label} MUST return Err instead of panicking"));
            assert!(
                err.contains("E_OP_ARITY"),
                "wrong error for {label}: {err}"
            );
        }
    }

    #[test]
    fn r45_p2_2_rejects_returnless_top_level_fn() {
        for (label, src) in [
            ("empty body", "fn empty(buf %b) -> i64 { }"),
            ("semicolon-only body", "fn empty(buf %b) -> i64 { ; }"),
            (
                "non-empty body without ret",
                "fn no_ret(%x: i64) -> i64 { %y = i64.add %x, 1 }",
            ),
        ] {
            let toks = tokenize_ssa(src);
            let mut parser = Parser {
                toks: &toks,
                pos: 0,
                all_defined_vars: BTreeSet::new(),
            };
            let parse_err = parser
                .parse_fn()
                .expect_err(&format!("{label} MUST be rejected at parse time"));
            assert!(
                parse_err.contains("E_MISSING_RET"),
                "expected E_MISSING_RET from parse_fn for {label}, got: {parse_err}"
            );

            let lower_err = lower_noble_ssa_to_native_llvm(src)
                .expect_err(&format!("{label} MUST be rejected by lowering"));
            assert!(
                lower_err.contains("E_MISSING_RET"),
                "expected E_MISSING_RET from lower_noble_ssa_to_native_llvm for {label}, got: {lower_err}"
            );
        }
    }
}
