use std::collections::{BTreeMap, BTreeSet};
use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::affine_check::{
    audit_lowered_llvm_provenance, AffineProofCertificate, LlvmProvenanceAudit,
};
use crate::ir::blake3_domain;
use crate::lower_llvm_gpu::{X86_64_DATALAYOUT, X86_64_TRIPLE};
use crate::lower_noble_native::{AARCH64_DARWIN_DATALAYOUT, AARCH64_DARWIN_TRIPLE};

/// CLI arguments for `noble-gpu-lower build-nssa`.
#[derive(Clone, Debug)]
pub struct BuildNssaArgs {
    pub nssa_path: PathBuf,
    pub entry_name: String,
    pub out_dir: PathBuf,
    pub no_libc: bool,
    pub stream_io: bool,
    pub debug_dwarf: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NssaStructSummary {
    pub name: String,
    pub fields: Vec<(String, String)>,
    pub line: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NssaFunctionSummary {
    pub name: String,
    pub num_buffers: usize,
    pub value_params: Vec<String>,
    pub ret_ty: String,
    pub line: u32,
}

/// Complete lowering artifact for a multi-function `.nssa` module (`nssa-module/v1`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NssaModuleArtifacts {
    pub schema: String,
    pub source_filename: String,
    pub entry_name: String,
    pub structs: Vec<NssaStructSummary>,
    pub functions: Vec<NssaFunctionSummary>,
    pub raw_source_blake3: String,
    pub debug_dwarf: bool,
    pub dwarf_locations_emitted: usize,
    pub zero_alloca_verified: bool,
    pub affine_cert: AffineProofCertificate,
    pub llvm_audit: LlvmProvenanceAudit,
    pub llvm_x86_64_ir: String,
    pub llvm_aarch64_darwin_ir: String,
}

// ---------------------------------------------------------------------------
// Source-Located Tokenizer
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Tok {
    text: String,
    line: u32,
    col: u32,
}

fn tokenize_nssa(src: &str) -> Vec<Tok> {
    let mut toks = Vec::new();
    for (line_idx, raw_line) in src.lines().enumerate() {
        let line_no = (line_idx + 1) as u32;
        let code = raw_line.split("//").next().unwrap_or(raw_line);
        let code = code.split('#').next().unwrap_or(code);
        let bytes = code.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let ch = bytes[i] as char;
            if ch.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            let col = (i + 1) as u32;
            if i + 1 < bytes.len() && &code[i..i + 2] == "->" {
                toks.push(Tok {
                    text: "->".into(),
                    line: line_no,
                    col,
                });
                i += 2;
                continue;
            }
            if i + 1 < bytes.len() && &code[i..i + 2] == "=>" {
                toks.push(Tok {
                    text: "=>".into(),
                    line: line_no,
                    col,
                });
                i += 2;
                continue;
            }
            if matches!(ch, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';') {
                toks.push(Tok {
                    text: ch.to_string(),
                    line: line_no,
                    col,
                });
                i += 1;
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i] as char;
                if c.is_ascii_whitespace()
                    || matches!(c, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';')
                {
                    break;
                }
                if i + 1 < bytes.len() && (&code[i..i + 2] == "->" || &code[i..i + 2] == "=>") {
                    break;
                }
                i += 1;
            }
            toks.push(Tok {
                text: code[start..i].to_string(),
                line: line_no,
                col,
            });
        }
    }
    toks
}

// ---------------------------------------------------------------------------
// AST
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
enum NssaTy {
    I64,
    F64,
    Sum,
    Pair(Box<NssaTy>, Box<NssaTy>),
    Struct(String),
}

impl NssaTy {
    fn display_name(&self) -> String {
        match self {
            NssaTy::I64 => "i64".into(),
            NssaTy::F64 => "f64".into(),
            NssaTy::Sum => "sum".into(),
            NssaTy::Pair(a, b) => format!("pair({},{})", a.display_name(), b.display_name()),
            NssaTy::Struct(s) => s.clone(),
        }
    }

    fn llvm_ty(&self) -> Result<String, String> {
        match self {
            NssaTy::I64 => Ok("i64".into()),
            NssaTy::F64 => Ok("double".into()),
            NssaTy::Struct(name) => Ok(format!("%struct.{name}")),
            other => Err(format!(
                "E_TYPE_MISMATCH: type `{}` cannot be passed directly in LLVM ABI",
                other.display_name()
            )),
        }
    }
}

#[derive(Clone, Debug)]
struct StructDef {
    name: String,
    fields: Vec<(String, NssaTy)>,
    line: u32,
}

#[derive(Clone, Debug)]
enum Operand {
    Var(String),
    Int(i64),
    Float(f64),
}

#[derive(Clone, Copy, Debug)]
struct Loc {
    line: u32,
    col: u32,
}

#[derive(Clone, Debug)]
struct SpannedStmt {
    loc: Loc,
    kind: StmtKind,
}

#[derive(Clone, Debug)]
enum StmtKind {
    Assign {
        dst: String,
        op: String,
        args: Vec<Operand>,
    },
    Call {
        dst: String,
        callee: String,
        args: Vec<Operand>,
    },
    StructNew {
        dst: String,
        struct_name: String,
        field_inits: Vec<(String, Operand)>,
    },
    StructGet {
        dst: String,
        src: String,
        field: String,
    },
    SliceView {
        dst: String,
        source: String,
        offset: Operand,
        len: Operand,
    },
    SliceLoad {
        dst: String,
        slice: String,
        idx: Operand,
        is_f64: bool,
    },
    SliceStore {
        slice: String,
        idx: Operand,
        val: Operand,
        is_f64: bool,
    },
    SliceLen {
        dst: String,
        slice: String,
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
    Unpair {
        left: String,
        right: String,
        src: String,
    },
    If {
        dst: String,
        cond: Operand,
        then_body: Vec<SpannedStmt>,
        then_yield: Operand,
        else_body: Vec<SpannedStmt>,
        else_yield: Operand,
    },
    Case {
        dst: String,
        scrutinee: String,
        inl_var: String,
        inl_body: Vec<SpannedStmt>,
        inl_yield: Operand,
        inr_var: String,
        inr_body: Vec<SpannedStmt>,
        inr_yield: Operand,
    },
    Iterate {
        dst: Option<String>,
        count: Operand,
        idx_var: String,
        acc_init: Option<(String, Operand)>,
        body: Vec<SpannedStmt>,
        acc_yield: Option<Operand>,
    },
    Ret(Operand),
}

#[derive(Clone, Debug)]
struct FnDef {
    name: String,
    line: u32,
    buf_params: Vec<String>,
    value_params: Vec<(String, NssaTy)>,
    ret_ty: NssaTy,
    stmts: Vec<SpannedStmt>,
}

#[derive(Clone, Debug)]
struct NssaModule {
    structs: Vec<StructDef>,
    struct_map: BTreeMap<String, StructDef>,
    functions: Vec<FnDef>,
}

// ---------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------

struct Parser<'a> {
    toks: &'a [Tok],
    pos: usize,
    all_defined_vars: BTreeSet<String>,
    known_structs: BTreeSet<String>,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(|t| t.text.as_str())
    }

    fn peek_loc(&self) -> Loc {
        self.toks
            .get(self.pos)
            .map(|t| Loc {
                line: t.line,
                col: t.col,
            })
            .unwrap_or(Loc { line: 1, col: 1 })
    }

    fn next_tok(&mut self) -> Result<Tok, String> {
        let t = self
            .toks
            .get(self.pos)
            .ok_or_else(|| "E_PARSE_EOF: unexpected end of .nssa input".to_string())?
            .clone();
        self.pos += 1;
        Ok(t)
    }

    fn next(&mut self) -> Result<String, String> {
        Ok(self.next_tok()?.text)
    }

    fn expect(&mut self, expected: &str) -> Result<Loc, String> {
        let got = self.next_tok()?;
        if got.text != expected {
            return Err(format!(
                "E_PARSE_SYNTAX (line {}): expected `{expected}`, got `{}`",
                got.line, got.text
            ));
        }
        Ok(Loc {
            line: got.line,
            col: got.col,
        })
    }

    fn skip_semis(&mut self) {
        while self.peek() == Some(";") {
            self.pos += 1;
        }
    }

    fn define_var(&mut self, name: &str, line: u32) -> Result<(), String> {
        if !name.starts_with('%') {
            return Err(format!(
                "E_PARSE_SSA_NAME (line {line}): SSA binding `{name}` must start with `%`"
            ));
        }
        if !self.all_defined_vars.insert(name.to_string()) {
            return Err(format!(
                "E_SSA_REDEF (line {line}): SSA value `{name}` already defined (single assignment only — no shadowing or mutation!)"
            ));
        }
        Ok(())
    }

    fn parse_ty(&mut self) -> Result<NssaTy, String> {
        let tok = self.next_tok()?;
        match tok.text.as_str() {
            "i64" => Ok(NssaTy::I64),
            "f64" => Ok(NssaTy::F64),
            other => {
                if self.known_structs.contains(other) {
                    Ok(NssaTy::Struct(other.to_string()))
                } else {
                    Err(format!(
                        "E_STRUCT_UNKNOWN (line {}): unknown type `{other}`",
                        tok.line
                    ))
                }
            }
        }
    }

    fn parse_operand(&mut self) -> Result<Operand, String> {
        let tok = self.next_tok()?;
        let s = tok.text;
        if s.starts_with('%') {
            return Ok(Operand::Var(s));
        }
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            let u = u64::from_str_radix(hex, 16).map_err(|_| {
                format!(
                    "E_PARSE_LITERAL (line {}): invalid hex literal `{s}`",
                    tok.line
                )
            })?;
            return Ok(Operand::Int(u as i64));
        }
        if let Ok(v) = s.parse::<i64>() {
            return Ok(Operand::Int(v));
        }
        if let Ok(f) = s.parse::<f64>() {
            return Ok(Operand::Float(f));
        }
        Err(format!(
            "E_PARSE_OPERAND (line {}): invalid operand `{s}`",
            tok.line
        ))
    }

    fn parse_struct_def(&mut self) -> Result<StructDef, String> {
        let kw = self.expect("struct")?;
        let name_tok = self.next_tok()?;
        let name = name_tok.text;
        if name.starts_with('%') || name == "i64" || name == "f64" {
            return Err(format!(
                "E_PARSE_STRUCT (line {}): invalid struct name `{name}`",
                name_tok.line
            ));
        }
        if !self.known_structs.insert(name.clone()) {
            return Err(format!(
                "E_STRUCT_REDEF (line {}): struct `{name}` already defined",
                name_tok.line
            ));
        }
        self.expect("{")?;
        let mut fields = Vec::new();
        let mut seen_fields = BTreeSet::new();
        while self.peek() != Some("}") {
            let fname_tok = self.next_tok()?;
            if !seen_fields.insert(fname_tok.text.clone()) {
                return Err(format!(
                    "E_STRUCT_DUP_FIELD (line {}): duplicate field `{}` in struct `{name}`",
                    fname_tok.line, fname_tok.text
                ));
            }
            self.expect(":")?;
            let fty = self.parse_ty()?;
            fields.push((fname_tok.text, fty));
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect("}")?;
        if fields.is_empty() {
            return Err(format!(
                "E_STRUCT_EMPTY (line {}): struct `{name}` must have at least one field",
                kw.line
            ));
        }
        Ok(StructDef {
            name,
            fields,
            line: kw.line,
        })
    }

    fn parse_fn_def(&mut self) -> Result<FnDef, String> {
        self.all_defined_vars.clear();
        let kw = self.expect("fn")?;
        let name = self.next()?;
        self.expect("(")?;
        let mut buf_params = Vec::new();
        let mut value_params = Vec::new();
        while self.peek() != Some(")") {
            if self.peek() == Some("buf") {
                self.next()?;
                let btok = self.next_tok()?;
                self.define_var(&btok.text, btok.line)?;
                buf_params.push(btok.text);
            } else {
                let ptok = self.next_tok()?;
                self.define_var(&ptok.text, ptok.line)?;
                self.expect(":")?;
                let ty = self.parse_ty()?;
                value_params.push((ptok.text, ty));
            }
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let ret_ty = self.parse_ty()?;
        let (stmts, _) = self.parse_block(false)?;
        Ok(FnDef {
            name,
            line: kw.line,
            buf_params,
            value_params,
            ret_ty,
            stmts,
        })
    }

    fn parse_block(
        &mut self,
        expect_yield: bool,
    ) -> Result<(Vec<SpannedStmt>, Option<Operand>), String> {
        self.expect("{")?;
        let mut stmts = Vec::new();
        let mut yielded = None;
        loop {
            self.skip_semis();
            let loc = self.peek_loc();
            match self.peek() {
                Some("}") => {
                    self.next()?;
                    break;
                }
                Some("yield") => {
                    self.next()?;
                    yielded = Some(self.parse_operand()?);
                    self.skip_semis();
                    self.expect("}")?;
                    break;
                }
                Some("ret") => {
                    self.next()?;
                    let op = self.parse_operand()?;
                    stmts.push(SpannedStmt {
                        loc,
                        kind: StmtKind::Ret(op),
                    });
                }
                Some("buf.store") | Some("fbuf.store") => {
                    let is_f64 = self.next()? == "fbuf.store";
                    let buf = self.next()?;
                    self.expect(",")?;
                    let idx = self.parse_operand()?;
                    self.expect(",")?;
                    let val = self.parse_operand()?;
                    stmts.push(SpannedStmt {
                        loc,
                        kind: StmtKind::BufStore {
                            buf,
                            idx,
                            val,
                            is_f64,
                        },
                    });
                }
                Some("slice.store") | Some("fslice.store") => {
                    let is_f64 = self.next()? == "fslice.store";
                    let slice = self.next()?;
                    self.expect(",")?;
                    let idx = self.parse_operand()?;
                    self.expect(",")?;
                    let val = self.parse_operand()?;
                    stmts.push(SpannedStmt {
                        loc,
                        kind: StmtKind::SliceStore {
                            slice,
                            idx,
                            val,
                            is_f64,
                        },
                    });
                }
                Some("iterate") => {
                    let kind = self.parse_iterate(None)?;
                    stmts.push(SpannedStmt { loc, kind });
                }
                Some("(") => {
                    self.next()?;
                    let ltok = self.next_tok()?;
                    self.define_var(&ltok.text, ltok.line)?;
                    self.expect(",")?;
                    let rtok = self.next_tok()?;
                    self.define_var(&rtok.text, rtok.line)?;
                    self.expect(")")?;
                    self.expect("=")?;
                    self.expect("unpair")?;
                    let src = self.next()?;
                    stmts.push(SpannedStmt {
                        loc,
                        kind: StmtKind::Unpair {
                            left: ltok.text,
                            right: rtok.text,
                            src,
                        },
                    });
                }
                Some(tok) if tok.starts_with('%') => {
                    let dst_tok = self.next_tok()?;
                    self.define_var(&dst_tok.text, dst_tok.line)?;
                    let dst = dst_tok.text;
                    self.expect("=")?;
                    match self.peek() {
                        Some("call") => {
                            self.next()?;
                            let callee = self.next()?;
                            self.expect("(")?;
                            let mut args = Vec::new();
                            while self.peek() != Some(")") {
                                args.push(self.parse_operand()?);
                                if self.peek() == Some(",") {
                                    self.next()?;
                                }
                            }
                            self.expect(")")?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::Call { dst, callee, args },
                            });
                        }
                        Some("struct.new") => {
                            self.next()?;
                            let struct_name = self.next()?;
                            self.expect("{")?;
                            let mut field_inits = Vec::new();
                            while self.peek() != Some("}") {
                                let fname = self.next()?;
                                self.expect(":")?;
                                let val = self.parse_operand()?;
                                field_inits.push((fname, val));
                                if self.peek() == Some(",") {
                                    self.next()?;
                                }
                            }
                            self.expect("}")?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::StructNew {
                                    dst,
                                    struct_name,
                                    field_inits,
                                },
                            });
                        }
                        Some("struct.get") => {
                            self.next()?;
                            let src = self.next()?;
                            self.expect(",")?;
                            let field = self.next()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::StructGet { dst, src, field },
                            });
                        }
                        Some("slice.view") => {
                            self.next()?;
                            let source = self.next()?;
                            self.expect(",")?;
                            let offset = self.parse_operand()?;
                            self.expect(",")?;
                            let len = self.parse_operand()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::SliceView {
                                    dst,
                                    source,
                                    offset,
                                    len,
                                },
                            });
                        }
                        Some("slice.load") | Some("fslice.load") => {
                            let is_f64 = self.next()? == "fslice.load";
                            let slice = self.next()?;
                            self.expect(",")?;
                            let idx = self.parse_operand()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::SliceLoad {
                                    dst,
                                    slice,
                                    idx,
                                    is_f64,
                                },
                            });
                        }
                        Some("slice.len") => {
                            self.next()?;
                            let slice = self.next()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::SliceLen { dst, slice },
                            });
                        }
                        Some("buf.load") | Some("fbuf.load") => {
                            let is_f64 = self.next()? == "fbuf.load";
                            let buf = self.next()?;
                            self.expect(",")?;
                            let idx = self.parse_operand()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::BufLoad {
                                    dst,
                                    buf,
                                    idx,
                                    is_f64,
                                },
                            });
                        }
                        Some("if") => {
                            self.next()?;
                            let cond = self.parse_operand()?;
                            let (then_body, ty) = self.parse_block(true)?;
                            self.expect("else")?;
                            let (else_body, ey) = self.parse_block(true)?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::If {
                                    dst,
                                    cond,
                                    then_body,
                                    then_yield: ty.ok_or("missing yield in then branch")?,
                                    else_body,
                                    else_yield: ey.ok_or("missing yield in else branch")?,
                                },
                            });
                        }
                        Some("case") => {
                            self.next()?;
                            let scrutinee = self.next()?;
                            self.expect("{")?;
                            self.expect("inl")?;
                            self.expect("(")?;
                            let itok = self.next_tok()?;
                            self.define_var(&itok.text, itok.line)?;
                            self.expect(")")?;
                            self.expect("=>")?;
                            let (inl_body, iy) = self.parse_block(true)?;
                            self.skip_semis();
                            self.expect("inr")?;
                            self.expect("(")?;
                            let rtok = self.next_tok()?;
                            self.define_var(&rtok.text, rtok.line)?;
                            self.expect(")")?;
                            self.expect("=>")?;
                            let (inr_body, ry) = self.parse_block(true)?;
                            self.skip_semis();
                            self.expect("}")?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::Case {
                                    dst,
                                    scrutinee,
                                    inl_var: itok.text,
                                    inl_body,
                                    inl_yield: iy.ok_or("missing yield in inl branch")?,
                                    inr_var: rtok.text,
                                    inr_body,
                                    inr_yield: ry.ok_or("missing yield in inr branch")?,
                                },
                            });
                        }
                        Some("iterate") => {
                            let kind = self.parse_iterate(Some(dst))?;
                            stmts.push(SpannedStmt { loc, kind });
                        }
                        Some(_) => {
                            let op = self.next()?;
                            let mut args = vec![self.parse_operand()?];
                            while self.peek() == Some(",") {
                                self.next()?;
                                args.push(self.parse_operand()?);
                            }
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::Assign { dst, op, args },
                            });
                        }
                        None => {
                            return Err(format!(
                                "E_PARSE_EOF (line {}): unexpected EOF after `=`",
                                loc.line
                            ))
                        }
                    }
                }
                other => {
                    return Err(format!(
                        "E_PARSE_SYNTAX (line {}): unexpected token `{other:?}` in block",
                        loc.line
                    ));
                }
            }
        }
        if expect_yield && yielded.is_none() {
            return Err("E_PARSE_YIELD: expected `yield <val>` at end of branch block".into());
        }
        Ok((stmts, yielded))
    }

    fn parse_iterate(&mut self, dst: Option<String>) -> Result<StmtKind, String> {
        self.expect("iterate")?;
        let count = self.parse_operand()?;
        self.expect("(")?;
        let idx_tok = self.next_tok()?;
        self.define_var(&idx_tok.text, idx_tok.line)?;
        let mut acc_init = None;
        if self.peek() == Some(",") {
            self.next()?;
            let acc_tok = self.next_tok()?;
            self.define_var(&acc_tok.text, acc_tok.line)?;
            self.expect("=")?;
            let init_val = self.parse_operand()?;
            acc_init = Some((acc_tok.text, init_val));
        }
        self.expect(")")?;
        let need_yield = acc_init.is_some();
        let (body, acc_yield) = self.parse_block(need_yield)?;
        Ok(StmtKind::Iterate {
            dst,
            count,
            idx_var: idx_tok.text,
            acc_init,
            body,
            acc_yield,
        })
    }

    fn parse_module(&mut self) -> Result<NssaModule, String> {
        let mut structs = Vec::new();
        let mut struct_map = BTreeMap::new();
        let mut functions = Vec::new();
        let mut seen_fns = BTreeSet::new();
        loop {
            self.skip_semis();
            match self.peek() {
                None => break,
                Some("struct") => {
                    let sdef = self.parse_struct_def()?;
                    struct_map.insert(sdef.name.clone(), sdef.clone());
                    structs.push(sdef);
                }
                Some("fn") => {
                    let fdef = self.parse_fn_def()?;
                    if !seen_fns.insert(fdef.name.clone()) {
                        return Err(format!(
                            "E_FN_REDEF (line {}): function `{}` already defined",
                            fdef.line, fdef.name
                        ));
                    }
                    functions.push(fdef);
                }
                Some(other) => {
                    let loc = self.peek_loc();
                    return Err(format!(
                        "E_PARSE_TOPLEVEL (line {}): expected `struct` or `fn`, got `{other}`",
                        loc.line
                    ));
                }
            }
        }
        if functions.is_empty() {
            return Err("E_EMPTY_MODULE: .nssa module contains no functions".into());
        }
        Ok(NssaModule {
            structs,
            struct_map,
            functions,
        })
    }
}

fn parse_nssa_module(src: &str) -> Result<NssaModule, String> {
    let toks = tokenize_nssa(src);
    let mut parser = Parser {
        toks: &toks,
        pos: 0,
        all_defined_vars: BTreeSet::new(),
        known_structs: BTreeSet::new(),
    };
    parser.parse_module()
}

// ---------------------------------------------------------------------------
// DWARF + Loop Metadata Pool
// ---------------------------------------------------------------------------

struct MetadataPool {
    debug_dwarf: bool,
    nodes: Vec<(usize, String)>,
    next_id: usize,
    cu_id: Option<usize>,
    file_id: Option<usize>,
    dwarf_ver_id: Option<usize>,
    dbg_info_ver_id: Option<usize>,
    ident_id: Option<usize>,
    subroutine_ty_id: Option<usize>,
    loop_md_id: Option<usize>,
    loc_cache: BTreeMap<(usize, u32, u32), usize>,
}

impl MetadataPool {
    fn new(debug_dwarf: bool, filename: &str, directory: &str) -> Self {
        let mut pool = Self {
            debug_dwarf,
            nodes: Vec::new(),
            next_id: 0,
            cu_id: None,
            file_id: None,
            dwarf_ver_id: None,
            dbg_info_ver_id: None,
            ident_id: None,
            subroutine_ty_id: None,
            loop_md_id: None,
            loc_cache: BTreeMap::new(),
        };
        if debug_dwarf {
            let cu_id = pool.alloc_placeholder();
            let file_id = pool.push(format!(
                "!DIFile(filename: \"{}\", directory: \"{}\")",
                escape_llvm_str(filename),
                escape_llvm_str(directory)
            ));
            pool.set(
                cu_id,
                format!(
                    "distinct !DICompileUnit(language: DW_LANG_C99, file: !{file_id}, producer: \"noble-gpu-lower nssa/1\", isOptimized: true, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: None)"
                ),
            );
            let dwarf_ver_id = pool.push("!{i32 7, !\"Dwarf Version\", i32 4}".into());
            let dbg_info_ver_id = pool.push("!{i32 2, !\"Debug Info Version\", i32 3}".into());
            let ident_id = pool.push("!{!\"noble-gpu-lower nssa/1\"}".into());
            let i64_ty =
                pool.push("!DIBasicType(name: \"i64\", size: 64, encoding: DW_ATE_signed)".into());
            let ty_list = pool.push(format!("!{{!{i64_ty}}}"));
            let sub_ty = pool.push(format!("!DISubroutineType(types: !{ty_list})"));
            pool.cu_id = Some(cu_id);
            pool.file_id = Some(file_id);
            pool.dwarf_ver_id = Some(dwarf_ver_id);
            pool.dbg_info_ver_id = Some(dbg_info_ver_id);
            pool.ident_id = Some(ident_id);
            pool.subroutine_ty_id = Some(sub_ty);
        }
        pool
    }

    fn alloc_placeholder(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        self.nodes.push((id, String::new()));
        id
    }

    fn set(&mut self, id: usize, body: String) {
        if let Some((_, slot)) = self.nodes.iter_mut().find(|(k, _)| *k == id) {
            *slot = body;
        }
    }

    fn push(&mut self, body: String) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        self.nodes.push((id, body));
        id
    }

    fn ensure_loop_md(&mut self) -> usize {
        if let Some(id) = self.loop_md_id {
            return id;
        }
        let loop_id = self.alloc_placeholder();
        let vec_en = self.push("!{!\"llvm.loop.vectorize.enable\", i1 true}".into());
        let interleave = self.push("!{!\"llvm.loop.interleave.count\", i32 4}".into());
        self.set(
            loop_id,
            format!("distinct !{{!{loop_id}, !{vec_en}, !{interleave}}}"),
        );
        self.loop_md_id = Some(loop_id);
        loop_id
    }

    fn add_subprogram(&mut self, fn_name: &str, line: u32) -> Option<usize> {
        if !self.debug_dwarf {
            return None;
        }
        let file_id = self.file_id?;
        let sub_ty = self.subroutine_ty_id?;
        let cu_id = self.cu_id?;
        let esc = escape_llvm_str(fn_name);
        let id = self.push(format!(
            "distinct !DISubprogram(name: \"{esc}\", linkageName: \"{esc}\", scope: !{file_id}, file: !{file_id}, line: {line}, type: !{sub_ty}, scopeLine: {line}, spFlags: DISPFlagDefinition, unit: !{cu_id})"
        ));
        Some(id)
    }

    fn intern_loc(&mut self, scope: Option<usize>, loc: Loc) -> Option<usize> {
        if !self.debug_dwarf {
            return None;
        }
        let scope_id = scope?;
        let key = (scope_id, loc.line, loc.col);
        if let Some(&existing) = self.loc_cache.get(&key) {
            return Some(existing);
        }
        let id = self.push(format!(
            "!DILocation(line: {}, column: {}, scope: !{scope_id})",
            loc.line, loc.col
        ));
        self.loc_cache.insert(key, id);
        Some(id)
    }

    fn render(&self) -> String {
        if self.nodes.is_empty() {
            return String::new();
        }
        let mut out = String::new();
        if self.debug_dwarf {
            if let Some(cu) = self.cu_id {
                out.push_str(&format!("\n!llvm.dbg.cu = !{{!{cu}}}\n"));
            }
            if let (Some(dv), Some(div)) = (self.dwarf_ver_id, self.dbg_info_ver_id) {
                out.push_str(&format!("!llvm.module.flags = !{{!{dv}, !{div}}}\n"));
            }
            if let Some(ident) = self.ident_id {
                out.push_str(&format!("!llvm.ident = !{{!{ident}}}\n"));
            }
        }
        out.push('\n');
        for (id, body) in &self.nodes {
            out.push_str(&format!("!{id} = {body}\n"));
        }
        out
    }
}

fn escape_llvm_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            c => out.push(c),
        }
    }
    out
}

// ---------------------------------------------------------------------------
// SSA Values & Function Lowering
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum SsaVal {
    I64(String),
    F64(String),
    Sum {
        tag: String,
        payload: String,
    },
    Pair(Box<SsaVal>, Box<SsaVal>),
    Struct {
        name: String,
        reg: String,
    },
    Slice {
        buf_root: usize,
        base_ptr: String,
        off: String,
        len: String,
    },
    Buf {
        buf_root: usize,
        ptr: String,
    },
}

impl SsaVal {
    fn value_ty(&self) -> Result<NssaTy, String> {
        match self {
            SsaVal::I64(_) => Ok(NssaTy::I64),
            SsaVal::F64(_) => Ok(NssaTy::F64),
            SsaVal::Sum { .. } => Ok(NssaTy::Sum),
            SsaVal::Pair(a, b) => Ok(NssaTy::Pair(
                Box::new(a.value_ty()?),
                Box::new(b.value_ty()?),
            )),
            SsaVal::Struct { name, .. } => Ok(NssaTy::Struct(name.clone())),
            SsaVal::Slice { .. } => {
                Err("E_TYPE_MISMATCH: linear slice is not a copyable value".into())
            }
            SsaVal::Buf { .. } => {
                Err("E_TYPE_MISMATCH: linear buffer is not a copyable value".into())
            }
        }
    }

    fn llvm_reg_and_ty(&self) -> Result<(String, String), String> {
        match self {
            SsaVal::I64(r) => Ok(("i64".into(), r.clone())),
            SsaVal::F64(r) => Ok(("double".into(), r.clone())),
            SsaVal::Struct { name, reg } => Ok((format!("%struct.{name}"), reg.clone())),
            other => Err(format!(
                "E_TYPE_MISMATCH: value `{other:?}` has no direct LLVM scalar/struct ABI representation"
            )),
        }
    }
}

#[derive(Clone, Debug)]
struct FnSig {
    buf_count: usize,
    value_params: Vec<NssaTy>,
    ret_ty: NssaTy,
}

struct FnEmitter<'a> {
    structs: &'a BTreeMap<String, StructDef>,
    fn_sigs: &'a BTreeMap<String, FnSig>,
    md: &'a mut MetadataPool,
    scope_id: Option<usize>,
    body: String,
    next_tmp: usize,
    next_lbl: usize,
    cur_block: String,
    uses_fabs: bool,
    linear_ops_checked: usize,
    dwarf_locs_emitted: usize,
}

impl<'a> FnEmitter<'a> {
    fn new(
        structs: &'a BTreeMap<String, StructDef>,
        fn_sigs: &'a BTreeMap<String, FnSig>,
        md: &'a mut MetadataPool,
        scope_id: Option<usize>,
    ) -> Self {
        Self {
            structs,
            fn_sigs,
            md,
            scope_id,
            body: String::new(),
            next_tmp: 0,
            next_lbl: 0,
            cur_block: "entry".into(),
            uses_fabs: false,
            linear_ops_checked: 0,
            dwarf_locs_emitted: 0,
        }
    }

    fn fresh(&mut self, p: &str) -> String {
        let id = self.next_tmp;
        self.next_tmp += 1;
        format!("%{p}{id}")
    }

    fn fresh_lbl(&mut self, p: &str) -> String {
        let id = self.next_lbl;
        self.next_lbl += 1;
        format!("{p}_{id}")
    }

    fn emit_inst(&mut self, line: &str, loc: Loc) {
        self.body.push_str("  ");
        self.body.push_str(line);
        if let Some(dbg_id) = self.md.intern_loc(self.scope_id, loc) {
            self.body.push_str(&format!(", !dbg !{dbg_id}"));
            self.dwarf_locs_emitted += 1;
        }
        self.body.push('\n');
    }

    fn emit_phi(&mut self, line: &str) {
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
            other => Err(format!(
                "E_TYPE_MISMATCH: expected i64 operand, got {other:?}"
            )),
        }
    }

    fn expect_f64(&self, op: &Operand, env: &BTreeMap<String, SsaVal>) -> Result<String, String> {
        match self.eval_op(op, env)? {
            SsaVal::F64(v) => Ok(v),
            other => Err(format!(
                "E_TYPE_MISMATCH: expected f64 operand, got {other:?}"
            )),
        }
    }

    fn merge_val(&mut self, a: SsaVal, b: SsaVal, ba: &str, bb: &str) -> Result<SsaVal, String> {
        match (a, b) {
            (SsaVal::I64(x), SsaVal::I64(y)) => {
                let p = self.fresh("phi_");
                self.emit_phi(&format!("{p} = phi i64 [ {x}, %{ba} ], [ {y}, %{bb} ]"));
                Ok(SsaVal::I64(p))
            }
            (SsaVal::F64(x), SsaVal::F64(y)) => {
                let p = self.fresh("fphi_");
                self.emit_phi(&format!("{p} = phi double [ {x}, %{ba} ], [ {y}, %{bb} ]"));
                Ok(SsaVal::F64(p))
            }
            (SsaVal::Struct { name: n1, reg: r1 }, SsaVal::Struct { name: n2, reg: r2 })
                if n1 == n2 =>
            {
                let p = self.fresh("sphi_");
                self.emit_phi(&format!(
                    "{p} = phi %struct.{n1} [ {r1}, %{ba} ], [ {r2}, %{bb} ]"
                ));
                Ok(SsaVal::Struct { name: n1, reg: p })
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
                self.emit_phi(&format!("{tp} = phi i1 [ {t1}, %{ba} ], [ {t2}, %{bb} ]"));
                self.emit_phi(&format!("{pp} = phi i64 [ {p1}, %{ba} ], [ {p2}, %{bb} ]"));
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
            (x, y) => Err(format!(
                "E_TYPE_MISMATCH: branch yield type mismatch: {x:?} vs {y:?}"
            )),
        }
    }

    fn emit_stmts(
        &mut self,
        stmts: &[SpannedStmt],
        env: &mut BTreeMap<String, SsaVal>,
    ) -> Result<Option<(SsaVal, Loc)>, String> {
        for stmt in stmts {
            let loc = stmt.loc;
            match &stmt.kind {
                StmtKind::Assign { dst, op, args } => {
                    let val = self.emit_assign(op, args, env, loc)?;
                    env.insert(dst.clone(), val);
                }
                StmtKind::Call { dst, callee, args } => {
                    let sig = self
                        .fn_sigs
                        .get(callee)
                        .ok_or_else(|| {
                            format!(
                                "E_UNKNOWN_FN (line {}): undefined callee `{callee}`",
                                loc.line
                            )
                        })?
                        .clone();
                    let expected_arity = sig.buf_count + sig.value_params.len();
                    if args.len() != expected_arity {
                        return Err(format!(
                            "E_CALL_ARITY (line {}): `{callee}` expects {expected_arity} args, got {}",
                            loc.line,
                            args.len()
                        ));
                    }
                    let mut llvm_args = Vec::with_capacity(args.len());
                    let mut used_buf_roots = BTreeSet::new();
                    for (i, arg) in args.iter().enumerate() {
                        let v = self.eval_op(arg, env)?;
                        if i < sig.buf_count {
                            match v {
                                SsaVal::Buf { buf_root, ptr } => {
                                    if !used_buf_roots.insert(buf_root) {
                                        return Err(format!(
                                            "E_AFFINE_ALIAS_VIOLATION (line {}): overlapping linear buffer root `buf_{buf_root}` passed twice to `{callee}`",
                                            loc.line
                                        ));
                                    }
                                    self.linear_ops_checked += 1;
                                    llvm_args.push(format!("ptr {ptr}"));
                                }
                                other => {
                                    return Err(format!(
                                        "E_TYPE_MISMATCH (line {}): arg {i} of `{callee}` expects linear `buf`, got {other:?}",
                                        loc.line
                                    ));
                                }
                            }
                        } else {
                            let exp_ty = &sig.value_params[i - sig.buf_count];
                            let got_ty = v.value_ty()?;
                            if &got_ty != exp_ty {
                                return Err(format!(
                                    "E_TYPE_MISMATCH (line {}): arg {i} of `{callee}` expects {}, got {}",
                                    loc.line,
                                    exp_ty.display_name(),
                                    got_ty.display_name()
                                ));
                            }
                            let (lt, reg) = v.llvm_reg_and_ty()?;
                            llvm_args.push(format!("{lt} {reg}"));
                        }
                    }
                    let ret_llvm = sig.ret_ty.llvm_ty()?;
                    let r = self.fresh("call_");
                    self.emit_inst(
                        &format!("{r} = call {ret_llvm} @{callee}({})", llvm_args.join(", ")),
                        loc,
                    );
                    let res_val = match sig.ret_ty {
                        NssaTy::I64 => SsaVal::I64(r),
                        NssaTy::F64 => SsaVal::F64(r),
                        NssaTy::Struct(sname) => SsaVal::Struct {
                            name: sname,
                            reg: r,
                        },
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: unsupported return type `{}`",
                                other.display_name()
                            ))
                        }
                    };
                    env.insert(dst.clone(), res_val);
                }
                StmtKind::StructNew {
                    dst,
                    struct_name,
                    field_inits,
                } => {
                    let sdef = self
                        .structs
                        .get(struct_name)
                        .ok_or_else(|| {
                            format!(
                                "E_STRUCT_UNKNOWN (line {}): unknown struct `{struct_name}`",
                                loc.line
                            )
                        })?
                        .clone();
                    let mut provided: BTreeMap<String, SsaVal> = BTreeMap::new();
                    for (fname, fop) in field_inits {
                        if !sdef.fields.iter().any(|(n, _)| n == fname) {
                            return Err(format!(
                                "E_STRUCT_UNKNOWN_FIELD (line {}): struct `{struct_name}` has no field `{fname}`",
                                loc.line
                            ));
                        }
                        if provided.contains_key(fname) {
                            return Err(format!(
                                "E_STRUCT_DUP_FIELD (line {}): duplicate initializer for field `{fname}` of `{struct_name}`",
                                loc.line
                            ));
                        }
                        let val = self.eval_op(fop, env)?;
                        provided.insert(fname.clone(), val);
                    }
                    let mut cur_reg = "poison".to_string();
                    for (idx, (fname, fty)) in sdef.fields.iter().enumerate() {
                        let fval = provided.get(fname).ok_or_else(|| {
                            format!(
                                "E_STRUCT_MISSING_FIELD (line {}): missing field `{fname}` in `struct.new {struct_name}`",
                                loc.line
                            )
                        })?;
                        let got_ty = fval.value_ty()?;
                        if &got_ty != fty {
                            return Err(format!(
                                "E_TYPE_MISMATCH (line {}): field `{struct_name}.{fname}` expects {}, got {}",
                                loc.line,
                                fty.display_name(),
                                got_ty.display_name()
                            ));
                        }
                        let (lt, reg) = fval.llvm_reg_and_ty()?;
                        let next_reg = self.fresh("st_");
                        self.emit_inst(
                            &format!(
                                "{next_reg} = insertvalue %struct.{struct_name} {cur_reg}, {lt} {reg}, {idx}"
                            ),
                            loc,
                        );
                        cur_reg = next_reg;
                    }
                    env.insert(
                        dst.clone(),
                        SsaVal::Struct {
                            name: struct_name.clone(),
                            reg: cur_reg,
                        },
                    );
                }
                StmtKind::StructGet { dst, src, field } => {
                    let (struct_name, reg) = match env.get(src).cloned() {
                        Some(SsaVal::Struct { name, reg }) => (name, reg),
                        Some(other) => {
                            return Err(format!(
                                "E_STRUCT_EXPECTED (line {}): `struct.get` on `{src}` expects struct, got {other:?}",
                                loc.line
                            ));
                        }
                        None => {
                            return Err(format!(
                                "E_SSA_UNDEF (line {}): undefined SSA value `{src}`",
                                loc.line
                            ));
                        }
                    };
                    let sdef = self
                        .structs
                        .get(&struct_name)
                        .ok_or_else(|| format!("E_STRUCT_UNKNOWN: `{struct_name}`"))?;
                    let (field_idx, (_, fty)) = sdef
                        .fields
                        .iter()
                        .enumerate()
                        .find(|(_, (n, _))| n == field)
                        .ok_or_else(|| {
                            format!(
                                "E_STRUCT_UNKNOWN_FIELD (line {}): struct `{struct_name}` has no field `{field}`",
                                loc.line
                            )
                        })?;
                    let out_reg = self.fresh("fld_");
                    self.emit_inst(
                        &format!(
                            "{out_reg} = extractvalue %struct.{struct_name} {reg}, {field_idx}"
                        ),
                        loc,
                    );
                    let out_val = match fty {
                        NssaTy::I64 => SsaVal::I64(out_reg),
                        NssaTy::F64 => SsaVal::F64(out_reg),
                        NssaTy::Struct(nested) => SsaVal::Struct {
                            name: nested.clone(),
                            reg: out_reg,
                        },
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: unsupported struct field type `{}`",
                                other.display_name()
                            ))
                        }
                    };
                    env.insert(dst.clone(), out_val);
                }
                StmtKind::SliceView {
                    dst,
                    source,
                    offset,
                    len,
                } => {
                    let req_off = self.expect_i64(offset, env)?;
                    let req_len = self.expect_i64(len, env)?;
                    let src_val = env.get(source).cloned().ok_or_else(|| {
                        format!(
                            "E_BUF_UNKNOWN (line {}): unknown buffer/slice `{source}` in `slice.view`",
                            loc.line
                        )
                    })?;
                    self.linear_ops_checked += 1;
                    match src_val {
                        SsaVal::Buf { buf_root, ptr } => {
                            // Fail-closed sanitization: negative offset or negative length clamps len -> 0 (zero UB!)
                            let off_neg = self.fresh("sneg_");
                            let len_neg = self.fresh("slneg_");
                            let bad_view = self.fresh("sbad_");
                            let safe_off = self.fresh("soff_");
                            let safe_len = self.fresh("slen_");
                            self.emit_inst(&format!("{off_neg} = icmp slt i64 {req_off}, 0"), loc);
                            self.emit_inst(&format!("{len_neg} = icmp slt i64 {req_len}, 0"), loc);
                            self.emit_inst(
                                &format!("{bad_view} = or i1 {off_neg}, {len_neg}"),
                                loc,
                            );
                            self.emit_inst(
                                &format!("{safe_off} = select i1 {bad_view}, i64 0, i64 {req_off}"),
                                loc,
                            );
                            self.emit_inst(
                                &format!("{safe_len} = select i1 {bad_view}, i64 0, i64 {req_len}"),
                                loc,
                            );
                            env.insert(
                                dst.clone(),
                                SsaVal::Slice {
                                    buf_root,
                                    base_ptr: ptr,
                                    off: safe_off,
                                    len: safe_len,
                                },
                            );
                        }
                        SsaVal::Slice {
                            buf_root,
                            base_ptr,
                            off: parent_off,
                            len: parent_len,
                        } => {
                            // Sub-slice clamped cleanly within parent slice [0, parent_len]
                            let off_neg = self.fresh("sneg_");
                            let len_neg = self.fresh("slneg_");
                            let off_gt = self.fresh("sogt_");
                            let bad1 = self.fresh("sbad1_");
                            let bad = self.fresh("sbad_");
                            let rem = self.fresh("srem_");
                            let len_gt_rem = self.fresh("slgt_");
                            let clamped_len = self.fresh("sclen_");
                            let final_len = self.fresh("slen_");
                            let raw_off = self.fresh("sroff_");
                            let final_off = self.fresh("soff_");

                            self.emit_inst(&format!("{off_neg} = icmp slt i64 {req_off}, 0"), loc);
                            self.emit_inst(&format!("{len_neg} = icmp slt i64 {req_len}, 0"), loc);
                            self.emit_inst(
                                &format!("{off_gt} = icmp sgt i64 {req_off}, {parent_len}"),
                                loc,
                            );
                            self.emit_inst(&format!("{bad1} = or i1 {off_neg}, {len_neg}"), loc);
                            self.emit_inst(&format!("{bad} = or i1 {bad1}, {off_gt}"), loc);
                            self.emit_inst(
                                &format!("{rem} = sub i64 {parent_len}, {req_off}"),
                                loc,
                            );
                            self.emit_inst(
                                &format!("{len_gt_rem} = icmp sgt i64 {req_len}, {rem}"),
                                loc,
                            );
                            self.emit_inst(
                                &format!(
                                    "{clamped_len} = select i1 {len_gt_rem}, i64 {rem}, i64 {req_len}"
                                ),
                                loc,
                            );
                            self.emit_inst(
                                &format!("{final_len} = select i1 {bad}, i64 0, i64 {clamped_len}"),
                                loc,
                            );
                            self.emit_inst(
                                &format!("{raw_off} = add i64 {parent_off}, {req_off}"),
                                loc,
                            );
                            self.emit_inst(
                                &format!(
                                    "{final_off} = select i1 {bad}, i64 {parent_off}, i64 {raw_off}"
                                ),
                                loc,
                            );
                            env.insert(
                                dst.clone(),
                                SsaVal::Slice {
                                    buf_root,
                                    base_ptr,
                                    off: final_off,
                                    len: final_len,
                                },
                            );
                        }
                        other => {
                            return Err(format!(
                                "E_SLICE_EXPECTED (line {}): `slice.view` requires `buf` or `slice`, got {other:?}",
                                loc.line
                            ));
                        }
                    }
                }
                StmtKind::SliceLen { dst, slice } => match env.get(slice).cloned() {
                    Some(SsaVal::Slice { len, .. }) => {
                        env.insert(dst.clone(), SsaVal::I64(len));
                    }
                    other => {
                        return Err(format!(
                            "E_SLICE_EXPECTED (line {}): `slice.len` on `{slice}` expects slice, got {other:?}",
                            loc.line
                        ));
                    }
                },
                StmtKind::SliceLoad {
                    dst,
                    slice,
                    idx,
                    is_f64,
                } => {
                    let (base_ptr, off, len) = match env.get(slice).cloned() {
                        Some(SsaVal::Slice {
                            base_ptr, off, len, ..
                        }) => (base_ptr, off, len),
                        other => {
                            return Err(format!(
                                "E_SLICE_EXPECTED (line {}): `slice.load` on `{slice}` expects slice, got {other:?}",
                                loc.line
                            ));
                        }
                    };
                    self.linear_ops_checked += 1;
                    let iv = self.expect_i64(idx, env)?;
                    let ge0 = self.fresh("sl_ge0_");
                    let ltl = self.fresh("sl_ltl_");
                    let ok = self.fresh("sl_okc_");
                    let l_ok = self.fresh_lbl("sl_ok");
                    let l_oob = self.fresh_lbl("sl_oob");
                    let l_join = self.fresh_lbl("sl_join");

                    self.emit_inst(&format!("{ge0} = icmp sge i64 {iv}, 0"), loc);
                    self.emit_inst(&format!("{ltl} = icmp slt i64 {iv}, {len}"), loc);
                    self.emit_inst(&format!("{ok} = and i1 {ge0}, {ltl}"), loc);
                    self.emit_inst(&format!("br i1 {ok}, label %{l_ok}, label %{l_oob}"), loc);

                    self.emit_lbl(&l_ok);
                    let abs_idx = self.fresh("sl_abs_");
                    let ptr = self.fresh("sl_gep_");
                    let ld = self.fresh("sl_ld_");
                    let llvm_ty = if *is_f64 { "double" } else { "i64" };
                    self.emit_inst(&format!("{abs_idx} = add i64 {off}, {iv}"), loc);
                    self.emit_inst(
                        &format!("{ptr} = getelementptr inbounds {llvm_ty}, ptr {base_ptr}, i64 {abs_idx}"),
                        loc,
                    );
                    self.emit_inst(&format!("{ld} = load {llvm_ty}, ptr {ptr}, align 8"), loc);
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_oob);
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_join);
                    let out = self.fresh("sl_val_");
                    let default_lit = if *is_f64 { "0.0" } else { "0" };
                    self.emit_phi(&format!(
                        "{out} = phi {llvm_ty} [ {ld}, %{l_ok} ], [ {default_lit}, %{l_oob} ]"
                    ));
                    env.insert(
                        dst.clone(),
                        if *is_f64 {
                            SsaVal::F64(out)
                        } else {
                            SsaVal::I64(out)
                        },
                    );
                }
                StmtKind::SliceStore {
                    slice,
                    idx,
                    val,
                    is_f64,
                } => {
                    let (base_ptr, off, len) = match env.get(slice).cloned() {
                        Some(SsaVal::Slice {
                            base_ptr, off, len, ..
                        }) => (base_ptr, off, len),
                        other => {
                            return Err(format!(
                                "E_SLICE_EXPECTED (line {}): `slice.store` on `{slice}` expects slice, got {other:?}",
                                loc.line
                            ));
                        }
                    };
                    self.linear_ops_checked += 1;
                    let iv = self.expect_i64(idx, env)?;
                    let sv = if *is_f64 {
                        self.expect_f64(val, env)?
                    } else {
                        self.expect_i64(val, env)?
                    };
                    let ge0 = self.fresh("ss_ge0_");
                    let ltl = self.fresh("ss_ltl_");
                    let ok = self.fresh("ss_okc_");
                    let l_ok = self.fresh_lbl("ss_ok");
                    let l_join = self.fresh_lbl("ss_join");

                    self.emit_inst(&format!("{ge0} = icmp sge i64 {iv}, 0"), loc);
                    self.emit_inst(&format!("{ltl} = icmp slt i64 {iv}, {len}"), loc);
                    self.emit_inst(&format!("{ok} = and i1 {ge0}, {ltl}"), loc);
                    self.emit_inst(&format!("br i1 {ok}, label %{l_ok}, label %{l_join}"), loc);

                    self.emit_lbl(&l_ok);
                    let abs_idx = self.fresh("ss_abs_");
                    let ptr = self.fresh("ss_gep_");
                    let llvm_ty = if *is_f64 { "double" } else { "i64" };
                    self.emit_inst(&format!("{abs_idx} = add i64 {off}, {iv}"), loc);
                    self.emit_inst(
                        &format!("{ptr} = getelementptr inbounds {llvm_ty}, ptr {base_ptr}, i64 {abs_idx}"),
                        loc,
                    );
                    self.emit_inst(&format!("store {llvm_ty} {sv}, ptr {ptr}, align 8"), loc);
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_join);
                }
                StmtKind::BufLoad {
                    dst,
                    buf,
                    idx,
                    is_f64,
                } => {
                    let base_ptr = match env.get(buf).cloned() {
                        Some(SsaVal::Buf { ptr, .. }) => ptr,
                        _ => {
                            return Err(format!(
                                "E_BUF_UNKNOWN (line {}): unknown buffer `{buf}`",
                                loc.line
                            ));
                        }
                    };
                    self.linear_ops_checked += 1;
                    let iv = self.expect_i64(idx, env)?;
                    let ptr = self.fresh("gep_");
                    let ld = self.fresh("ld_");
                    let ty = if *is_f64 { "double" } else { "i64" };
                    self.emit_inst(
                        &format!("{ptr} = getelementptr inbounds {ty}, ptr {base_ptr}, i64 {iv}"),
                        loc,
                    );
                    self.emit_inst(&format!("{ld} = load {ty}, ptr {ptr}, align 8"), loc);
                    env.insert(
                        dst.clone(),
                        if *is_f64 {
                            SsaVal::F64(ld)
                        } else {
                            SsaVal::I64(ld)
                        },
                    );
                }
                StmtKind::BufStore {
                    buf,
                    idx,
                    val,
                    is_f64,
                } => {
                    let base_ptr = match env.get(buf).cloned() {
                        Some(SsaVal::Buf { ptr, .. }) => ptr,
                        _ => {
                            return Err(format!(
                                "E_BUF_UNKNOWN (line {}): unknown buffer `{buf}`",
                                loc.line
                            ));
                        }
                    };
                    self.linear_ops_checked += 1;
                    let iv = self.expect_i64(idx, env)?;
                    let ptr = self.fresh("gep_");
                    if *is_f64 {
                        let fv = self.expect_f64(val, env)?;
                        self.emit_inst(
                            &format!(
                                "{ptr} = getelementptr inbounds double, ptr {base_ptr}, i64 {iv}"
                            ),
                            loc,
                        );
                        self.emit_inst(&format!("store double {fv}, ptr {ptr}, align 8"), loc);
                    } else {
                        let vv = self.expect_i64(val, env)?;
                        self.emit_inst(
                            &format!(
                                "{ptr} = getelementptr inbounds i64, ptr {base_ptr}, i64 {iv}"
                            ),
                            loc,
                        );
                        self.emit_inst(&format!("store i64 {vv}, ptr {ptr}, align 8"), loc);
                    }
                }
                StmtKind::Unpair { left, right, src } => match env.get(src).cloned() {
                    Some(SsaVal::Pair(a, b)) => {
                        env.insert(left.clone(), *a);
                        env.insert(right.clone(), *b);
                    }
                    other => {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `unpair` expected Pair, got {other:?}",
                            loc.line
                        ))
                    }
                },
                StmtKind::If {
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
                    self.emit_inst(&format!("{c1} = icmp ne i64 {cv}, 0"), loc);
                    self.emit_inst(
                        &format!("br i1 {c1}, label %{l_then}, label %{l_else}"),
                        loc,
                    );

                    let mut t_env = env.clone();
                    self.emit_lbl(&l_then);
                    self.emit_stmts(then_body, &mut t_env)?;
                    let tv = self.eval_op(then_yield, &t_env)?;
                    let t_end = self.cur_block.clone();
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    let mut e_env = env.clone();
                    self.emit_lbl(&l_else);
                    self.emit_stmts(else_body, &mut e_env)?;
                    let ev = self.eval_op(else_yield, &e_env)?;
                    let e_end = self.cur_block.clone();
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_join);
                    let merged = self.merge_val(tv, ev, &t_end, &e_end)?;
                    env.insert(dst.clone(), merged);
                }
                StmtKind::Case {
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
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH (line {}): `case` expected Sum ADT, got {other:?}",
                                loc.line
                            ))
                        }
                    };
                    let l_inl = self.fresh_lbl("case_inl");
                    let l_inr = self.fresh_lbl("case_inr");
                    let l_join = self.fresh_lbl("case_join");
                    self.emit_inst(&format!("br i1 {tag}, label %{l_inr}, label %{l_inl}"), loc);

                    let mut l_env = env.clone();
                    l_env.insert(inl_var.clone(), SsaVal::I64(payload.clone()));
                    self.emit_lbl(&l_inl);
                    self.emit_stmts(inl_body, &mut l_env)?;
                    let lv = self.eval_op(inl_yield, &l_env)?;
                    let l_end = self.cur_block.clone();
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    let mut r_env = env.clone();
                    r_env.insert(inr_var.clone(), SsaVal::I64(payload));
                    self.emit_lbl(&l_inr);
                    self.emit_stmts(inr_body, &mut r_env)?;
                    let rv = self.eval_op(inr_yield, &r_env)?;
                    let r_end = self.cur_block.clone();
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_join);
                    let merged = self.merge_val(lv, rv, &l_end, &r_end)?;
                    env.insert(dst.clone(), merged);
                }
                StmtKind::Iterate {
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

                    let acc_init_val = match acc_init {
                        Some((name, init_op)) => {
                            let iv = self.eval_op(init_op, env)?;
                            let (lt, reg) = iv.llvm_reg_and_ty()?;
                            let ap = self.fresh("acc_");
                            let phi_val = match &iv {
                                SsaVal::I64(_) => SsaVal::I64(ap.clone()),
                                SsaVal::F64(_) => SsaVal::F64(ap.clone()),
                                SsaVal::Struct { name: sn, .. } => SsaVal::Struct {
                                    name: sn.clone(),
                                    reg: ap.clone(),
                                },
                                _ => {
                                    return Err(
                                        "E_TYPE_MISMATCH: unsupported iterate accumulator type"
                                            .into(),
                                    )
                                }
                            };
                            Some((name.clone(), lt, reg, ap, phi_val))
                        }
                        None => None,
                    };

                    // Pre-compile loop body into a detached buffer while sharing metadata/tmp pools!
                    let saved_body = std::mem::take(&mut self.body);
                    let saved_blk = self.cur_block.clone();
                    self.cur_block = l_body.clone();

                    let mut b_env = env.clone();
                    b_env.insert(idx_var.clone(), SsaVal::I64(idx_phi.clone()));
                    if let Some((acc_name, _, _, _, phi_val)) = &acc_init_val {
                        b_env.insert(acc_name.clone(), phi_val.clone());
                    }
                    self.emit_stmts(body, &mut b_env)?;
                    let next_acc_reg = match (acc_yield, &acc_init_val) {
                        (Some(yop), Some((_, exp_lt, _, _, _))) => {
                            let yv = self.eval_op(yop, &b_env)?;
                            let (got_lt, reg) = yv.llvm_reg_and_ty()?;
                            if &got_lt != exp_lt {
                                return Err(format!(
                                    "E_TYPE_MISMATCH (line {}): iterate yield type {got_lt} != init type {exp_lt}",
                                    loc.line
                                ));
                            }
                            Some(reg)
                        }
                        (None, None) => None,
                        _ => return Err("E_PARSE_YIELD: iterate yield/accumulator mismatch".into()),
                    };
                    let body_end = self.cur_block.clone();
                    let sub_body = std::mem::replace(&mut self.body, saved_body);
                    self.cur_block = saved_blk;

                    let loop_md = self.md.ensure_loop_md();

                    self.emit_inst(&format!("br label %{l_hdr}"), loc);
                    self.emit_lbl(&l_hdr);
                    self.emit_phi(&format!(
                        "{idx_phi} = phi i64 [ 0, %{pre_blk} ], [ {idx_next}, %{body_end} ]"
                    ));
                    if let (Some((_, lt, iv_reg, ap, _)), Some(nv_reg)) =
                        (&acc_init_val, &next_acc_reg)
                    {
                        self.emit_phi(&format!(
                            "{ap} = phi {lt} [ {iv_reg}, %{pre_blk} ], [ {nv_reg}, %{body_end} ]"
                        ));
                    }
                    self.emit_inst(&format!("{cmp} = icmp slt i64 {idx_phi}, {cnt}"), loc);
                    self.emit_inst(
                        &format!("br i1 {cmp}, label %{l_body}, label %{l_exit}"),
                        loc,
                    );

                    self.emit_lbl(&l_body);
                    self.body.push_str(&sub_body);
                    self.cur_block = body_end;
                    self.emit_inst(&format!("{idx_next} = add nuw nsw i64 {idx_phi}, 1"), loc);
                    self.emit_inst(&format!("br label %{l_hdr}, !llvm.loop !{loop_md}"), loc);

                    self.emit_lbl(&l_exit);
                    if let (Some(d), Some((_, _, _, _, phi_val))) = (dst, acc_init_val) {
                        env.insert(d.clone(), phi_val);
                    }
                }
                StmtKind::Ret(op) => {
                    return Ok(Some((self.eval_op(op, env)?, loc)));
                }
            }
        }
        Ok(None)
    }

    fn emit_assign(
        &mut self,
        op: &str,
        args: &[Operand],
        env: &BTreeMap<String, SsaVal>,
        loc: Loc,
    ) -> Result<SsaVal, String> {
        let need_args = |n: usize| -> Result<(), String> {
            if args.len() != n {
                return Err(format!(
                    "E_OP_ARITY (line {}): `{op}` expects {n} operand(s), got {}",
                    loc.line,
                    args.len()
                ));
            }
            Ok(())
        };
        match op {
            "i64.add" | "i64.sub" | "i64.mul" | "i64.and" | "i64.or" | "i64.xor" => {
                need_args(2)?;
                let llvm = op.strip_prefix("i64.").unwrap();
                let a = self.expect_i64(&args[0], env)?;
                let b = self.expect_i64(&args[1], env)?;
                let r = self.fresh("v_");
                self.emit_inst(&format!("{r} = {llvm} i64 {a}, {b}"), loc);
                Ok(SsaVal::I64(r))
            }
            "i64.shl" | "i64.shr" | "i64.sar" => {
                need_args(2)?;
                let llvm = match op {
                    "i64.shl" => "shl",
                    "i64.shr" => "lshr",
                    _ => "ashr",
                };
                let a = self.expect_i64(&args[0], env)?;
                let b = self.expect_i64(&args[1], env)?;
                let m = self.fresh("m_");
                let r = self.fresh("v_");
                self.emit_inst(&format!("{m} = and i64 {b}, 63"), loc);
                self.emit_inst(&format!("{r} = {llvm} i64 {a}, {m}"), loc);
                Ok(SsaVal::I64(r))
            }
            "i64.neg" => {
                need_args(1)?;
                let a = self.expect_i64(&args[0], env)?;
                let r = self.fresh("v_");
                self.emit_inst(&format!("{r} = sub i64 0, {a}"), loc);
                Ok(SsaVal::I64(r))
            }
            "i64.eq" | "i64.ne" | "i64.lt" | "i64.le" | "i64.gt" | "i64.ge" | "i64.ult"
            | "i64.ule" | "i64.ugt" | "i64.uge" => {
                need_args(2)?;
                let pred = match op {
                    "i64.eq" => "eq",
                    "i64.ne" => "ne",
                    "i64.lt" => "slt",
                    "i64.le" => "sle",
                    "i64.gt" => "sgt",
                    "i64.ge" => "sge",
                    "i64.ult" => "ult",
                    "i64.ule" => "ule",
                    "i64.ugt" => "ugt",
                    _ => "uge",
                };
                let a = self.expect_i64(&args[0], env)?;
                let b = self.expect_i64(&args[1], env)?;
                let c = self.fresh("c_");
                let r = self.fresh("z_");
                self.emit_inst(&format!("{c} = icmp {pred} i64 {a}, {b}"), loc);
                self.emit_inst(&format!("{r} = zext i1 {c} to i64"), loc);
                Ok(SsaVal::I64(r))
            }
            "f64.add" | "f64.sub" | "f64.mul" | "f64.div" => {
                need_args(2)?;
                let llvm = format!("f{}", op.strip_prefix("f64.").unwrap());
                let a = self.expect_f64(&args[0], env)?;
                let b = self.expect_f64(&args[1], env)?;
                let r = self.fresh("fv_");
                self.emit_inst(&format!("{r} = {llvm} double {a}, {b}"), loc);
                Ok(SsaVal::F64(r))
            }
            "f64.neg" => {
                need_args(1)?;
                let a = self.expect_f64(&args[0], env)?;
                let r = self.fresh("fv_");
                self.emit_inst(&format!("{r} = fneg double {a}"), loc);
                Ok(SsaVal::F64(r))
            }
            "f64.abs" => {
                need_args(1)?;
                let a = self.expect_f64(&args[0], env)?;
                let r = self.fresh("fv_");
                self.uses_fabs = true;
                self.emit_inst(
                    &format!("{r} = call double @llvm.fabs.f64(double {a})"),
                    loc,
                );
                Ok(SsaVal::F64(r))
            }
            "i64.to_f64" => {
                need_args(1)?;
                let a = self.expect_i64(&args[0], env)?;
                let r = self.fresh("fv_");
                self.emit_inst(&format!("{r} = sitofp i64 {a} to double"), loc);
                Ok(SsaVal::F64(r))
            }
            "f64.to_i64" => {
                need_args(1)?;
                let a = self.expect_f64(&args[0], env)?;
                let r = self.fresh("iv_");
                self.emit_inst(&format!("{r} = fptosi double {a} to i64"), loc);
                Ok(SsaVal::I64(r))
            }
            "inl" => {
                need_args(1)?;
                Ok(SsaVal::Sum {
                    tag: "0".into(),
                    payload: self.expect_i64(&args[0], env)?,
                })
            }
            "inr" => {
                need_args(1)?;
                Ok(SsaVal::Sum {
                    tag: "1".into(),
                    payload: self.expect_i64(&args[0], env)?,
                })
            }
            "pair" => {
                need_args(2)?;
                let a = self.eval_op(&args[0], env)?;
                let b = self.eval_op(&args[1], env)?;
                Ok(SsaVal::Pair(Box::new(a), Box::new(b)))
            }
            other => Err(format!(
                "E_UNKNOWN_OP (line {}): unsupported .nssa op `{other}`",
                loc.line
            )),
        }
    }
}

// ---------------------------------------------------------------------------
// Module Lowering Entrypoint
// ---------------------------------------------------------------------------

/// Parses, type-/SSA-/linearity-checks, and lowers a multi-function `.nssa` module to
/// zero-`alloca` x86_64 and AArch64 LLVM IR with optional full DWARF debug info (`--debug-dwarf`).
pub fn lower_nssa_module_to_llvm(
    nssa_source: &str,
    entry_name: &str,
    source_filename: &str,
    source_dir: &str,
    debug_dwarf: bool,
) -> Result<NssaModuleArtifacts, String> {
    let module = parse_nssa_module(nssa_source)?;
    if !module.functions.iter().any(|f| f.name == entry_name) {
        return Err(format!(
            "E_UNKNOWN_FN: entry function `{entry_name}` not found in .nssa module"
        ));
    }

    let raw_b3 = blake3_domain("nssa-module-raw/v1", nssa_source.as_bytes());

    let mut fn_sigs = BTreeMap::new();
    for f in &module.functions {
        fn_sigs.insert(
            f.name.clone(),
            FnSig {
                buf_count: f.buf_params.len(),
                value_params: f.value_params.iter().map(|(_, t)| t.clone()).collect(),
                ret_ty: f.ret_ty.clone(),
            },
        );
    }

    let mut struct_decls = String::new();
    let mut struct_summaries = Vec::new();
    for s in &module.structs {
        let mut llvm_fields = Vec::with_capacity(s.fields.len());
        let mut field_pairs = Vec::with_capacity(s.fields.len());
        for (fname, fty) in &s.fields {
            llvm_fields.push(fty.llvm_ty()?);
            field_pairs.push((fname.clone(), fty.display_name()));
        }
        struct_decls.push_str(&format!(
            "%struct.{} = type {{ {} }}\n",
            s.name,
            llvm_fields.join(", ")
        ));
        struct_summaries.push(NssaStructSummary {
            name: s.name.clone(),
            fields: field_pairs,
            line: s.line,
        });
    }

    let mut md = MetadataPool::new(debug_dwarf, source_filename, source_dir);
    let mut fn_defs_ir = String::new();
    let mut fn_summaries = Vec::new();
    let mut uses_fabs = false;
    let mut total_linear_ops = 0usize;
    let mut max_buffers = 0usize;
    let mut total_dwarf_locs = 0usize;

    for f in &module.functions {
        max_buffers = max_buffers.max(f.buf_params.len());
        let sp_id = md.add_subprogram(&f.name, f.line);
        let mut emitter = FnEmitter::new(&module.struct_map, &fn_sigs, &mut md, sp_id);

        let mut env = BTreeMap::new();
        let mut llvm_params = Vec::new();
        for (b_idx, bname) in f.buf_params.iter().enumerate() {
            let reg = format!("%buf_{b_idx}");
            llvm_params.push(format!("ptr noalias noundef align 8 {reg}"));
            env.insert(
                bname.clone(),
                SsaVal::Buf {
                    buf_root: b_idx,
                    ptr: reg,
                },
            );
        }
        for (v_idx, (pname, pty)) in f.value_params.iter().enumerate() {
            let reg = format!("%in_{v_idx}");
            let lt = pty.llvm_ty()?;
            llvm_params.push(format!("{lt} {reg}"));
            let val = match pty {
                NssaTy::I64 => SsaVal::I64(reg),
                NssaTy::F64 => SsaVal::F64(reg),
                NssaTy::Struct(sn) => SsaVal::Struct {
                    name: sn.clone(),
                    reg,
                },
                other => {
                    return Err(format!(
                        "E_TYPE_MISMATCH: unsupported param type `{}`",
                        other.display_name()
                    ))
                }
            };
            env.insert(pname.clone(), val);
        }

        let (ret_val, ret_loc) = emitter
            .emit_stmts(&f.stmts, &mut env)?
            .ok_or_else(|| format!("E_MISSING_RET: function `{}` missing `ret`", f.name))?;
        let got_ret_ty = ret_val.value_ty()?;
        if got_ret_ty != f.ret_ty {
            return Err(format!(
                "E_TYPE_MISMATCH: function `{}` return type mismatch: expected {}, got {}",
                f.name,
                f.ret_ty.display_name(),
                got_ret_ty.display_name()
            ));
        }
        let (ret_llvm_ty, ret_reg) = ret_val.llvm_reg_and_ty()?;
        emitter.emit_inst(&format!("ret {ret_llvm_ty} {ret_reg}"), ret_loc);

        uses_fabs |= emitter.uses_fabs;
        total_linear_ops += emitter.linear_ops_checked;
        total_dwarf_locs += emitter.dwarf_locs_emitted;

        let dbg_attr = sp_id.map(|id| format!(" !dbg !{id}")).unwrap_or_default();
        fn_defs_ir.push_str(&format!(
            "define {ret_llvm_ty} @{}({}) nounwind{dbg_attr} {{\nentry:\n{}}}\n\n",
            f.name,
            llvm_params.join(", "),
            emitter.body
        ));

        fn_summaries.push(NssaFunctionSummary {
            name: f.name.clone(),
            num_buffers: f.buf_params.len(),
            value_params: f
                .value_params
                .iter()
                .map(|(_, t)| t.display_name())
                .collect(),
            ret_ty: f.ret_ty.display_name(),
            line: f.line,
        });
    }

    let decls = if uses_fabs {
        "declare double @llvm.fabs.f64(double)\n\n"
    } else {
        ""
    };
    let meta_str = md.render();
    let struct_block = if struct_decls.is_empty() {
        String::new()
    } else {
        format!("{struct_decls}\n")
    };

    let render = |triple: &str, dl: &str| {
        format!(
            "; Noble multi-function .nssa module (source={source_filename}, raw_blake3={raw_b3})\n\
source_filename = \"{}\"\n\
target datalayout = \"{dl}\"\n\
target triple = \"{triple}\"\n\n\
{struct_block}{decls}{fn_defs_ir}{meta_str}",
            escape_llvm_str(source_filename)
        )
    };

    let x86_ir = render(X86_64_TRIPLE, X86_64_DATALAYOUT);
    let arm_ir = render(AARCH64_DARWIN_TRIPLE, AARCH64_DARWIN_DATALAYOUT);

    // Zero-alloca invariant check on lowered IR
    let zero_alloca_verified = !x86_ir.lines().any(|l| l.trim_start().contains("= alloca "));
    if !zero_alloca_verified {
        return Err("E_ALLOCA_FORBIDDEN: lowered .nssa IR must have zero `alloca`".into());
    }

    let cert_payload = format!(
        "nssa-module-affine|{entry_name}|max_bufs={max_buffers}|ops={total_linear_ops}|raw={raw_b3}"
    );
    let affine_cert = AffineProofCertificate {
        schema: "noble-affine-cert/v1".to_string(),
        fn_name: entry_name.to_string(),
        num_buffers: max_buffers,
        proven_disjoint_buffers: true,
        linear_ops_checked: total_linear_ops,
        dup_copy_checks: 0,
        certificate_blake3: blake3_domain("noble-affine-cert/v1", cert_payload.as_bytes()),
    };
    let llvm_audit = audit_lowered_llvm_provenance(&x86_ir, Some(&affine_cert))?;

    Ok(NssaModuleArtifacts {
        schema: "nssa-module-llvm/v1".to_string(),
        source_filename: source_filename.to_string(),
        entry_name: entry_name.to_string(),
        structs: struct_summaries,
        functions: fn_summaries,
        raw_source_blake3: raw_b3,
        debug_dwarf,
        dwarf_locations_emitted: total_dwarf_locs,
        zero_alloca_verified,
        affine_cert,
        llvm_audit,
        llvm_x86_64_ir: x86_ir,
        llvm_aarch64_darwin_ir: arm_ir,
    })
}

// ---------------------------------------------------------------------------
// Native Build Pipeline (`build-nssa`)
// ---------------------------------------------------------------------------

fn env_or(key: &str, default: &str) -> String {
    std::env::var(key)
        .ok()
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| default.to_string())
}

fn run_cmd_capture(
    bin: &str,
    args: &[&str],
    stdin_bytes: Option<&[u8]>,
) -> Result<(i32, String, String), String> {
    let mut cmd = Command::new(bin);
    cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed spawning `{bin}`: {e}"))?;
    if let Some(bytes) = stdin_bytes {
        if let Some(mut sin) = child.stdin.take() {
            sin.write_all(bytes)
                .map_err(|e| format!("failed writing stdin to `{bin}`: {e}"))?;
        }
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on `{bin}`: {e}"))?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

fn emit_freestanding_stream_io_c(entry_name: &str, num_buffers: usize) -> String {
    let (decl, bss_out, call_expr) = if num_buffers == 2 {
        (
            format!("extern int64_t {entry_name}(int64_t* frames, int64_t* out_tags, int64_t n);"),
            "static int64_t g_out_tags[4096];\n",
            format!("{entry_name}(g_frames, g_out_tags, n_frames)"),
        )
    } else {
        (
            format!("extern int64_t {entry_name}(int64_t* frames, int64_t n);"),
            "",
            format!("{entry_name}(g_frames, n_frames)"),
        )
    };
    format!(
        "typedef long int64_t;\n\
typedef unsigned long uint64_t;\n\
{decl}\n\
static int64_t g_frames[4096];\n\
{bss_out}\
static inline long noble_sys_read(int fd, void* buf, uint64_t len) {{\n\
    long ret;\n\
    __asm__ volatile(\"syscall\" : \"=a\"(ret) : \"a\"(0L), \"D\"((long)fd), \"S\"(buf), \"d\"(len) : \"rcx\", \"r11\", \"memory\");\n\
    return ret;\n\
}}\n\
static inline long noble_sys_write(int fd, const void* buf, uint64_t len) {{\n\
    long ret;\n\
    __asm__ volatile(\"syscall\" : \"=a\"(ret) : \"a\"(1L), \"D\"((long)fd), \"S\"(buf), \"d\"(len) : \"rcx\", \"r11\", \"memory\");\n\
    return ret;\n\
}}\n\
static inline __attribute__((noreturn)) void noble_sys_exit(int code) {{\n\
    __asm__ volatile(\"syscall\" : : \"a\"(60L), \"D\"((long)code) : \"rcx\", \"r11\", \"memory\");\n\
    __builtin_unreachable();\n\
}}\n\
static void noble_write_all(int fd, const char* p, uint64_t len) {{\n\
    uint64_t done = 0;\n\
    while (done < len) {{\n\
        long w = noble_sys_write(fd, p + done, len - done);\n\
        if (w == -4L) continue;\n\
        if (w <= 0) break;\n\
        done += (uint64_t)w;\n\
    }}\n\
}}\n\
static int noble_fmt_i64(char* dst, int64_t x) {{\n\
    char rev[24];\n\
    int rlen = 0;\n\
    int out = 0;\n\
    uint64_t u = (x < 0) ? (uint64_t)(-(x + 1)) + 1u : (uint64_t)x;\n\
    if (x < 0) dst[out++] = '-';\n\
    if (u == 0) {{\n\
        rev[rlen++] = '0';\n\
    }} else {{\n\
        while (u > 0) {{\n\
            rev[rlen++] = (char)('0' + (u % 10u));\n\
            u /= 10u;\n\
        }}\n\
    }}\n\
    while (rlen > 0) dst[out++] = rev[--rlen];\n\
    return out;\n\
}}\n\
__attribute__((used)) void noble_rt_start(void) {{\n\
    char* raw = (char*)g_frames;\n\
    const uint64_t cap = 4096u * 8u;\n\
    int64_t total_frames = 0;\n\
    int64_t total_digest = 0;\n\
    for (;;) {{\n\
        uint64_t got = 0;\n\
        while (got < cap) {{\n\
            long r = noble_sys_read(0, raw + got, cap - got);\n\
            if (r == -4L) continue;\n\
            if (r <= 0) break;\n\
            got += (uint64_t)r;\n\
        }}\n\
        int64_t n_frames = (int64_t)(got >> 3);\n\
        if (n_frames > 0) {{\n\
            int64_t d = {call_expr};\n\
            total_digest ^= d;\n\
            total_frames += n_frames;\n\
        }}\n\
        if (got < cap) break;\n\
    }}\n\
    char out[64];\n\
    int p = 0;\n\
    p += noble_fmt_i64(out + p, total_frames);\n\
    out[p++] = ' ';\n\
    p += noble_fmt_i64(out + p, total_digest);\n\
    out[p++] = '\\n';\n\
    noble_write_all(1, out, (uint64_t)p);\n\
    noble_sys_exit(0);\n\
}}\n\
__asm__(\n\
    \".text\\n\"\n\
    \".globl _start\\n\"\n\
    \".type _start, @function\\n\"\n\
    \"_start:\\n\"\n\
    \"  xor %rbp, %rbp\\n\"\n\
    \"  and $-16, %rsp\\n\"\n\
    \"  call noble_rt_start\\n\"\n\
);\n"
    )
}

fn emit_freestanding_argv_c(entry_name: &str, num_inputs: usize) -> String {
    let decl_args: Vec<&str> = vec!["int64_t"; num_inputs];
    let mut parse_lines = String::new();
    let mut call_vars = Vec::new();
    for idx in 0..num_inputs {
        parse_lines.push_str(&format!(
            "    int64_t a{idx} = (argc > {}) ? noble_parse_i64(argv[{}]) : 0;\n",
            idx + 1,
            idx + 1
        ));
        call_vars.push(format!("a{idx}"));
    }
    format!(
        "typedef long int64_t;\n\
typedef unsigned long uint64_t;\n\
extern int64_t {entry_name}({});\n\
static inline long noble_sys_write(int fd, const void* buf, uint64_t len) {{\n\
    long ret;\n\
    __asm__ volatile(\"syscall\" : \"=a\"(ret) : \"a\"(1L), \"D\"((long)fd), \"S\"(buf), \"d\"(len) : \"rcx\", \"r11\", \"memory\");\n\
    return ret;\n\
}}\n\
static inline __attribute__((noreturn)) void noble_sys_exit(int code) {{\n\
    __asm__ volatile(\"syscall\" : : \"a\"(60L), \"D\"((long)code) : \"rcx\", \"r11\", \"memory\");\n\
    __builtin_unreachable();\n\
}}\n\
static int64_t noble_parse_i64(const char* s) {{\n\
    if (!s || !*s) return 0;\n\
    int neg = 0;\n\
    if (*s == '-') {{ neg = 1; ++s; }}\n\
    uint64_t v = 0;\n\
    while (*s >= '0' && *s <= '9') {{\n\
        v = v * 10u + (uint64_t)(*s - '0');\n\
        ++s;\n\
    }}\n\
    return neg ? -(int64_t)v : (int64_t)v;\n\
}}\n\
static void noble_print_i64(int64_t x) {{\n\
    char buf[32];\n\
    int pos = 31;\n\
    buf[pos--] = '\\n';\n\
    uint64_t u = (x < 0) ? (uint64_t)(-(x + 1)) + 1u : (uint64_t)x;\n\
    if (u == 0) {{\n\
        buf[pos--] = '0';\n\
    }} else {{\n\
        while (u > 0) {{\n\
            buf[pos--] = (char)('0' + (u % 10u));\n\
            u /= 10u;\n\
        }}\n\
    }}\n\
    if (x < 0) buf[pos--] = '-';\n\
    noble_sys_write(1, &buf[pos + 1], (uint64_t)(31 - pos));\n\
}}\n\
__attribute__((used)) void noble_rt_start(long argc, char** argv) {{\n\
{parse_lines}    int64_t res = {entry_name}({});\n\
    noble_print_i64(res);\n\
    noble_sys_exit(0);\n\
}}\n\
__asm__(\n\
    \".text\\n\"\n\
    \".globl _start\\n\"\n\
    \".type _start, @function\\n\"\n\
    \"_start:\\n\"\n\
    \"  xor %rbp, %rbp\\n\"\n\
    \"  mov (%rsp), %rdi\\n\"\n\
    \"  lea 8(%rsp), %rsi\\n\"\n\
    \"  and $-16, %rsp\\n\"\n\
    \"  call noble_rt_start\\n\"\n\
);\n",
        decl_args.join(", "),
        call_vars.join(", ")
    )
}

/// End-to-end `.nssa` multi-function module compiler (`noble-gpu-lower build-nssa` — `GPU-HW-33`):
/// compiles `.nssa` with `struct` records, linear `slice` views, cross-function `call`, optional
/// DWARF debug metadata (`--debug-dwarf`), and optional freestanding zero-libc static Linux x86_64
/// streaming ELF (`--no-libc --stream-io`).
pub fn run_build_nssa(args: &BuildNssaArgs) -> Result<serde_json::Value, String> {
    let t0 = Instant::now();
    let llvm21_bin_dir = env_or(
        "NOBLE_LLVM21_BIN_DIR",
        "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin",
    );
    let clang_bin = env_or(
        "NOBLE_CLANG_BIN",
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
    );
    let lld_bin = env_or(
        "NOBLE_LLD_BIN",
        "/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/ld.lld",
    );

    let src = std::fs::read_to_string(&args.nssa_path)
        .map_err(|e| format!("failed reading {}: {e}", args.nssa_path.display()))?;
    let abs_path = args
        .nssa_path
        .canonicalize()
        .unwrap_or_else(|_| args.nssa_path.clone());
    let filename = abs_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("module.nssa");
    let dir = abs_path.parent().and_then(|p| p.to_str()).unwrap_or(".");

    let art = lower_nssa_module_to_llvm(&src, &args.entry_name, filename, dir, args.debug_dwarf)?;
    std::fs::create_dir_all(&args.out_dir).map_err(|e| e.to_string())?;

    let x86_ll = args.out_dir.join(format!("{}.x86_64.ll", args.entry_name));
    let x86_o3_ll = args
        .out_dir
        .join(format!("{}.x86_64.o3.ll", args.entry_name));
    let x86_obj = args.out_dir.join(format!("{}.x86_64.o", args.entry_name));
    let arm_ll = args.out_dir.join(format!("{}.arm64.ll", args.entry_name));
    let arm_o3_ll = args
        .out_dir
        .join(format!("{}.arm64.o3.ll", args.entry_name));
    let arm_obj = args.out_dir.join(format!("{}.arm64.o", args.entry_name));

    std::fs::write(&x86_ll, &art.llvm_x86_64_ir).map_err(|e| e.to_string())?;
    std::fs::write(&arm_ll, &art.llvm_aarch64_darwin_ir).map_err(|e| e.to_string())?;

    let opt_bin = format!("{llvm21_bin_dir}/opt");
    let llc_bin = format!("{llvm21_bin_dir}/llc");

    for (in_ll, o3_ll, obj_p, extra_llc) in [
        (
            &x86_ll,
            &x86_o3_ll,
            &x86_obj,
            vec!["-O3", "-function-sections", "-filetype=obj"],
        ),
        (
            &arm_ll,
            &arm_o3_ll,
            &arm_obj,
            vec![
                "-O3",
                "-mtriple=arm64-apple-darwin",
                "-mcpu=apple-m4",
                "-filetype=obj",
            ],
        ),
    ] {
        let (rc1, _, e1) = run_cmd_capture(
            &opt_bin,
            &[
                "-passes=default<O3>",
                "-S",
                in_ll.to_str().unwrap_or_default(),
                "-o",
                o3_ll.to_str().unwrap_or_default(),
            ],
            None,
        )?;
        if rc1 != 0 {
            return Err(format!("opt -O3 failed on {}: {e1}", in_ll.display()));
        }
        let mut l_args: Vec<&str> = extra_llc;
        l_args.push(o3_ll.to_str().unwrap_or_default());
        l_args.push("-o");
        l_args.push(obj_p.to_str().unwrap_or_default());
        let (rc2, _, e2) = run_cmd_capture(&llc_bin, &l_args, None)?;
        if rc2 != 0 {
            return Err(format!("llc failed on {}: {e2}", o3_ll.display()));
        }
    }

    let x86_bytes = std::fs::read(&x86_obj).map_err(|e| e.to_string())?;
    let arm_bytes = std::fs::read(&arm_obj).map_err(|e| e.to_string())?;

    let mut no_libc_exe_str: Option<String> = None;
    let mut no_libc_exe_bytes: Option<usize> = None;
    let mut no_libc_exe_blake3: Option<String> = None;

    if args.no_libc {
        let entry_sig = art
            .functions
            .iter()
            .find(|f| f.name == args.entry_name)
            .ok_or("entry function missing")?;
        if entry_sig.ret_ty != "i64" {
            return Err("--no-libc standalone ELF entry must return `i64`".into());
        }
        let start_src = if args.stream_io {
            if !(entry_sig.num_buffers == 1 || entry_sig.num_buffers == 2)
                || entry_sig.value_params != vec!["i64".to_string()]
            {
                return Err(format!(
                    "--stream-io expects entry `(buf, [buf,] %n: i64) -> i64`, got num_buffers={} value_params={:?}",
                    entry_sig.num_buffers, entry_sig.value_params
                ));
            }
            emit_freestanding_stream_io_c(&entry_sig.name, entry_sig.num_buffers)
        } else {
            if entry_sig.num_buffers != 0 || entry_sig.value_params.iter().any(|t| t != "i64") {
                return Err(
                    "--no-libc without --stream-io expects `(i64, ...) -> i64` entry".into(),
                );
            }
            emit_freestanding_argv_c(&entry_sig.name, entry_sig.value_params.len())
        };

        let start_c = args.out_dir.join(format!("{}_start.c", args.entry_name));
        let start_obj = args.out_dir.join(format!("{}_start.o", args.entry_name));
        let exe_p = args.out_dir.join(format!("{}_nolibc", args.entry_name));
        std::fs::write(&start_c, start_src).map_err(|e| e.to_string())?;

        let (crc, _, cerr) = run_cmd_capture(
            &clang_bin,
            &[
                "-O3",
                "-ffreestanding",
                "-fno-stack-protector",
                "-fno-builtin",
                "-fno-asynchronous-unwind-tables",
                "-fno-ident",
                "-ffunction-sections",
                "-fdata-sections",
                "-c",
                start_c.to_str().unwrap_or_default(),
                "-o",
                start_obj.to_str().unwrap_or_default(),
            ],
            None,
        )?;
        if crc != 0 {
            return Err(format!("freestanding _start compile failed: {cerr}"));
        }
        let (lrc, _, lerr) = run_cmd_capture(
            &lld_bin,
            &[
                "--gc-sections",
                "--build-id=none",
                "-static",
                "-e",
                "_start",
                start_obj.to_str().unwrap_or_default(),
                x86_obj.to_str().unwrap_or_default(),
                "-o",
                exe_p.to_str().unwrap_or_default(),
            ],
            None,
        )?;
        if lrc != 0 {
            return Err(format!("ld.lld --no-libc static link failed: {lerr}"));
        }
        let bin_bytes = std::fs::read(&exe_p).map_err(|e| e.to_string())?;
        no_libc_exe_bytes = Some(bin_bytes.len());
        no_libc_exe_blake3 = Some(blake3_domain("nssa-nolibc-elf/v1", &bin_bytes));
        no_libc_exe_str = Some(exe_p.display().to_string());
    }

    Ok(serde_json::json!({
        "status": "ok",
        "schema": "noble-build-nssa/v1",
        "source_filename": art.source_filename,
        "entry_name": art.entry_name,
        "structs": art.structs,
        "functions": art.functions,
        "raw_source_blake3": art.raw_source_blake3,
        "debug_dwarf": art.debug_dwarf,
        "dwarf_locations_emitted": art.dwarf_locations_emitted,
        "zero_alloca_verified": art.zero_alloca_verified,
        "affine_cert": art.affine_cert,
        "llvm_audit": art.llvm_audit,
        "x86_64_ll": x86_ll.display().to_string(),
        "x86_64_o3_ll": x86_o3_ll.display().to_string(),
        "x86_64_obj": x86_obj.display().to_string(),
        "x86_64_obj_bytes": x86_bytes.len(),
        "x86_64_obj_blake3": blake3_domain("nssa-elf-obj/v1", &x86_bytes),
        "arm64_macho_obj": arm_obj.display().to_string(),
        "arm64_macho_obj_bytes": arm_bytes.len(),
        "arm64_macho_obj_blake3": blake3_domain("nssa-macho-obj/v1", &arm_bytes),
        "stream_io": args.stream_io,
        "no_libc_exe": no_libc_exe_str,
        "no_libc_exe_bytes": no_libc_exe_bytes,
        "no_libc_exe_blake3": no_libc_exe_blake3,
        "elapsed_ms": t0.elapsed().as_millis() as u64,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_MODULE: &str = r#"
struct FrameHdr {
  magic: i64,
  len: i64,
  flags: i64,
}

fn parse_hdr(%w: i64) -> FrameHdr {
  %magic_raw = i64.shr %w, 48
  %magic = i64.and %magic_raw, 65535
  %len_raw = i64.shr %w, 32
  %len = i64.and %len_raw, 65535
  %flags_raw = i64.shr %w, 16
  %flags = i64.and %flags_raw, 65535
  %hdr = struct.new FrameHdr { magic: %magic, len: %len, flags: %flags }
  ret %hdr
}

fn score_frame(%w: i64) -> i64 {
  %hdr = call parse_hdr(%w)
  %m = struct.get %hdr, magic
  %l = struct.get %hdr, len
  %f = struct.get %hdr, flags
  %is_magic = i64.eq %m, 20034
  %len_ok = i64.lt %l, 4096
  %valid = i64.and %is_magic, %len_ok
  %tag = if %valid {
    %xf = i64.xor %w, %f
    %x = i64.xor %xf, 2654435761
    %h = i64.mul %x, 1099511628211
    yield %h
  } else {
    %err = i64.or %l, 3735879680
    yield %err
  }
  ret %tag
}

fn validate_stream(buf %frames, buf %out_tags, %n: i64) -> i64 {
  %in_s = slice.view %frames, 0, %n
  %out_s = slice.view %out_tags, 0, %n
  %digest = iterate %n (%i, %acc = 0) {
    %w = slice.load %in_s, %i
    %tag = call score_frame(%w)
    slice.store %out_s, %i, %tag
    %acc_next = i64.xor %acc, %tag
    yield %acc_next
  }
  ret %digest
}
"#;

    #[test]
    fn lowers_multifunction_struct_slice_and_dwarf_without_alloca() {
        let art = lower_nssa_module_to_llvm(
            SAMPLE_MODULE,
            "validate_stream",
            "wire_stream.nssa",
            "/tmp/nssa_test",
            true,
        )
        .unwrap();

        assert_eq!(art.structs.len(), 1);
        assert_eq!(art.functions.len(), 3);
        assert!(art.zero_alloca_verified);
        assert!(art.affine_cert.proven_disjoint_buffers);
        assert!(art.llvm_audit.passed);
        assert!(art.dwarf_locations_emitted >= 20);

        let ir = &art.llvm_x86_64_ir;
        assert!(ir.contains("%struct.FrameHdr = type { i64, i64, i64 }"));
        assert!(ir.contains("insertvalue %struct.FrameHdr"));
        assert!(ir.contains("extractvalue %struct.FrameHdr"));
        assert!(ir.contains("call %struct.FrameHdr @parse_hdr("));
        assert!(ir.contains("call i64 @score_frame("));
        assert!(ir.contains("!DICompileUnit("));
        assert!(ir.contains("!DIFile(filename: \"wire_stream.nssa\""));
        assert!(ir.contains("!DISubprogram(name: \"parse_hdr\""));
        assert!(ir.contains("!DISubprogram(name: \"validate_stream\""));
        assert!(ir.contains("!DILocation(line:"));
        assert!(ir.contains("!llvm.dbg.cu"));
        assert!(ir.contains("Dwarf Version"));
        assert!(ir.contains("Debug Info Version"));
        assert!(!ir.contains("= alloca "));
    }

    #[test]
    fn rejects_ssa_redef_unknown_struct_field_and_alias_violation() {
        let bad_redef = r#"
fn bad(%x: i64) -> i64 {
  %x = i64.add %x, 1
  ret %x
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_redef, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_SSA_REDEF")
        );

        let bad_field_get = r#"
struct FrameHdr { magic: i64, len: i64 }
fn bad(%a: i64, %b: i64) -> i64 {
  %h = struct.new FrameHdr { magic: %a, len: %b }
  %x = struct.get %h, nonexistent
  ret %x
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_field_get, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_STRUCT_UNKNOWN_FIELD")
        );

        let bad_field_new = r#"
struct FrameHdr { magic: i64, len: i64 }
fn bad(%a: i64) -> i64 {
  %h = struct.new FrameHdr { magic: %a, bogus: 1 }
  ret 0
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_field_new, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_STRUCT_UNKNOWN_FIELD")
        );

        let bad_missing = r#"
struct FrameHdr { magic: i64, len: i64 }
fn bad(%a: i64) -> i64 {
  %h = struct.new FrameHdr { magic: %a }
  ret 0
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_missing, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_STRUCT_MISSING_FIELD")
        );

        let bad_alias = r#"
fn helper(buf %a, buf %b) -> i64 {
  %x = buf.load %a, 0
  buf.store %b, 0, %x
  ret %x
}
fn caller(buf %b0) -> i64 {
  %r = call helper(%b0, %b0)
  ret %r
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_alias, "caller", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_AFFINE_ALIAS_VIOLATION")
        );
    }
}
