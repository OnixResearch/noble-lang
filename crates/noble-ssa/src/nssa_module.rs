use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::affine_check::{
    audit_lowered_llvm_provenance, AffineProofCertificate, LlvmProvenanceAudit,
};
use crate::ir::{
    blake3_domain, AARCH64_DARWIN_DATALAYOUT, AARCH64_DARWIN_TRIPLE, X86_64_DATALAYOUT,
    X86_64_TRIPLE,
};
use crate::ssa_surface::is_valid_noble_fn_ident;
pub use crate::ssa_surface::{OrderedSsaParam, OrderedSsaParamKind};

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NssaStructSummary {
    pub name: String,
    pub fields: Vec<(String, String)>,
    #[serde(default)]
    pub nominal_unique: bool,
    pub line: u32,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NssaEnumSummary {
    pub name: String,
    pub variants: Vec<(String, Option<String>)>,
    #[serde(default)]
    pub nominal_unique: bool,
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

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct SliceMapInstanceSummary {
    pub caller: String,
    pub callee: String,
    pub callee_merkle_hash: String,
    pub instance_hash: String,
    pub elem_in: String,
    pub elem_out: String,
    pub line: u32,
}

/// Complete lowering artifact for a multi-function `.nssa` module (`nssa-module/v1`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NssaModuleArtifacts {
    pub schema: String,
    pub source_filename: String,
    pub entry_name: String,
    pub structs: Vec<NssaStructSummary>,
    #[serde(default = "crate::serde_default_vec")]
    pub enums: Vec<NssaEnumSummary>,
    pub functions: Vec<NssaFunctionSummary>,
    /// Exact source-order parameter vector per function retained from the parsed AST (`R42-P1-D`).
    #[serde(default = "crate::serde_default_btreemap")]
    pub fn_ordered_params: BTreeMap<String, Vec<OrderedSsaParam>>,
    #[serde(default = "crate::serde_default_vec")]
    pub slice_map_instances: Vec<SliceMapInstanceSummary>,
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

fn clamp_usize_to_u32(v: usize) -> u32 {
    let b = v.min(u32::MAX as usize).to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

fn tokenize_nssa(src: &str) -> Vec<Tok> {
    let mut toks = Vec::with_capacity(src.len().saturating_div(4).max(16));
    for (line_idx, raw_line) in src.lines().enumerate() {
        let line_no = clamp_usize_to_u32(line_idx.saturating_add(1));
        let bytes = raw_line.as_bytes();
        let mut i = 0;
        let mut seen_non_ws = false;
        while i < bytes.len() {
            let b = bytes[i];
            if b.is_ascii_whitespace() {
                i = i.saturating_add(1);
                continue;
            }
            if bytes[i..].starts_with(b"//") {
                break;
            }
            let col = clamp_usize_to_u32(i.saturating_add(1));
            if b == b'"' {
                seen_non_ws = true;
                let start = i;
                i = i.saturating_add(1);
                while i < bytes.len() {
                    let c = bytes[i];
                    if c == b'\\' {
                        i = i.saturating_add(1);
                        if i < bytes.len() {
                            i = i.saturating_add(raw_line[i..].chars().next().map_or(1, char::len_utf8));
                        }
                        continue;
                    }
                    if c == b'"' {
                        i = i.saturating_add(1);
                        break;
                    }
                    i = i.saturating_add(raw_line[i..].chars().next().map_or(1, char::len_utf8));
                }
                toks.push(Tok {
                    text: raw_line[start..i].to_string(),
                    line: line_no,
                    col,
                });
                continue;
            }
            if b == b'#' {
                if !seen_non_ws {
                    break;
                }
                let mut end = i.saturating_add(1);
                while end < bytes.len() {
                    let c = bytes[end];
                    if c.is_ascii_whitespace()
                        || matches!(c, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';')
                    {
                        break;
                    }
                    if bytes[end..].starts_with(b"->")
                        || bytes[end..].starts_with(b"=>")
                        || bytes[end..].starts_with(b"|>")
                        || bytes[end..].starts_with(b"//")
                    {
                        break;
                    }
                    end = end.saturating_add(raw_line[end..].chars().next().map_or(1, char::len_utf8));
                }
                let hex_part = &raw_line[i.saturating_add(1)..end];
                if !hex_part.is_empty() && hex_part.bytes().all(|hb| hb.is_ascii_hexdigit()) {
                    toks.push(Tok {
                        text: raw_line[i..end].to_string(),
                        line: line_no,
                        col,
                    });
                    i = end;
                    continue;
                }
                // Otherwise `#` begins a line comment.
                break;
            }
            seen_non_ws = true;
            if let Some(op) = [
                (b"->".as_slice(), "->"),
                (b"=>".as_slice(), "=>"),
                (b"::".as_slice(), "::"),
                (b"|>".as_slice(), "|>"),
            ]
            .iter()
            .find_map(|(pat, s)| bytes[i..].starts_with(pat).then_some(*s))
            {
                toks.push(Tok {
                    text: op.to_string(),
                    line: line_no,
                    col,
                });
                i = i.saturating_add(2);
                continue;
            }
            if matches!(b, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';') {
                toks.push(Tok {
                    text: (b as char).to_string(),
                    line: line_no,
                    col,
                });
                i = i.saturating_add(1);
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i];
                if c.is_ascii_whitespace()
                    || matches!(
                        c,
                        b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';' | b'"' | b'#'
                    )
                {
                    break;
                }
                if bytes[i..].starts_with(b"->")
                    || bytes[i..].starts_with(b"=>")
                    || bytes[i..].starts_with(b"::")
                    || bytes[i..].starts_with(b"|>")
                    || bytes[i..].starts_with(b"//")
                {
                    break;
                }
                i = i.saturating_add(raw_line[i..].chars().next().map_or(1, char::len_utf8));
            }
            toks.push(Tok {
                text: raw_line[start..i].to_string(),
                line: line_no,
                col,
            });
        }
    }
    toks
}

fn unescape_quoted_str(raw: &str, line: u32) -> Result<String, String> {
    if !(raw.starts_with('"') && raw.ends_with('"') && raw.len() >= 2) {
        return Err(format!(
            "E_PARSE_SYNTAX (line {line}): expected quoted string literal, got `{raw}`"
        ));
    }
    let inner = &raw[1..(raw.len()).saturating_sub(1)];
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => {
                    return Err(format!(
                        "E_PARSE_SYNTAX (line {line}): unterminated escape in string literal"
                    ))
                }
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// AST
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BufKind {
    Word64,
    Byte8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ElemKind {
    I64,
    F64,
    U8,
}

impl ElemKind {
    pub(crate) fn buf_kind(self) -> BufKind {
        match self {
            ElemKind::I64 | ElemKind::F64 => BufKind::Word64,
            ElemKind::U8 => BufKind::Byte8,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum NssaTy {
    I64,
    F64,
    Sum,
    Pair(Box<NssaTy>, Box<NssaTy>),
    Struct(String),
    Enum(String),
}

impl NssaTy {
    pub(crate) fn display_name(&self) -> String {
        match self {
            NssaTy::I64 => "i64".into(),
            NssaTy::F64 => "f64".into(),
            NssaTy::Sum => "sum".into(),
            NssaTy::Pair(a, b) => format!("pair({},{})", a.display_name(), b.display_name()),
            NssaTy::Struct(s) => s.clone(),
            NssaTy::Enum(e) => e.clone(),
        }
    }

    pub(crate) fn llvm_ty(&self) -> Result<String, String> {
        match self {
            NssaTy::I64 => Ok("i64".into()),
            NssaTy::F64 => Ok("double".into()),
            NssaTy::Struct(name) => {
                if !is_valid_noble_type_name(name) {
                    return Err(format!(
                        "E_INVALID_TYPE_NAME: invalid struct name `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$ and not be a reserved scalar type)"
                    ));
                }
                Ok(format!("%struct.{name}"))
            }
            NssaTy::Enum(name) => {
                if !is_valid_noble_type_name(name) {
                    return Err(format!(
                        "E_INVALID_TYPE_NAME: invalid enum name `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$ and not be a reserved scalar type)"
                    ));
                }
                Ok(format!("%enum.{name}"))
            }
            other => Err(format!(
                "E_TYPE_MISMATCH: type `{}` cannot be passed directly in LLVM ABI",
                other.display_name()
            )),
        }
    }
}

fn is_valid_noble_type_name(name: &str) -> bool {
    is_valid_noble_fn_ident(name) && name != "i64" && name != "f64"
}

#[derive(Clone, Debug)]
pub(crate) struct StructDef {
    pub(crate) name: String,
    pub(crate) fields: Vec<(String, NssaTy)>,
    pub(crate) nominal_salt: Option<String>,
    pub(crate) line: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct EnumVariantDef {
    pub(crate) name: String,
    pub(crate) tag: i64,
    pub(crate) payload_ty: Option<NssaTy>,
}

#[derive(Clone, Debug)]
pub(crate) struct EnumDef {
    pub(crate) name: String,
    pub(crate) variants: Vec<EnumVariantDef>,
    pub(crate) nominal_salt: Option<String>,
    pub(crate) line: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct MatchArm {
    pub(crate) loc: Loc,
    pub(crate) enum_name: String,
    pub(crate) variant: String,
    pub(crate) bind_var: Option<String>,
    pub(crate) body: Vec<SpannedStmt>,
    pub(crate) yield_op: Operand,
}

#[derive(Clone, Debug)]
pub(crate) enum Operand {
    Var(String),
    Int(i64),
    Float(f64),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Loc {
    pub(crate) line: u32,
    pub(crate) col: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct SpannedStmt {
    pub(crate) loc: Loc,
    pub(crate) kind: StmtKind,
}

#[derive(Clone, Debug)]
pub(crate) enum StmtKind {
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
    EnumNew {
        dst: String,
        enum_name: String,
        variant: String,
        payload: Option<Operand>,
    },
    Match {
        dst: String,
        scrutinee: String,
        arms: Vec<MatchArm>,
    },
    SliceView {
        dst: String,
        source: String,
        offset: Operand,
        len: Operand,
        buf_kind: BufKind,
    },
    SliceLoad {
        dst: String,
        slice: String,
        idx: Operand,
        elem: ElemKind,
    },
    SliceStore {
        slice: String,
        idx: Operand,
        val: Operand,
        elem: ElemKind,
    },
    SliceLen {
        dst: String,
        slice: String,
        buf_kind: BufKind,
    },
    SliceMap {
        dst: Option<String>,
        callee: String,
        in_slice: String,
        out_slice: String,
    },
    BufLoad {
        dst: String,
        buf: String,
        idx: Operand,
        elem: ElemKind,
    },
    BufStore {
        buf: String,
        idx: Operand,
        val: Operand,
        elem: ElemKind,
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
pub(crate) struct FnDef {
    pub(crate) name: String,
    pub(crate) line: u32,
    pub(crate) ordered_params: Vec<OrderedSsaParam>,
    pub(crate) buf_params: Vec<(String, BufKind)>,
    pub(crate) value_params: Vec<(String, NssaTy)>,
    pub(crate) ret_ty: NssaTy,
    pub(crate) stmts: Vec<SpannedStmt>,
}

#[derive(Clone, Debug)]
pub(crate) struct NssaModule {
    pub(crate) structs: Vec<StructDef>,
    pub(crate) struct_map: BTreeMap<String, StructDef>,
    pub(crate) enums: Vec<EnumDef>,
    pub(crate) enum_map: BTreeMap<String, EnumDef>,
    pub(crate) functions: Vec<FnDef>,
}

// ---------------------------------------------------------------------------
// Parser
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockKind {
    TopLevelFn,
    YieldingBranch,
    VoidLoopBody,
}

struct Parser<'a> {
    toks: &'a [Tok],
    pos: usize,
    all_defined_vars: BTreeSet<String>,
    known_structs: BTreeSet<String>,
    known_enums: BTreeSet<String>,
    pipe_tmp_counter: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(|t| t.text.as_str())
    }

    fn peek_at(&self, offset: usize) -> Option<&str> {
        self.toks.get(self.pos.saturating_add(offset)).map(|t| t.text.as_str())
    }

    fn fresh_pipe_var(&mut self) -> String {
        loop {
            let name = format!("%__pipe_{}", self.pipe_tmp_counter);
            self.pipe_tmp_counter = self.pipe_tmp_counter.saturating_add(1);
            if self.all_defined_vars.insert(name.clone()) {
                return name;
            }
        }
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
        self.pos = self.pos.saturating_add(1);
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
            self.pos = self.pos.saturating_add(1);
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
                } else if self.known_enums.contains(other) {
                    Ok(NssaTy::Enum(other.to_string()))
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

    fn parse_struct_def(
        &mut self,
        is_unique: bool,
        explicit_salt: Option<String>,
    ) -> Result<StructDef, String> {
        let kw = self.expect("struct")?;
        let name_tok = self.next_tok()?;
        let name = name_tok.text;
        if !is_valid_noble_type_name(&name) {
            return Err(format!(
                "E_INVALID_TYPE_NAME (line {}): invalid struct name `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$ and not be a reserved scalar type)",
                name_tok.line
            ));
        }
        if self.known_enums.contains(&name) || !self.known_structs.insert(name.clone()) {
            return Err(format!(
                "E_STRUCT_REDEF (line {}): struct `{name}` already defined",
                name_tok.line
            ));
        }
        self.expect("{")?;
        let mut fields = Vec::with_capacity(8);
        let mut seen_fields = BTreeSet::new();
        while self.peek() != Some("}") {
            let fname_tok = self.next_tok()?;
            if !is_valid_noble_fn_ident(&fname_tok.text) {
                return Err(format!(
                    "E_INVALID_TYPE_NAME (line {}): invalid field name `{}` in struct `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$)",
                    fname_tok.line, fname_tok.text
                ));
            }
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
        let nominal_salt = if is_unique {
            Some(explicit_salt.unwrap_or_else(|| name.clone()))
        } else {
            None
        };
        Ok(StructDef {
            name,
            fields,
            nominal_salt,
            line: kw.line,
        })
    }

    fn parse_enum_def(
        &mut self,
        is_unique: bool,
        explicit_salt: Option<String>,
    ) -> Result<EnumDef, String> {
        let kw = self.expect("enum")?;
        let name_tok = self.next_tok()?;
        let name = name_tok.text;
        if !is_valid_noble_type_name(&name) {
            return Err(format!(
                "E_INVALID_TYPE_NAME (line {}): invalid enum name `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$ and not be a reserved scalar type)",
                name_tok.line
            ));
        }
        if self.known_structs.contains(&name) || !self.known_enums.insert(name.clone()) {
            return Err(format!(
                "E_ENUM_REDEF (line {}): enum `{name}` already defined",
                name_tok.line
            ));
        }
        self.expect("{")?;
        let mut variants = Vec::with_capacity(8);
        let mut seen_variants = BTreeSet::new();
        while self.peek() != Some("}") {
            let vtok = self.next_tok()?;
            if !is_valid_noble_fn_ident(&vtok.text) {
                return Err(format!(
                    "E_INVALID_TYPE_NAME (line {}): invalid variant name `{}` in enum `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$)",
                    vtok.line, vtok.text
                ));
            }
            if !seen_variants.insert(vtok.text.clone()) {
                return Err(format!(
                    "E_ENUM_DUP_VARIANT (line {}): duplicate variant `{}` in enum `{name}`",
                    vtok.line, vtok.text
                ));
            }
            let payload_ty = if self.peek() == Some("(") {
                self.next()?;
                if self.peek() == Some(")") {
                    self.next()?;
                    None
                } else {
                    let pty = self.parse_ty()?;
                    if pty != NssaTy::I64 {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): enum variant `{name}::{}` payload must be `i64`, got `{}`",
                            vtok.line,
                            vtok.text,
                            pty.display_name()
                        ));
                    }
                    self.expect(")")?;
                    Some(pty)
                }
            } else {
                None
            };
            let tag = variants.len() as i64;
            variants.push(EnumVariantDef {
                name: vtok.text,
                tag,
                payload_ty,
            });
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect("}")?;
        if variants.is_empty() {
            return Err(format!(
                "E_ENUM_EMPTY (line {}): enum `{name}` must have at least one variant",
                kw.line
            ));
        }
        let nominal_salt = if is_unique {
            Some(explicit_salt.unwrap_or_else(|| name.clone()))
        } else {
            None
        };
        Ok(EnumDef {
            name,
            variants,
            nominal_salt,
            line: kw.line,
        })
    }

    fn parse_fn_def(&mut self) -> Result<FnDef, String> {
        self.all_defined_vars.clear();
        self.pipe_tmp_counter = 0;
        let kw = self.expect("fn")?;
        let name_tok = self.next_tok()?;
        let name = name_tok.text;
        if !is_valid_noble_fn_ident(&name) {
            return Err(format!(
                "E_INVALID_FN_NAME (line {}): invalid function name `{name}` (must match ^[A-Za-z_][A-Za-z0-9_]*$)",
                name_tok.line
            ));
        }
        self.expect("(")?;
        let mut ordered_params = Vec::with_capacity(8);
        let mut buf_params = Vec::with_capacity(8);
        let mut value_params = Vec::with_capacity(8);
        let mut seen_non_buf = false;
        while self.peek() != Some(")") {
            if self.peek() == Some("buf") || self.peek() == Some("buf.u8") {
                if seen_non_buf {
                    let loc = self.peek_loc();
                    return Err(format!(
                        "E_ABI_INTERLEAVED_PARAMS (line {}): buffer parameter in function `{name}` must precede all scalar/value parameters",
                        loc.line
                    ));
                }
                let kind = if self.next()? == "buf.u8" {
                    BufKind::Byte8
                } else {
                    BufKind::Word64
                };
                let btok = self.next_tok()?;
                self.define_var(&btok.text, btok.line)?;
                let ordered_kind = match kind {
                    BufKind::Word64 => OrderedSsaParamKind::BufWord64,
                    BufKind::Byte8 => OrderedSsaParamKind::BufU8,
                };
                ordered_params.push(OrderedSsaParam {
                    name: btok.text.clone(),
                    kind: ordered_kind,
                });
                buf_params.push((btok.text, kind));
            } else {
                seen_non_buf = true;
                let ptok = self.next_tok()?;
                self.define_var(&ptok.text, ptok.line)?;
                self.expect(":")?;
                let ty = self.parse_ty()?;
                let ordered_kind = match &ty {
                    NssaTy::I64 => OrderedSsaParamKind::I64,
                    NssaTy::F64 => OrderedSsaParamKind::F64,
                    NssaTy::Sum | NssaTy::Pair(_, _) | NssaTy::Struct(_) | NssaTy::Enum(_) => {
                        OrderedSsaParamKind::Other(format!("{ty:?}"))
                    }
                };
                ordered_params.push(OrderedSsaParam {
                    name: ptok.text.clone(),
                    kind: ordered_kind,
                });
                value_params.push((ptok.text, ty));
            }
            if self.peek() == Some(",") {
                self.next()?;
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let ret_ty = self.parse_ty()?;
        let (stmts, _) = self.parse_block(BlockKind::TopLevelFn)?;
        Ok(FnDef {
            name,
            line: kw.line,
            ordered_params,
            buf_params,
            value_params,
            ret_ty,
            stmts,
        })
    }

    fn parse_block(
        &mut self,
        block_kind: BlockKind,
    ) -> Result<(Vec<SpannedStmt>, Option<Operand>), String> {
        self.expect("{")?;
        let mut stmts = Vec::with_capacity(16);
        let mut yielded = None;
        let mut seen_ret = false;
        loop {
            self.skip_semis();
            let loc = self.peek_loc();
            match self.peek() {
                Some("}") => {
                    if block_kind == BlockKind::TopLevelFn && !seen_ret {
                        return Err(format!(
                            "E_MISSING_RET (line {}): top-level function body must end with `ret`",
                            loc.line
                        ));
                    }
                    self.next()?;
                    break;
                }
                Some("yield") => {
                    if block_kind != BlockKind::YieldingBranch {
                        return Err(format!(
                            "E_UNEXPECTED_YIELD (line {}): `yield` is only permitted at the end of a yielding branch or accumulator loop body",
                            loc.line
                        ));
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
                            let trail_loc = self.peek_loc();
                            return Err(format!(
                                "E_UNREACHABLE_AFTER_YIELD (line {}): unexpected token `{tok}` after `yield` (expected `}}`)",
                                trail_loc.line
                            ));
                        }
                        None => {
                            return Err(format!(
                                "E_UNREACHABLE_AFTER_YIELD (line {}): unexpected EOF after `yield` (expected `}}`)",
                                loc.line
                            ));
                        }
                    }
                }
                Some("ret") => {
                    if block_kind != BlockKind::TopLevelFn {
                        return Err(format!(
                            "E_NESTED_RET_FORBIDDEN (line {}): `ret` is only permitted as the final statement of a top-level function body",
                            loc.line
                        ));
                    }
                    self.next()?;
                    let op = self.parse_operand()?;
                    stmts.push(SpannedStmt {
                        loc,
                        kind: StmtKind::Ret(op),
                    });
                    seen_ret = true;
                    self.skip_semis();
                    match self.peek() {
                        Some("}") => {
                            self.next()?;
                            break;
                        }
                        Some(tok) => {
                            let trail_loc = self.peek_loc();
                            return Err(format!(
                                "E_UNREACHABLE_AFTER_RET (line {}): unexpected token `{tok}` after `ret` (expected `}}`)",
                                trail_loc.line
                            ));
                        }
                        None => {
                            return Err(format!(
                                "E_UNREACHABLE_AFTER_RET (line {}): unexpected EOF after `ret` (expected `}}`)",
                                loc.line
                            ));
                        }
                    }
                }
                Some("buf.store") | Some("fbuf.store") | Some("buf.store.u8") => {
                    let elem = match self.next()?.as_str() {
                        "fbuf.store" => ElemKind::F64,
                        "buf.store.u8" => ElemKind::U8,
                        _ => ElemKind::I64,
                    };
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
                            elem,
                        },
                    });
                }
                Some("slice.store") | Some("fslice.store") | Some("slice.store.u8") => {
                    let elem = match self.next()?.as_str() {
                        "fslice.store" => ElemKind::F64,
                        "slice.store.u8" => ElemKind::U8,
                        _ => ElemKind::I64,
                    };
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
                            elem,
                        },
                    });
                }
                Some("slice.map") => {
                    self.next()?;
                    let callee = self.next()?;
                    self.expect(",")?;
                    let in_slice = self.next()?;
                    self.expect(",")?;
                    let out_slice = self.next()?;
                    stmts.push(SpannedStmt {
                        loc,
                        kind: StmtKind::SliceMap {
                            dst: None,
                            callee,
                            in_slice,
                            out_slice,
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
                            let mut args = Vec::with_capacity(8);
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
                            let mut field_inits = Vec::with_capacity(8);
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
                        Some("enum.new") => {
                            self.next()?;
                            let enum_name = self.next()?;
                            self.expect("::")?;
                            let variant = self.next()?;
                            let payload = if self.peek() == Some("(") {
                                self.next()?;
                                if self.peek() == Some(")") {
                                    self.next()?;
                                    None
                                } else {
                                    let p = self.parse_operand()?;
                                    self.expect(")")?;
                                    Some(p)
                                }
                            } else {
                                None
                            };
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::EnumNew {
                                    dst,
                                    enum_name,
                                    variant,
                                    payload,
                                },
                            });
                        }
                        Some("match") => {
                            self.next()?;
                            let scrutinee = self.next()?;
                            self.expect("{")?;
                            let mut arms = Vec::with_capacity(8);
                            let outer_vars = self.all_defined_vars.clone();
                            loop {
                                self.skip_semis();
                                while self.peek() == Some(",") {
                                    self.next()?;
                                    self.skip_semis();
                                }
                                if self.peek() == Some("}") {
                                    self.next()?;
                                    break;
                                }
                                let arm_loc = self.peek_loc();
                                let enum_name = self.next()?;
                                self.expect("::")?;
                                let variant = self.next()?;
                                self.all_defined_vars = outer_vars.clone();
                                let bind_var = if self.peek() == Some("(") {
                                    self.next()?;
                                    if self.peek() == Some(")") {
                                        self.next()?;
                                        None
                                    } else {
                                        let vtok = self.next_tok()?;
                                        self.define_var(&vtok.text, vtok.line)?;
                                        self.expect(")")?;
                                        Some(vtok.text)
                                    }
                                } else {
                                    None
                                };
                                self.expect("=>")?;
                                let (body, y) = self.parse_block(BlockKind::YieldingBranch)?;
                                arms.push(MatchArm {
                                    loc: arm_loc,
                                    enum_name,
                                    variant,
                                    bind_var,
                                    body,
                                    yield_op: y
                                        .ok_or("E_PARSE_YIELD: missing yield in match arm")?,
                                });
                            }
                            self.all_defined_vars = outer_vars;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::Match {
                                    dst,
                                    scrutinee,
                                    arms,
                                },
                            });
                        }
                        Some("slice.view") | Some("slice.view.u8") => {
                            let buf_kind = if self.next()? == "slice.view.u8" {
                                BufKind::Byte8
                            } else {
                                BufKind::Word64
                            };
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
                                    buf_kind,
                                },
                            });
                        }
                        Some("slice.load") | Some("fslice.load") | Some("slice.load.u8") => {
                            let elem = match self.next()?.as_str() {
                                "fslice.load" => ElemKind::F64,
                                "slice.load.u8" => ElemKind::U8,
                                _ => ElemKind::I64,
                            };
                            let slice = self.next()?;
                            self.expect(",")?;
                            let idx = self.parse_operand()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::SliceLoad {
                                    dst,
                                    slice,
                                    idx,
                                    elem,
                                },
                            });
                        }
                        Some("slice.len") | Some("slice.len.u8") => {
                            let buf_kind = if self.next()? == "slice.len.u8" {
                                BufKind::Byte8
                            } else {
                                BufKind::Word64
                            };
                            let slice = self.next()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::SliceLen {
                                    dst,
                                    slice,
                                    buf_kind,
                                },
                            });
                        }
                        Some("buf.load") | Some("fbuf.load") | Some("buf.load.u8") => {
                            let elem = match self.next()?.as_str() {
                                "fbuf.load" => ElemKind::F64,
                                "buf.load.u8" => ElemKind::U8,
                                _ => ElemKind::I64,
                            };
                            let buf = self.next()?;
                            self.expect(",")?;
                            let idx = self.parse_operand()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::BufLoad {
                                    dst,
                                    buf,
                                    idx,
                                    elem,
                                },
                            });
                        }
                        Some("if") => {
                            self.next()?;
                            let cond = self.parse_operand()?;
                            let outer_vars = self.all_defined_vars.clone();
                            let (then_body, ty) = self.parse_block(BlockKind::YieldingBranch)?;
                            self.expect("else")?;
                            self.all_defined_vars = outer_vars.clone();
                            let (else_body, ey) = self.parse_block(BlockKind::YieldingBranch)?;
                            self.all_defined_vars = outer_vars;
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
                            let (inl_body, iy) = self.parse_block(BlockKind::YieldingBranch)?;
                            self.skip_semis();
                            self.expect("inr")?;
                            self.expect("(")?;
                            let rtok = self.next_tok()?;
                            self.define_var(&rtok.text, rtok.line)?;
                            self.expect(")")?;
                            self.expect("=>")?;
                            let (inr_body, ry) = self.parse_block(BlockKind::YieldingBranch)?;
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
                        Some("slice.map") => {
                            self.next()?;
                            let callee = self.next()?;
                            self.expect(",")?;
                            let in_slice = self.next()?;
                            self.expect(",")?;
                            let out_slice = self.next()?;
                            stmts.push(SpannedStmt {
                                loc,
                                kind: StmtKind::SliceMap {
                                    dst: Some(dst),
                                    callee,
                                    in_slice,
                                    out_slice,
                                },
                            });
                        }
                        Some("iterate") => {
                            let kind = self.parse_iterate(Some(dst))?;
                            stmts.push(SpannedStmt { loc, kind });
                        }
                        Some(_) if self.peek_at(1) == Some("|>") => {
                            // Pipe sugar `|>` desugars STRICTLY into ordinary SSA `call` statements
                            // with ZERO implicit copies!
                            let mut cur_op = self.parse_operand()?;
                            let mut stages: Vec<(Loc, String, Vec<Operand>)> = Vec::with_capacity(8);
                            while self.peek() == Some("|>") {
                                let stage_loc = self.peek_loc();
                                self.next()?;
                                let callee_tok = self.next_tok()?;
                                if callee_tok.text.starts_with('%') {
                                    return Err(format!(
                                        "E_PARSE_SYNTAX (line {}): pipe stage callee `{}` cannot be an SSA value",
                                        callee_tok.line, callee_tok.text
                                    ));
                                }
                                let mut extra_args = Vec::with_capacity(4);
                                if self.peek() == Some("(") {
                                    self.next()?;
                                    while self.peek() != Some(")") {
                                        extra_args.push(self.parse_operand()?);
                                        if self.peek() == Some(",") {
                                            self.next()?;
                                        }
                                    }
                                    self.expect(")")?;
                                }
                                stages.push((stage_loc, callee_tok.text, extra_args));
                            }
                            let stage_count = stages.len();
                            for (idx, (stage_loc, callee, extra_args)) in
                                stages.into_iter().enumerate()
                            {
                                let stage_dst = if idx.saturating_add(1) == stage_count {
                                    dst.clone()
                                } else {
                                    self.fresh_pipe_var()
                                };
                                let mut args = Vec::with_capacity(usize::saturating_add(1, extra_args.len()));
                                args.push(cur_op);
                                args.extend(extra_args);
                                stmts.push(SpannedStmt {
                                    loc: stage_loc,
                                    kind: StmtKind::Call {
                                        dst: stage_dst.clone(),
                                        callee,
                                        args,
                                    },
                                });
                                cur_op = Operand::Var(stage_dst);
                            }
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
        if block_kind == BlockKind::YieldingBranch && yielded.is_none() {
            return Err("E_PARSE_YIELD: expected `yield <val>` at end of branch block".into());
        }
        if block_kind == BlockKind::TopLevelFn && !seen_ret {
            return Err(format!(
                "E_MISSING_RET (line {}): top-level function body must end with `ret`",
                self.peek_loc().line
            ));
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
        let block_kind = if acc_init.is_some() {
            BlockKind::YieldingBranch
        } else {
            BlockKind::VoidLoopBody
        };
        let (body, acc_yield) = self.parse_block(block_kind)?;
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
        let mut structs = Vec::with_capacity(8);
        let mut enums = Vec::with_capacity(8);
        let mut functions = Vec::with_capacity(8);
        let mut seen_fns = BTreeSet::new();
        loop {
            self.skip_semis();
            match self.peek() {
                None => break,
                Some("unique") => {
                    self.next()?;
                    let explicit_salt = if let Some(tok) = self.peek() {
                        if tok.starts_with('"') {
                            let st = self.next_tok()?;
                            Some(unescape_quoted_str(&st.text, st.line)?)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    match self.peek() {
                        Some("struct") => {
                            let sdef = self.parse_struct_def(true, explicit_salt)?;
                            structs.push(sdef);
                        }
                        Some("enum") => {
                            let edef = self.parse_enum_def(true, explicit_salt)?;
                            enums.push(edef);
                        }
                        other => {
                            let loc = self.peek_loc();
                            return Err(format!(
                                "E_PARSE_TOPLEVEL (line {}): expected `struct` or `enum` after `unique`, got `{other:?}`",
                                loc.line
                            ));
                        }
                    }
                }
                Some("struct") => {
                    let sdef = self.parse_struct_def(false, None)?;
                    structs.push(sdef);
                }
                Some("enum") => {
                    let edef = self.parse_enum_def(false, None)?;
                    enums.push(edef);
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
                        "E_PARSE_TOPLEVEL (line {}): expected `struct`, `enum`, `unique`, or `fn`, got `{other}`",
                        loc.line
                    ));
                }
            }
        }
        let struct_map: BTreeMap<String, StructDef> =
            structs.iter().map(|s| (s.name.clone(), s.clone())).collect();
        let enum_map: BTreeMap<String, EnumDef> =
            enums.iter().map(|e| (e.name.clone(), e.clone())).collect();
        Ok(NssaModule {
            structs,
            struct_map,
            enums,
            enum_map,
            functions,
        })
    }
}

pub(crate) fn parse_nssa_module(src: &str) -> Result<NssaModule, String> {
    let toks = tokenize_nssa(src);
    let mut parser = Parser {
        toks: &toks,
        pos: 0,
        all_defined_vars: BTreeSet::new(),
        known_structs: BTreeSet::new(),
        known_enums: BTreeSet::new(),
        pipe_tmp_counter: 0,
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
        self.next_id = self.next_id.saturating_add(1);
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
        self.next_id = self.next_id.saturating_add(1);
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
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    let mut out = String::with_capacity(s.len());
    for &byte in s.as_bytes() {
        if (0x20..=0x7E).contains(&byte) && byte != b'"' && byte != b'\\' {
            out.push(byte as char);
        } else {
            out.push('\\');
            out.push(HEX[(byte >> 4) as usize] as char);
            out.push(HEX[(byte & 0x0f) as usize] as char);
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
    Enum {
        name: String,
        reg: String,
    },
    Slice {
        buf_root: usize,
        base_ptr: String,
        off: String,
        len: String,
        buf_kind: BufKind,
    },
    Buf {
        buf_root: usize,
        ptr: String,
        buf_kind: BufKind,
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
            SsaVal::Enum { name, .. } => Ok(NssaTy::Enum(name.clone())),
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
            SsaVal::Enum { name, reg } => Ok((format!("%enum.{name}"), reg.clone())),
            other => Err(format!(
                "E_TYPE_MISMATCH: value `{other:?}` has no direct LLVM scalar/struct/enum ABI representation"
            )),
        }
    }
}

#[derive(Clone, Debug)]
struct FnSig {
    buf_kinds: Vec<BufKind>,
    value_params: Vec<NssaTy>,
    ret_ty: NssaTy,
}

struct FnEmitter<'a> {
    structs: &'a BTreeMap<String, StructDef>,
    enums: &'a BTreeMap<String, EnumDef>,
    fn_sigs: &'a BTreeMap<String, FnSig>,
    fn_defs: &'a BTreeMap<String, &'a FnDef>,
    type_hashes: &'a BTreeMap<String, String>,
    fn_merkle_hashes: &'a BTreeMap<String, String>,
    cur_fn_name: String,
    inlining_stack: Vec<String>,
    slice_map_instances: Vec<SliceMapInstanceSummary>,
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

struct FnEmitCtx<'a> {
    structs: &'a BTreeMap<String, StructDef>,
    enums: &'a BTreeMap<String, EnumDef>,
    fn_sigs: &'a BTreeMap<String, FnSig>,
    fn_defs: &'a BTreeMap<String, &'a FnDef>,
    type_hashes: &'a BTreeMap<String, String>,
    fn_merkle_hashes: &'a BTreeMap<String, String>,
}

impl<'a> FnEmitter<'a> {
    fn new(
        ctx: FnEmitCtx<'a>,
        cur_fn_name: String,
        md: &'a mut MetadataPool,
        scope_id: Option<usize>,
    ) -> Self {
        let FnEmitCtx {
            structs,
            enums,
            fn_sigs,
            fn_defs,
            type_hashes,
            fn_merkle_hashes,
        } = ctx;
        Self {
            structs,
            enums,
            fn_sigs,
            fn_defs,
            type_hashes,
            fn_merkle_hashes,
            cur_fn_name,
            inlining_stack: Vec::new(),
            slice_map_instances: Vec::new(),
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

    fn resolve_callee(&self, callee: &str, loc: Loc) -> Result<String, String> {
        if let Some(hex_raw) = callee.strip_prefix('#') {
            let hex = hex_raw.to_ascii_lowercase();
            if hex.len() < 8 || hex.len() > 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(format!(
                    "E_HASH_PREFIX_TOO_SHORT (line {}): Merkle hash callee `{callee}` must have 8..=64 hex characters",
                    loc.line
                ));
            }
            let matches: Vec<(&String, &String)> = self
                .fn_merkle_hashes
                .iter()
                .filter(|(_, h)| h.starts_with(&hex))
                .collect();
            let distinct_hashes: BTreeSet<&str> = matches.iter().map(|(_, h)| h.as_str()).collect();
            match distinct_hashes.len() {
                0 => Err(format!(
                    "E_HASH_UNRESOLVED (line {}): no function in module matches Merkle hash `{callee}`",
                    loc.line
                )),
                1 => Ok(matches[0].0.clone()),
                _ => {
                    let names: Vec<&str> = matches.iter().map(|(n, _)| n.as_str()).collect();
                    Err(format!(
                        "E_HASH_AMBIGUOUS (line {}): Merkle hash prefix `{callee}` matches multiple distinct functions: {names:?}",
                        loc.line
                    ))
                }
            }
        } else {
            if !self.fn_sigs.contains_key(callee) {
                return Err(format!(
                    "E_UNKNOWN_FN (line {}): undefined callee `{callee}`",
                    loc.line
                ));
            }
            Ok(callee.to_string())
        }
    }

    fn types_structurally_equal(&self, a: &NssaTy, b: &NssaTy) -> bool {
        if a == b {
            return true;
        }
        match (a, b) {
            (NssaTy::Struct(sa), NssaTy::Struct(sb)) => {
                matches!(
                    (self.type_hashes.get(sa), self.type_hashes.get(sb)),
                    (Some(ha), Some(hb)) if ha == hb
                )
            }
            (NssaTy::Enum(ea), NssaTy::Enum(eb)) => {
                matches!(
                    (self.type_hashes.get(ea), self.type_hashes.get(eb)),
                    (Some(ha), Some(hb)) if ha == hb
                )
            }
            _ => false,
        }
    }

    fn coerce_value(
        &mut self,
        val: SsaVal,
        exp_ty: &NssaTy,
        loc: Loc,
        ctx: &str,
    ) -> Result<SsaVal, String> {
        let got_ty = val.value_ty()?;
        if &got_ty == exp_ty {
            return Ok(val);
        }
        if !self.types_structurally_equal(&got_ty, exp_ty) {
            return Err(format!(
                "E_TYPE_MISMATCH (line {}): {ctx} expects {}, got {}",
                loc.line,
                exp_ty.display_name(),
                got_ty.display_name()
            ));
        }
        match (val, exp_ty) {
            (
                SsaVal::Struct {
                    name: src_name,
                    reg: src_reg,
                },
                NssaTy::Struct(dst_name),
            ) => {
                let src_def = self
                    .structs
                    .get(&src_name)
                    .ok_or_else(|| format!("E_STRUCT_UNKNOWN: `{src_name}`"))?
                    .clone();
                let dst_def = self
                    .structs
                    .get(dst_name)
                    .ok_or_else(|| format!("E_STRUCT_UNKNOWN: `{dst_name}`"))?
                    .clone();
                let mut cur_reg = "poison".to_string();
                for (idx, ((_, src_fty), (_, dst_fty))) in
                    src_def.fields.iter().zip(dst_def.fields.iter()).enumerate()
                {
                    let ext = self.fresh("coext_");
                    self.emit_inst(
                        &format!("{ext} = extractvalue %struct.{src_name} {src_reg}, {idx}"),
                        loc,
                    );
                    let fval = match src_fty {
                        NssaTy::I64 => SsaVal::I64(ext),
                        NssaTy::F64 => SsaVal::F64(ext),
                        NssaTy::Struct(sn) => SsaVal::Struct {
                            name: sn.clone(),
                            reg: ext,
                        },
                        NssaTy::Enum(en) => SsaVal::Enum {
                            name: en.clone(),
                            reg: ext,
                        },
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: unsupported struct coercion field `{}`",
                                other.display_name()
                            ))
                        }
                    };
                    let coerced = self.coerce_value(fval, dst_fty, loc, ctx)?;
                    let (lt, freg) = coerced.llvm_reg_and_ty()?;
                    let next_reg = self.fresh("coins_");
                    self.emit_inst(
                        &format!(
                            "{next_reg} = insertvalue %struct.{dst_name} {cur_reg}, {lt} {freg}, {idx}"
                        ),
                        loc,
                    );
                    cur_reg = next_reg;
                }
                Ok(SsaVal::Struct {
                    name: dst_name.clone(),
                    reg: cur_reg,
                })
            }
            (
                SsaVal::Enum {
                    name: src_name,
                    reg: src_reg,
                },
                NssaTy::Enum(dst_name),
            ) => {
                let tag = self.fresh("coetag_");
                let pay = self.fresh("coepay_");
                let r0 = self.fresh("coe0_");
                let r1 = self.fresh("coe1_");
                self.emit_inst(
                    &format!("{tag} = extractvalue %enum.{src_name} {src_reg}, 0"),
                    loc,
                );
                self.emit_inst(
                    &format!("{pay} = extractvalue %enum.{src_name} {src_reg}, 1"),
                    loc,
                );
                self.emit_inst(
                    &format!("{r0} = insertvalue %enum.{dst_name} poison, i64 {tag}, 0"),
                    loc,
                );
                self.emit_inst(
                    &format!("{r1} = insertvalue %enum.{dst_name} {r0}, i64 {pay}, 1"),
                    loc,
                );
                Ok(SsaVal::Enum {
                    name: dst_name.clone(),
                    reg: r1,
                })
            }
            _ => Err(format!(
                "E_TYPE_MISMATCH (line {}): {ctx} expects {}, got {}",
                loc.line,
                exp_ty.display_name(),
                got_ty.display_name()
            )),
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

    fn emit_inst(&mut self, line: &str, loc: Loc) {
        self.body.push_str("  ");
        self.body.push_str(line);
        if let Some(dbg_id) = self.md.intern_loc(self.scope_id, loc) {
            self.body.push_str(&format!(", !dbg !{dbg_id}"));
            self.dwarf_locs_emitted = self.dwarf_locs_emitted.saturating_add(1);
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

    fn merge_vals(&mut self, incoming: Vec<(SsaVal, String)>) -> Result<SsaVal, String> {
        if incoming.is_empty() {
            return Err("E_EMPTY_MERGE: cannot merge zero branches".into());
        }
        if incoming.len() == 1 {
            return incoming
                .into_iter()
                .next()
                .map(|(v, _)| v)
                .ok_or_else(|| "E_EMPTY_MERGE: cannot merge zero branches".to_string());
        }
        match &incoming[0].0 {
            SsaVal::I64(_) => {
                let mut pairs = Vec::with_capacity(incoming.len());
                for (val, blk) in incoming {
                    match val {
                        SsaVal::I64(r) => pairs.push(format!("[ {r}, %{blk} ]")),
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: branch yield type mismatch: expected i64, got {other:?}"
                            ))
                        }
                    }
                }
                let p = self.fresh("phi_");
                self.emit_phi(&format!("{p} = phi i64 {}", pairs.join(", ")));
                Ok(SsaVal::I64(p))
            }
            SsaVal::F64(_) => {
                let mut pairs = Vec::with_capacity(incoming.len());
                for (val, blk) in incoming {
                    match val {
                        SsaVal::F64(r) => pairs.push(format!("[ {r}, %{blk} ]")),
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: branch yield type mismatch: expected f64, got {other:?}"
                            ))
                        }
                    }
                }
                let p = self.fresh("fphi_");
                self.emit_phi(&format!("{p} = phi double {}", pairs.join(", ")));
                Ok(SsaVal::F64(p))
            }
            SsaVal::Struct { name, .. } => {
                let sname = name.clone();
                let mut pairs = Vec::with_capacity(incoming.len());
                for (val, blk) in incoming {
                    match val {
                        SsaVal::Struct { name: n2, reg } if n2 == sname => {
                            pairs.push(format!("[ {reg}, %{blk} ]"));
                        }
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: branch yield type mismatch: expected struct `{sname}`, got {other:?}"
                            ))
                        }
                    }
                }
                let p = self.fresh("sphi_");
                self.emit_phi(&format!("{p} = phi %struct.{sname} {}", pairs.join(", ")));
                Ok(SsaVal::Struct {
                    name: sname,
                    reg: p,
                })
            }
            SsaVal::Enum { name, .. } => {
                let ename = name.clone();
                let mut pairs = Vec::with_capacity(incoming.len());
                for (val, blk) in incoming {
                    match val {
                        SsaVal::Enum { name: n2, reg } if n2 == ename => {
                            pairs.push(format!("[ {reg}, %{blk} ]"));
                        }
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: branch yield type mismatch: expected enum `{ename}`, got {other:?}"
                            ))
                        }
                    }
                }
                let p = self.fresh("ephi_");
                self.emit_phi(&format!("{p} = phi %enum.{ename} {}", pairs.join(", ")));
                Ok(SsaVal::Enum {
                    name: ename,
                    reg: p,
                })
            }
            SsaVal::Sum { .. } => {
                let mut tpairs = Vec::with_capacity(incoming.len());
                let mut ppairs = Vec::with_capacity(incoming.len());
                for (val, blk) in incoming {
                    match val {
                        SsaVal::Sum { tag, payload } => {
                            tpairs.push(format!("[ {tag}, %{blk} ]"));
                            ppairs.push(format!("[ {payload}, %{blk} ]"));
                        }
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: branch yield type mismatch: expected sum, got {other:?}"
                            ))
                        }
                    }
                }
                let tp = self.fresh("tphi_");
                let pp = self.fresh("pphi_");
                self.emit_phi(&format!("{tp} = phi i1 {}", tpairs.join(", ")));
                self.emit_phi(&format!("{pp} = phi i64 {}", ppairs.join(", ")));
                Ok(SsaVal::Sum {
                    tag: tp,
                    payload: pp,
                })
            }
            SsaVal::Pair(_, _) => {
                let mut lefts = Vec::with_capacity(incoming.len());
                let mut rights = Vec::with_capacity(incoming.len());
                for (val, blk) in incoming {
                    match val {
                        SsaVal::Pair(a, b) => {
                            lefts.push((*a, blk.clone()));
                            rights.push((*b, blk));
                        }
                        other => {
                            return Err(format!(
                                "E_TYPE_MISMATCH: branch yield type mismatch: expected pair, got {other:?}"
                            ))
                        }
                    }
                }
                let m1 = self.merge_vals(lefts)?;
                let m2 = self.merge_vals(rights)?;
                Ok(SsaVal::Pair(Box::new(m1), Box::new(m2)))
            }
            other => Err(format!(
                "E_TYPE_MISMATCH: cannot merge non-value branch yield {other:?}"
            )),
        }
    }

    fn merge_val(&mut self, a: SsaVal, b: SsaVal, ba: &str, bb: &str) -> Result<SsaVal, String> {
        self.merge_vals(vec![(a, ba.to_string()), (b, bb.to_string())])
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
                    let resolved_callee = self.resolve_callee(callee, loc)?;
                    let sig = self
                        .fn_sigs
                        .get(&resolved_callee)
                        .ok_or_else(|| {
                            format!(
                                "E_UNKNOWN_FN (line {}): undefined callee `{callee}`",
                                loc.line
                            )
                        })?
                        .clone();
                    let buf_count = sig.buf_kinds.len();
                    let expected_arity = buf_count.saturating_add(sig.value_params.len());
                    if args.len() != expected_arity {
                        return Err(format!(
                            "E_CALL_ARITY (line {}): `{callee}` expects {expected_arity} args, got {}",
                            loc.line,
                            args.len()
                        ));
                    }
                    let mut llvm_args = Vec::with_capacity(args.len());
                    let mut coerced_val_args = Vec::with_capacity(sig.value_params.len());
                    let mut used_buf_roots = BTreeSet::new();
                    for (i, arg) in args.iter().enumerate() {
                        let v = self.eval_op(arg, env)?;
                        if i < buf_count {
                            let exp_kind = sig.buf_kinds[i];
                            match v {
                                SsaVal::Buf {
                                    buf_root,
                                    ptr,
                                    buf_kind,
                                } => {
                                    if buf_kind != exp_kind {
                                        return Err(format!(
                                            "E_TYPE_MISMATCH (line {}): arg {i} of `{callee}` expects `{exp_kind:?}`, got `{buf_kind:?}`",
                                            loc.line
                                        ));
                                    }
                                    if !used_buf_roots.insert(buf_root) {
                                        return Err(format!(
                                            "E_AFFINE_ALIAS_VIOLATION (line {}): overlapping linear buffer root `buf_{buf_root}` passed twice to `{callee}`",
                                            loc.line
                                        ));
                                    }
                                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                                    llvm_args.push(format!("ptr {ptr}"));
                                }
                                other => {
                                    return Err(format!(
                                        "E_TYPE_MISMATCH (line {}): arg {i} of `{callee}` expects linear `buf`/`buf.u8`, got {other:?}",
                                        loc.line
                                    ));
                                }
                            }
                        } else {
                            let exp_ty = &sig.value_params[i.saturating_sub(buf_count)];
                            let ctx = format!("arg {i} of `{callee}`");
                            let coerced = self.coerce_value(v, exp_ty, loc, &ctx)?;
                            let (lt, reg) = coerced.llvm_reg_and_ty()?;
                            llvm_args.push(format!("{lt} {reg}"));
                            coerced_val_args.push(coerced);
                        }
                    }
                    // Inside static `slice.map` monomorphization, recursively inline pure
                    // non-recursive callees so pipelines (`|>`, `call #hash`) lower to one flat
                    // zero-call, zero-alloca, auto-vectorizable LLVM loop!
                    if !self.inlining_stack.is_empty()
                        && buf_count == 0
                        && self.inlining_stack.len() < 8
                        && !self.inlining_stack.contains(&resolved_callee)
                    {
                        if let Some(&callee_def) = self.fn_defs.get(&resolved_callee) {
                            let mut inline_env: BTreeMap<String, SsaVal> = callee_def
                                .value_params
                                .iter()
                                .zip(coerced_val_args)
                                .map(|((pname, _), val)| (pname.clone(), val))
                                .collect();
                            self.inlining_stack.push(resolved_callee.clone());
                            let inline_res = self.emit_stmts(&callee_def.stmts, &mut inline_env);
                            self.inlining_stack.pop();
                            let (ret_val, ret_loc) = inline_res?.ok_or_else(|| {
                                format!(
                                    "E_MISSING_RET: inlined function `{resolved_callee}` missing `ret`"
                                )
                            })?;
                            let coerced_ret = self.coerce_value(
                                ret_val,
                                &sig.ret_ty,
                                ret_loc,
                                &format!("return of `{resolved_callee}`"),
                            )?;
                            env.insert(dst.clone(), coerced_ret);
                            continue;
                        }
                    }
                    let ret_llvm = sig.ret_ty.llvm_ty()?;
                    let r = self.fresh("call_");
                    self.emit_inst(
                        &format!(
                            "{r} = call {ret_llvm} @{resolved_callee}({})",
                            llvm_args.join(", ")
                        ),
                        loc,
                    );
                    let res_val = match sig.ret_ty {
                        NssaTy::I64 => SsaVal::I64(r),
                        NssaTy::F64 => SsaVal::F64(r),
                        NssaTy::Struct(sname) => SsaVal::Struct {
                            name: sname,
                            reg: r,
                        },
                        NssaTy::Enum(ename) => SsaVal::Enum {
                            name: ename,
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
                        if provided.len() >= sdef.fields.len() {
                            return Err(format!(
                                "E_STRUCT_DUP_FIELD (line {}): excess initializer for `{struct_name}`",
                                loc.line
                            ));
                        }
                        provided.insert(fname.clone(), val);
                    }
                    let mut cur_reg = "poison".to_string();
                    for (idx, (fname, fty)) in sdef.fields.iter().enumerate() {
                        let fval = provided.get(fname).cloned().ok_or_else(|| {
                            format!(
                                "E_STRUCT_MISSING_FIELD (line {}): missing field `{fname}` in `struct.new {struct_name}`",
                                loc.line
                            )
                        })?;
                        let ctx = format!("field `{struct_name}.{fname}`");
                        let coerced = self.coerce_value(fval, fty, loc, &ctx)?;
                        let (lt, reg) = coerced.llvm_reg_and_ty()?;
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
                        NssaTy::Enum(nested) => SsaVal::Enum {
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
                StmtKind::EnumNew {
                    dst,
                    enum_name,
                    variant,
                    payload,
                } => {
                    let edef = self
                        .enums
                        .get(enum_name)
                        .ok_or_else(|| {
                            format!(
                                "E_ENUM_UNKNOWN (line {}): unknown enum `{enum_name}`",
                                loc.line
                            )
                        })?
                        .clone();
                    let vdef = edef
                        .variants
                        .iter()
                        .find(|v| &v.name == variant)
                        .ok_or_else(|| {
                            format!(
                                "E_ENUM_UNKNOWN_VARIANT (line {}): enum `{enum_name}` has no variant `{variant}`",
                                loc.line
                            )
                        })?;
                    let payload_reg = match (&vdef.payload_ty, payload) {
                        (Some(NssaTy::I64), Some(op)) => self.expect_i64(op, env)?,
                        (None, None) => "0".to_string(),
                        (Some(_), None) => {
                            return Err(format!(
                                "E_ENUM_PAYLOAD_MISMATCH (line {}): variant `{enum_name}::{variant}` requires an `i64` payload",
                                loc.line
                            ))
                        }
                        (None, Some(_)) => {
                            return Err(format!(
                                "E_ENUM_PAYLOAD_MISMATCH (line {}): unit variant `{enum_name}::{variant}` takes no payload",
                                loc.line
                            ))
                        }
                        _ => {
                            return Err(format!(
                                "E_TYPE_MISMATCH (line {}): unsupported enum payload type for `{enum_name}::{variant}`",
                                loc.line
                            ))
                        }
                    };
                    let r0 = self.fresh("en0_");
                    let r1 = self.fresh("en1_");
                    self.emit_inst(
                        &format!(
                            "{r0} = insertvalue %enum.{enum_name} poison, i64 {}, 0",
                            vdef.tag
                        ),
                        loc,
                    );
                    self.emit_inst(
                        &format!("{r1} = insertvalue %enum.{enum_name} {r0}, i64 {payload_reg}, 1"),
                        loc,
                    );
                    env.insert(
                        dst.clone(),
                        SsaVal::Enum {
                            name: enum_name.clone(),
                            reg: r1,
                        },
                    );
                }
                StmtKind::Match {
                    dst,
                    scrutinee,
                    arms,
                } => {
                    let (enum_name, reg) = match env.get(scrutinee).cloned() {
                        Some(SsaVal::Enum { name, reg }) => (name, reg),
                        Some(other) => {
                            return Err(format!(
                                "E_ENUM_EXPECTED (line {}): `match` on `{scrutinee}` expects enum, got {other:?}",
                                loc.line
                            ));
                        }
                        None => {
                            return Err(format!(
                                "E_SSA_UNDEF (line {}): undefined SSA value `{scrutinee}`",
                                loc.line
                            ));
                        }
                    };
                    let edef = self
                        .enums
                        .get(&enum_name)
                        .ok_or_else(|| format!("E_ENUM_UNKNOWN: `{enum_name}`"))?
                        .clone();
                    let mut seen_tags = BTreeSet::new();
                    let mut resolved_arms: Vec<(i64, &MatchArm)> = Vec::with_capacity(arms.len());
                    for arm in arms {
                        if arm.enum_name != enum_name {
                            if !self.enums.contains_key(&arm.enum_name) {
                                return Err(format!(
                                    "E_ENUM_UNKNOWN (line {}): unknown enum `{}` in match arm",
                                    arm.loc.line, arm.enum_name
                                ));
                            }
                            return Err(format!(
                                "E_TYPE_MISMATCH (line {}): match arm enum `{}` does not match scrutinee enum `{enum_name}`",
                                arm.loc.line, arm.enum_name
                            ));
                        }
                        let vdef = edef
                            .variants
                            .iter()
                            .find(|v| v.name == arm.variant)
                            .ok_or_else(|| {
                                format!(
                                    "E_ENUM_UNKNOWN_VARIANT (line {}): enum `{enum_name}` has no variant `{}`",
                                    arm.loc.line, arm.variant
                                )
                            })?;
                        if !seen_tags.insert(vdef.tag) {
                            return Err(format!(
                                "E_ENUM_DUP_ARM (line {}): duplicate match arm for `{enum_name}::{}`",
                                arm.loc.line, arm.variant
                            ));
                        }
                        if vdef.payload_ty.is_none() && arm.bind_var.is_some() {
                            return Err(format!(
                                "E_ENUM_PAYLOAD_MISMATCH (line {}): unit variant `{enum_name}::{}` cannot bind payload",
                                arm.loc.line, arm.variant
                            ));
                        }
                        resolved_arms.push((vdef.tag, arm));
                    }
                    let missing: Vec<&str> = edef
                        .variants
                        .iter()
                        .filter(|v| !seen_tags.contains(&v.tag))
                        .map(|v| v.name.as_str())
                        .collect();
                    if !missing.is_empty() {
                        return Err(format!(
                            "E_ENUM_NON_EXHAUSTIVE (line {}): non-exhaustive `match` on enum `{enum_name}`; missing variant(s): {}",
                            loc.line,
                            missing.join(", ")
                        ));
                    }

                    let tag_reg = self.fresh("mtag_");
                    let pay_reg = self.fresh("mpay_");
                    self.emit_inst(
                        &format!("{tag_reg} = extractvalue %enum.{enum_name} {reg}, 0"),
                        loc,
                    );
                    self.emit_inst(
                        &format!("{pay_reg} = extractvalue %enum.{enum_name} {reg}, 1"),
                        loc,
                    );

                    let arm_lbls: Vec<String> = (0..resolved_arms.len())
                        .map(|_| self.fresh_lbl("match_arm"))
                        .collect();
                    let l_join = self.fresh_lbl("match_join");

                    if resolved_arms.len() == 1 {
                        self.emit_inst(&format!("br label %{}", arm_lbls[0]), loc);
                    } else {
                        let last = (resolved_arms.len()).saturating_sub(1);
                        let mut cases = Vec::with_capacity(last);
                        for (i, (tag, _)) in resolved_arms[..last].iter().enumerate() {
                            cases.push(format!("i64 {tag}, label %{}", arm_lbls[i]));
                        }
                        self.emit_inst(
                            &format!(
                                "switch i64 {tag_reg}, label %{} [ {} ]",
                                arm_lbls[last],
                                cases.join(" ")
                            ),
                            loc,
                        );
                    }

                    let mut incoming = Vec::with_capacity(resolved_arms.len());
                    for (i, (_, arm)) in resolved_arms.iter().enumerate() {
                        let mut a_env = env.clone();
                        if let Some(bvar) = &arm.bind_var {
                            a_env.insert(bvar.clone(), SsaVal::I64(pay_reg.clone()));
                        }
                        self.emit_lbl(&arm_lbls[i]);
                        self.emit_stmts(&arm.body, &mut a_env)?;
                        let aval = self.eval_op(&arm.yield_op, &a_env)?;
                        let a_end = self.cur_block.clone();
                        self.emit_inst(&format!("br label %{l_join}"), arm.loc);
                        incoming.push((aval, a_end));
                    }

                    self.emit_lbl(&l_join);
                    let merged = self.merge_vals(incoming)?;
                    env.insert(dst.clone(), merged);
                }
                StmtKind::SliceView {
                    dst,
                    source,
                    offset,
                    len,
                    buf_kind: req_kind,
                } => {
                    let req_off = self.expect_i64(offset, env)?;
                    let req_len = self.expect_i64(len, env)?;
                    let src_val = env.get(source).cloned().ok_or_else(|| {
                        format!(
                            "E_BUF_UNKNOWN (line {}): unknown buffer/slice `{source}` in `slice.view`",
                            loc.line
                        )
                    })?;
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                    match src_val {
                        SsaVal::Buf {
                            buf_root,
                            ptr,
                            buf_kind,
                        } => {
                            if buf_kind != *req_kind {
                                return Err(format!(
                                    "E_TYPE_MISMATCH (line {}): `slice.view` kind `{req_kind:?}` does not match buffer `{source}` kind `{buf_kind:?}`",
                                    loc.line
                                ));
                            }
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
                                    buf_kind,
                                },
                            );
                        }
                        SsaVal::Slice {
                            buf_root,
                            base_ptr,
                            off: parent_off,
                            len: parent_len,
                            buf_kind,
                        } => {
                            if buf_kind != *req_kind {
                                return Err(format!(
                                    "E_TYPE_MISMATCH (line {}): `slice.view` kind `{req_kind:?}` does not match parent slice `{source}` kind `{buf_kind:?}`",
                                    loc.line
                                ));
                            }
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
                                    buf_kind,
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
                StmtKind::SliceLen {
                    dst,
                    slice,
                    buf_kind: req_kind,
                } => match env.get(slice).cloned() {
                    Some(SsaVal::Slice { len, buf_kind, .. }) => {
                        if buf_kind != *req_kind {
                            return Err(format!(
                                "E_TYPE_MISMATCH (line {}): `slice.len` kind `{req_kind:?}` does not match slice `{slice}` kind `{buf_kind:?}`",
                                loc.line
                            ));
                        }
                        env.insert(dst.clone(), SsaVal::I64(len));
                    }
                    other => {
                        return Err(format!(
                            "E_SLICE_EXPECTED (line {}): `slice.len` on `{slice}` expects slice, got {other:?}",
                            loc.line
                        ));
                    }
                },
                StmtKind::SliceMap {
                    dst,
                    callee,
                    in_slice,
                    out_slice,
                } => {
                    if callee.starts_with('%') {
                        return Err(format!(
                            "E_SLICE_MAP_CAPTURE (line {}): `slice.map` callee `{callee}` must be a capture-free top-level function or `#hash`, not an SSA value",
                            loc.line
                        ));
                    }
                    let resolved_callee = self.resolve_callee(callee, loc)?;
                    let sig = self
                        .fn_sigs
                        .get(&resolved_callee)
                        .ok_or_else(|| {
                            format!(
                                "E_UNKNOWN_FN (line {}): undefined `slice.map` callee `{callee}`",
                                loc.line
                            )
                        })?
                        .clone();
                    if !sig.buf_kinds.is_empty() {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `slice.map` callee `{resolved_callee}` must be capture-free with zero buffer params, got {} buffer param(s)",
                            loc.line,
                            sig.buf_kinds.len()
                        ));
                    }
                    if sig.value_params != vec![NssaTy::I64] || sig.ret_ty != NssaTy::I64 {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `slice.map` callee `{resolved_callee}` must have capture-free signature `(i64) -> i64`",
                            loc.line
                        ));
                    }
                    let (in_root, in_base, in_off, in_len, in_kind) = match env
                        .get(in_slice)
                        .cloned()
                    {
                        Some(SsaVal::Slice {
                            buf_root,
                            base_ptr,
                            off,
                            len,
                            buf_kind,
                        }) => (buf_root, base_ptr, off, len, buf_kind),
                        other => {
                            return Err(format!(
                                    "E_SLICE_EXPECTED (line {}): `slice.map` input `{in_slice}` expects slice, got {other:?}",
                                    loc.line
                                ));
                        }
                    };
                    let (out_root, out_base, out_off, out_len, out_kind) = match env
                        .get(out_slice)
                        .cloned()
                    {
                        Some(SsaVal::Slice {
                            buf_root,
                            base_ptr,
                            off,
                            len,
                            buf_kind,
                        }) => (buf_root, base_ptr, off, len, buf_kind),
                        other => {
                            return Err(format!(
                                    "E_SLICE_EXPECTED (line {}): `slice.map` output `{out_slice}` expects slice, got {other:?}",
                                    loc.line
                                ));
                        }
                    };
                    if in_kind != BufKind::Word64 || out_kind != BufKind::Word64 {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `slice.map` requires `i64` word slices (`Word64`), got `{in_kind:?}` and `{out_kind:?}`",
                            loc.line
                        ));
                    }
                    if in_root == out_root {
                        return Err(format!(
                            "E_AFFINE_ALIAS_VIOLATION (line {}): `slice.map` input `{in_slice}` and output `{out_slice}` alias the same linear buffer `buf_{in_root}`",
                            loc.line
                        ));
                    }
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(2);

                    let callee_hash = self
                        .fn_merkle_hashes
                        .get(&resolved_callee)
                        .cloned()
                        .unwrap_or_default();
                    let instance_hash = crate::nssa_merkle::compute_slice_map_instance_hash(
                        &callee_hash,
                        "i64",
                        "i64",
                    );
                    self.slice_map_instances.push(SliceMapInstanceSummary {
                        caller: self.cur_fn_name.clone(),
                        callee: resolved_callee.clone(),
                        callee_merkle_hash: callee_hash,
                        instance_hash: instance_hash.clone(),
                        elem_in: "i64".into(),
                        elem_out: "i64".into(),
                        line: loc.line,
                    });

                    // Effective length = min(in_len, out_len) (both >= 0 by slice.view clamping).
                    let lt_len = self.fresh("sm_lt_");
                    let eff_len = self.fresh("sm_n_");
                    self.emit_inst(&format!("{lt_len} = icmp slt i64 {in_len}, {out_len}"), loc);
                    self.emit_inst(
                        &format!("{eff_len} = select i1 {lt_len}, i64 {in_len}, i64 {out_len}"),
                        loc,
                    );

                    let pre_blk = self.cur_block.clone();
                    let l_hdr = self.fresh_lbl("smap_hdr");
                    let l_body = self.fresh_lbl("smap_body");
                    let l_exit = self.fresh_lbl("smap_exit");
                    let idx_phi = self.fresh("smi_");
                    let idx_next = self.fresh("smi_next_");
                    let cmp = self.fresh("sm_cmp_");

                    // Pre-compile monomorphized loop body into a detached buffer!
                    let saved_body = std::mem::take(&mut self.body);
                    let saved_blk = self.cur_block.clone();
                    self.cur_block = l_body.clone();

                    let in_abs = self.fresh("sm_in_abs_");
                    let in_ptr = self.fresh("sm_in_ptr_");
                    let in_val = self.fresh("sm_in_val_");
                    self.emit_inst(&format!("{in_abs} = add i64 {in_off}, {idx_phi}"), loc);
                    self.emit_inst(
                        &format!(
                            "{in_ptr} = getelementptr inbounds i64, ptr {in_base}, i64 {in_abs}"
                        ),
                        loc,
                    );
                    self.emit_inst(&format!("{in_val} = load i64, ptr {in_ptr}, align 8"), loc);

                    let mapped_reg = if self.inlining_stack.len() < 8
                        && !self.inlining_stack.contains(&resolved_callee)
                    {
                        if let Some(&callee_def) = self.fn_defs.get(&resolved_callee) {
                            let mut inline_env = BTreeMap::new();
                            inline_env
                                .insert(callee_def.value_params[0].0.clone(), SsaVal::I64(in_val));
                            self.inlining_stack.push(resolved_callee.clone());
                            let inline_res = self.emit_stmts(&callee_def.stmts, &mut inline_env);
                            self.inlining_stack.pop();
                            let (ret_val, _) = inline_res?.ok_or_else(|| {
                                format!(
                                    "E_MISSING_RET: `slice.map` callee `{resolved_callee}` missing `ret`"
                                )
                            })?;
                            match ret_val {
                                SsaVal::I64(r) => r,
                                other => {
                                    return Err(format!(
                                        "E_TYPE_MISMATCH (line {}): `slice.map` callee `{resolved_callee}` returned non-i64 {other:?}",
                                        loc.line
                                    ))
                                }
                            }
                        } else {
                            let r = self.fresh("sm_call_");
                            self.emit_inst(
                                &format!("{r} = call i64 @{resolved_callee}(i64 {in_val})"),
                                loc,
                            );
                            r
                        }
                    } else {
                        let r = self.fresh("sm_call_");
                        self.emit_inst(
                            &format!("{r} = call i64 @{resolved_callee}(i64 {in_val})"),
                            loc,
                        );
                        r
                    };

                    let out_abs = self.fresh("sm_out_abs_");
                    let out_ptr = self.fresh("sm_out_ptr_");
                    self.emit_inst(&format!("{out_abs} = add i64 {out_off}, {idx_phi}"), loc);
                    self.emit_inst(
                        &format!(
                            "{out_ptr} = getelementptr inbounds i64, ptr {out_base}, i64 {out_abs}"
                        ),
                        loc,
                    );
                    self.emit_inst(
                        &format!("store i64 {mapped_reg}, ptr {out_ptr}, align 8"),
                        loc,
                    );

                    let body_end = self.cur_block.clone();
                    let sub_body = std::mem::replace(&mut self.body, saved_body);
                    self.cur_block = saved_blk;

                    let loop_md = self.md.ensure_loop_md();
                    self.body.push_str(&format!(
                        "  ; slice.map monomorphized instance={} callee=@{resolved_callee}\n",
                        instance_hash
                    ));
                    self.emit_inst(&format!("br label %{l_hdr}"), loc);
                    self.emit_lbl(&l_hdr);
                    self.emit_phi(&format!(
                        "{idx_phi} = phi i64 [ 0, %{pre_blk} ], [ {idx_next}, %{body_end} ]"
                    ));
                    self.emit_inst(&format!("{cmp} = icmp slt i64 {idx_phi}, {eff_len}"), loc);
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

                    if let Some(d) = dst {
                        env.insert(d.clone(), SsaVal::I64(eff_len));
                    }
                }
                StmtKind::SliceLoad {
                    dst,
                    slice,
                    idx,
                    elem,
                } => {
                    let (base_ptr, off, len, buf_kind) = match env.get(slice).cloned() {
                        Some(SsaVal::Slice {
                            base_ptr,
                            off,
                            len,
                            buf_kind,
                            ..
                        }) => (base_ptr, off, len, buf_kind),
                        other => {
                            return Err(format!(
                                "E_SLICE_EXPECTED (line {}): `slice.load` on `{slice}` expects slice, got {other:?}",
                                loc.line
                            ));
                        }
                    };
                    if buf_kind != elem.buf_kind() {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `slice.load` elem `{elem:?}` incompatible with slice `{slice}` kind `{buf_kind:?}`",
                            loc.line
                        ));
                    }
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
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
                    self.emit_inst(&format!("{abs_idx} = add i64 {off}, {iv}"), loc);
                    match elem {
                        ElemKind::U8 => {
                            let ld8 = self.fresh("sl_b_");
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds i8, ptr {base_ptr}, i64 {abs_idx}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{ld8} = load i8, ptr {ptr}, align 1"), loc);
                            self.emit_inst(&format!("{ld} = zext i8 {ld8} to i64"), loc);
                        }
                        ElemKind::F64 => {
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds double, ptr {base_ptr}, i64 {abs_idx}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{ld} = load double, ptr {ptr}, align 8"), loc);
                        }
                        ElemKind::I64 => {
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds i64, ptr {base_ptr}, i64 {abs_idx}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{ld} = load i64, ptr {ptr}, align 8"), loc);
                        }
                    }
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_oob);
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_join);
                    let out = self.fresh("sl_val_");
                    let (phi_ty, default_lit) = match elem {
                        ElemKind::F64 => ("double", "0.0"),
                        ElemKind::I64 | ElemKind::U8 => ("i64", "0"),
                    };
                    self.emit_phi(&format!(
                        "{out} = phi {phi_ty} [ {ld}, %{l_ok} ], [ {default_lit}, %{l_oob} ]"
                    ));
                    env.insert(
                        dst.clone(),
                        match elem {
                            ElemKind::F64 => SsaVal::F64(out),
                            ElemKind::I64 | ElemKind::U8 => SsaVal::I64(out),
                        },
                    );
                }
                StmtKind::SliceStore {
                    slice,
                    idx,
                    val,
                    elem,
                } => {
                    let (base_ptr, off, len, buf_kind) = match env.get(slice).cloned() {
                        Some(SsaVal::Slice {
                            base_ptr,
                            off,
                            len,
                            buf_kind,
                            ..
                        }) => (base_ptr, off, len, buf_kind),
                        other => {
                            return Err(format!(
                                "E_SLICE_EXPECTED (line {}): `slice.store` on `{slice}` expects slice, got {other:?}",
                                loc.line
                            ));
                        }
                    };
                    if buf_kind != elem.buf_kind() {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `slice.store` elem `{elem:?}` incompatible with slice `{slice}` kind `{buf_kind:?}`",
                            loc.line
                        ));
                    }
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                    let iv = self.expect_i64(idx, env)?;
                    let sv = match elem {
                        ElemKind::F64 => self.expect_f64(val, env)?,
                        ElemKind::I64 | ElemKind::U8 => self.expect_i64(val, env)?,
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
                    self.emit_inst(&format!("{abs_idx} = add i64 {off}, {iv}"), loc);
                    match elem {
                        ElemKind::U8 => {
                            let tr = self.fresh("ss_tr_");
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds i8, ptr {base_ptr}, i64 {abs_idx}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{tr} = trunc i64 {sv} to i8"), loc);
                            self.emit_inst(&format!("store i8 {tr}, ptr {ptr}, align 1"), loc);
                        }
                        ElemKind::F64 => {
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds double, ptr {base_ptr}, i64 {abs_idx}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("store double {sv}, ptr {ptr}, align 8"), loc);
                        }
                        ElemKind::I64 => {
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds i64, ptr {base_ptr}, i64 {abs_idx}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("store i64 {sv}, ptr {ptr}, align 8"), loc);
                        }
                    }
                    self.emit_inst(&format!("br label %{l_join}"), loc);

                    self.emit_lbl(&l_join);
                }
                StmtKind::BufLoad {
                    dst,
                    buf,
                    idx,
                    elem,
                } => {
                    let (base_ptr, buf_kind) = match env.get(buf).cloned() {
                        Some(SsaVal::Buf { ptr, buf_kind, .. }) => (ptr, buf_kind),
                        Some(_) | None => {
                            return Err(format!(
                                "E_BUF_UNKNOWN (line {}): unknown buffer `{buf}`",
                                loc.line
                            ));
                        }
                    };
                    if buf_kind != elem.buf_kind() {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `buf.load` elem `{elem:?}` incompatible with buffer `{buf}` kind `{buf_kind:?}`",
                            loc.line
                        ));
                    }
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                    let iv = self.expect_i64(idx, env)?;
                    let ptr = self.fresh("gep_");
                    let ld = self.fresh("ld_");
                    match elem {
                        ElemKind::U8 => {
                            let ld8 = self.fresh("ld8_");
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds i8, ptr {base_ptr}, i64 {iv}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{ld8} = load i8, ptr {ptr}, align 1"), loc);
                            self.emit_inst(&format!("{ld} = zext i8 {ld8} to i64"), loc);
                            env.insert(dst.clone(), SsaVal::I64(ld));
                        }
                        ElemKind::F64 => {
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds double, ptr {base_ptr}, i64 {iv}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{ld} = load double, ptr {ptr}, align 8"), loc);
                            env.insert(dst.clone(), SsaVal::F64(ld));
                        }
                        ElemKind::I64 => {
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds i64, ptr {base_ptr}, i64 {iv}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{ld} = load i64, ptr {ptr}, align 8"), loc);
                            env.insert(dst.clone(), SsaVal::I64(ld));
                        }
                    }
                }
                StmtKind::BufStore {
                    buf,
                    idx,
                    val,
                    elem,
                } => {
                    let (base_ptr, buf_kind) = match env.get(buf).cloned() {
                        Some(SsaVal::Buf { ptr, buf_kind, .. }) => (ptr, buf_kind),
                        Some(_) | None => {
                            return Err(format!(
                                "E_BUF_UNKNOWN (line {}): unknown buffer `{buf}`",
                                loc.line
                            ));
                        }
                    };
                    if buf_kind != elem.buf_kind() {
                        return Err(format!(
                            "E_TYPE_MISMATCH (line {}): `buf.store` elem `{elem:?}` incompatible with buffer `{buf}` kind `{buf_kind:?}`",
                            loc.line
                        ));
                    }
                    self.linear_ops_checked = self.linear_ops_checked.saturating_add(1);
                    let iv = self.expect_i64(idx, env)?;
                    let ptr = self.fresh("gep_");
                    match elem {
                        ElemKind::U8 => {
                            let vv = self.expect_i64(val, env)?;
                            let tr = self.fresh("tr_");
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds i8, ptr {base_ptr}, i64 {iv}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("{tr} = trunc i64 {vv} to i8"), loc);
                            self.emit_inst(&format!("store i8 {tr}, ptr {ptr}, align 1"), loc);
                        }
                        ElemKind::F64 => {
                            let fv = self.expect_f64(val, env)?;
                            self.emit_inst(
                                &format!(
                                    "{ptr} = getelementptr inbounds double, ptr {base_ptr}, i64 {iv}"
                                ),
                                loc,
                            );
                            self.emit_inst(&format!("store double {fv}, ptr {ptr}, align 8"), loc);
                        }
                        ElemKind::I64 => {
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
                                SsaVal::Enum { name: en, .. } => SsaVal::Enum {
                                    name: en.clone(),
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
                let llvm = match op {
                    "i64.add" => "add",
                    "i64.sub" => "sub",
                    "i64.mul" => "mul",
                    "i64.and" => "and",
                    "i64.or" => "or",
                    _ => "xor",
                };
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
                let llvm = match op {
                    "f64.add" => "fadd",
                    "f64.sub" => "fsub",
                    "f64.mul" => "fmul",
                    _ => "fdiv",
                };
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

fn stmts_need_merkle(stmts: &[SpannedStmt]) -> bool {
    stmts.iter().any(|st| match &st.kind {
        StmtKind::Call { callee, .. } => callee.starts_with('#'),
        StmtKind::SliceMap { .. } => true,
        StmtKind::If {
            then_body,
            else_body,
            ..
        } => stmts_need_merkle(then_body) || stmts_need_merkle(else_body),
        StmtKind::Case {
            inl_body, inr_body, ..
        } => stmts_need_merkle(inl_body) || stmts_need_merkle(inr_body),
        StmtKind::Match { arms, .. } => arms.iter().any(|a| stmts_need_merkle(&a.body)),
        StmtKind::Iterate { body, .. } => stmts_need_merkle(body),
        StmtKind::Assign { .. }
        | StmtKind::StructNew { .. }
        | StmtKind::StructGet { .. }
        | StmtKind::EnumNew { .. }
        | StmtKind::SliceView { .. }
        | StmtKind::SliceLoad { .. }
        | StmtKind::SliceStore { .. }
        | StmtKind::SliceLen { .. }
        | StmtKind::BufLoad { .. }
        | StmtKind::BufStore { .. }
        | StmtKind::Unpair { .. }
        | StmtKind::Ret(_) => false,
    })
}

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
    if module.functions.is_empty() {
        return Err("E_EMPTY_MODULE: .nssa module contains no functions".into());
    }
    if !module.functions.iter().any(|f| f.name == entry_name) {
        return Err(format!(
            "E_UNKNOWN_FN: entry function `{entry_name}` not found in .nssa module"
        ));
    }

    let raw_b3 = blake3_domain("nssa-module-raw/v1", nssa_source.as_bytes());

    let type_hashes = crate::nssa_merkle::compute_module_type_hashes(&module)?;
    let fn_merkle_hashes: BTreeMap<String, String> =
        if module.functions.iter().any(|f| stmts_need_merkle(&f.stmts)) {
            let report = crate::nssa_merkle::hash_parsed_module(&module)?;
            report
                .functions
                .into_iter()
                .map(|f| (f.name, f.merkle_hash))
                .collect()
        } else {
            BTreeMap::new()
        };

    let fn_ordered_params: BTreeMap<String, Vec<OrderedSsaParam>> = module
        .functions
        .iter()
        .map(|f| (f.name.clone(), f.ordered_params.clone()))
        .collect();
    let fn_sigs: BTreeMap<String, FnSig> = module
        .functions
        .iter()
        .map(|f| {
            (
                f.name.clone(),
                FnSig {
                    buf_kinds: f.buf_params.iter().map(|(_, k)| *k).collect(),
                    value_params: f.value_params.iter().map(|(_, t)| t.clone()).collect(),
                    ret_ty: f.ret_ty.clone(),
                },
            )
        })
        .collect();
    let fn_defs: BTreeMap<String, &FnDef> = module
        .functions
        .iter()
        .map(|f| (f.name.clone(), f))
        .collect();

    let mut type_decls = String::new();
    let mut enum_summaries = Vec::with_capacity(module.enums.len());
    for e in &module.enums {
        type_decls.push_str(&format!("%enum.{} = type {{ i64, i64 }}\n", e.name));
        let variant_pairs = e
            .variants
            .iter()
            .map(|v| {
                (
                    v.name.clone(),
                    v.payload_ty.as_ref().map(|t| t.display_name()),
                )
            })
            .collect();
        enum_summaries.push(NssaEnumSummary {
            name: e.name.clone(),
            variants: variant_pairs,
            nominal_unique: e.nominal_salt.is_some(),
            line: e.line,
        });
    }

    let mut struct_summaries = Vec::with_capacity(module.structs.len());
    for s in &module.structs {
        let mut llvm_fields = Vec::with_capacity(s.fields.len());
        let mut field_pairs = Vec::with_capacity(s.fields.len());
        for (fname, fty) in &s.fields {
            llvm_fields.push(fty.llvm_ty()?);
            field_pairs.push((fname.clone(), fty.display_name()));
        }
        type_decls.push_str(&format!(
            "%struct.{} = type {{ {} }}\n",
            s.name,
            llvm_fields.join(", ")
        ));
        struct_summaries.push(NssaStructSummary {
            name: s.name.clone(),
            fields: field_pairs,
            nominal_unique: s.nominal_salt.is_some(),
            line: s.line,
        });
    }

    let mut md = MetadataPool::new(debug_dwarf, source_filename, source_dir);
    let mut fn_defs_ir = String::new();
    let mut fn_summaries = Vec::with_capacity(module.functions.len());
    let mut all_slice_map_instances = Vec::with_capacity(module.functions.len());
    let mut uses_fabs = false;
    let mut total_linear_ops = 0usize;
    let mut max_buffers = 0usize;
    let mut total_dwarf_locs = 0usize;

    for f in &module.functions {
        max_buffers = max_buffers.max(f.buf_params.len());
        let sp_id = md.add_subprogram(&f.name, f.line);
        let mut emitter = FnEmitter::new(
            FnEmitCtx {
                structs: &module.struct_map,
                enums: &module.enum_map,
                fn_sigs: &fn_sigs,
                fn_defs: &fn_defs,
                type_hashes: &type_hashes,
                fn_merkle_hashes: &fn_merkle_hashes,
            },
            f.name.clone(),
            &mut md,
            sp_id,
        );

        let mut env_entries: Vec<(String, SsaVal)> =
            Vec::with_capacity(f.buf_params.len().saturating_add(f.value_params.len()));
        let mut llvm_params =
            Vec::with_capacity(f.buf_params.len().saturating_add(f.value_params.len()));
        for (b_idx, (bname, bkind)) in f.buf_params.iter().enumerate() {
            let reg = format!("%buf_{b_idx}");
            match bkind {
                BufKind::Word64 => {
                    llvm_params.push(format!("ptr noalias noundef align 8 {reg}"));
                }
                BufKind::Byte8 => {
                    llvm_params.push(format!("ptr noalias noundef {reg}"));
                }
            }
            env_entries.push((
                bname.clone(),
                SsaVal::Buf {
                    buf_root: b_idx,
                    ptr: reg,
                    buf_kind: *bkind,
                },
            ));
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
                NssaTy::Enum(en) => SsaVal::Enum {
                    name: en.clone(),
                    reg,
                },
                other => {
                    return Err(format!(
                        "E_TYPE_MISMATCH: unsupported param type `{}`",
                        other.display_name()
                    ))
                }
            };
            env_entries.push((pname.clone(), val));
        }
        let mut env: BTreeMap<String, SsaVal> = env_entries.into_iter().collect();

        let (ret_val, ret_loc) = emitter
            .emit_stmts(&f.stmts, &mut env)?
            .ok_or_else(|| format!("E_MISSING_RET: function `{}` missing `ret`", f.name))?;
        let ret_ctx = format!("function `{}` return", f.name);
        let coerced_ret = emitter.coerce_value(ret_val, &f.ret_ty, ret_loc, &ret_ctx)?;
        let (ret_llvm_ty, ret_reg) = coerced_ret.llvm_reg_and_ty()?;
        emitter.emit_inst(&format!("ret {ret_llvm_ty} {ret_reg}"), ret_loc);

        uses_fabs |= emitter.uses_fabs;
        total_linear_ops = total_linear_ops.saturating_add(emitter.linear_ops_checked);
        total_dwarf_locs = total_dwarf_locs.saturating_add(emitter.dwarf_locs_emitted);
        all_slice_map_instances.extend(emitter.slice_map_instances);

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
    let struct_block = if type_decls.is_empty() {
        String::new()
    } else {
        format!("{type_decls}\n")
    };

    let render = |triple: &str, dl: &str| {
        format!(
            "; Noble multi-function .nssa module (raw_blake3={raw_b3})\n\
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
        enums: enum_summaries,
        functions: fn_summaries,
        fn_ordered_params,
        slice_map_instances: all_slice_map_instances,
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

    #[test]
    fn lowers_u8_slices_and_tagged_enum_match_without_alloca() {
        let src = r#"
enum WireTok {
  Bulk(i64),
  Simple(i64),
  Integer(i64),
  Err(i64),
}

enum Ping {
  Empty,
  Code(i64),
}

struct LexStats {
  bulk: i64,
  simple: i64,
  ints: i64,
  errs: i64,
}

fn classify_wire_byte(%b: i64) -> WireTok {
  %is_bulk = i64.eq %b, 36
  %t0 = if %is_bulk {
    %v = enum.new WireTok::Bulk(%b)
    yield %v
  } else {
    %is_simple = i64.eq %b, 43
    %t1 = if %is_simple {
      %v = enum.new WireTok::Simple(%b)
      yield %v
    } else {
      %is_int = i64.eq %b, 58
      %t2 = if %is_int {
        %v = enum.new WireTok::Integer(%b)
        yield %v
      } else {
        %v = enum.new WireTok::Err(%b)
        yield %v
      }
      yield %t2
    }
    yield %t1
  }
  ret %t0
}

fn ping_code(%p: Ping) -> i64 {
  %r = match %p {
    Ping::Empty => { yield 0 }
    Ping::Code(%c) => { yield %c }
  }
  ret %r
}

fn scan_bytes(buf.u8 %input, buf.u8 %scratch, %n: i64) -> i64 {
  %in_s = slice.view.u8 %input, 0, %n
  %out_s = slice.view.u8 %scratch, 0, %n
  %len = slice.len.u8 %in_s
  %p0 = enum.new Ping::Empty
  %pc = call ping_code(%p0)
  %init = struct.new LexStats { bulk: 0, simple: 0, ints: 0, errs: 0 }
  %final = iterate %len (%i, %st = %init) {
    %b = slice.load.u8 %in_s, %i
    slice.store.u8 %out_s, %i, %b
    %b_fast = buf.load.u8 %input, %i
    buf.store.u8 %scratch, %i, %b_fast
    %tok = call classify_wire_byte(%b)
    %bulk = struct.get %st, bulk
    %simple = struct.get %st, simple
    %ints = struct.get %st, ints
    %errs = struct.get %st, errs
    %st_next = match %tok {
      WireTok::Bulk(%v) => {
        %nb = i64.add %bulk, 1
        %ns = struct.new LexStats { bulk: %nb, simple: %simple, ints: %ints, errs: %errs }
        yield %ns
      }
      WireTok::Simple(%v) => {
        %np = i64.add %simple, 1
        %ns = struct.new LexStats { bulk: %bulk, simple: %np, ints: %ints, errs: %errs }
        yield %ns
      }
      WireTok::Integer(%v) => {
        %ni = i64.add %ints, 1
        %ns = struct.new LexStats { bulk: %bulk, simple: %simple, ints: %ni, errs: %errs }
        yield %ns
      }
      WireTok::Err(%v) => {
        %ne = i64.add %errs, 1
        %ns = struct.new LexStats { bulk: %bulk, simple: %simple, ints: %ints, errs: %ne }
        yield %ns
      }
    }
    yield %st_next
  }
  %fb = struct.get %final, bulk
  %fs = struct.get %final, simple
  %tot = i64.add %fb, %fs
  %res = i64.add %tot, %pc
  ret %res
}
"#;
        let art = lower_nssa_module_to_llvm(src, "scan_bytes", "wire_lexer.nssa", ".", true)
            .expect("u8 slice + enum/match module should lower cleanly");
        assert!(art.zero_alloca_verified);
        assert!(art.affine_cert.proven_disjoint_buffers);
        assert!(art.llvm_audit.passed);
        assert_eq!(art.enums.len(), 2);
        assert_eq!(art.structs.len(), 1);
        assert_eq!(art.functions.len(), 3);
        let ir = &art.llvm_x86_64_ir;
        assert!(ir.contains("%enum.WireTok = type { i64, i64 }"));
        assert!(ir.contains("ptr noalias noundef %buf_0, ptr noalias noundef %buf_1"));
        assert!(ir.contains("load i8, ptr"));
        assert!(ir.contains("zext i8"));
        assert!(ir.contains("trunc i64"));
        assert!(ir.contains("store i8"));
        assert!(ir.contains("switch i64"));
        assert!(!ir.contains("= alloca "));
    }

    #[test]
    fn rejects_enum_non_exhaustive_unknown_variant_and_u8_alias() {
        let non_exhaustive = r#"
enum WireTok { Bulk(i64), Simple(i64), Integer(i64), Err(i64) }
fn bad(%t: WireTok) -> i64 {
  %r = match %t {
    WireTok::Bulk(%v) => { yield %v }
    WireTok::Simple(%v) => { yield %v }
  }
  ret %r
}
"#;
        assert!(
            lower_nssa_module_to_llvm(non_exhaustive, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_ENUM_NON_EXHAUSTIVE")
        );

        let unknown_variant_new = r#"
enum WireTok { Bulk(i64), Simple(i64) }
fn bad(%x: i64) -> WireTok {
  %t = enum.new WireTok::Bogus(%x)
  ret %t
}
"#;
        assert!(
            lower_nssa_module_to_llvm(unknown_variant_new, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_ENUM_UNKNOWN_VARIANT")
        );

        let unknown_variant_match = r#"
enum WireTok { Bulk(i64), Simple(i64) }
fn bad(%t: WireTok) -> i64 {
  %r = match %t {
    WireTok::Bulk(%v) => { yield %v }
    WireTok::Nope(%v) => { yield %v }
  }
  ret %r
}
"#;
        assert!(
            lower_nssa_module_to_llvm(unknown_variant_match, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_ENUM_UNKNOWN_VARIANT")
        );

        let bad_u8_alias = r#"
fn copy_bytes(buf.u8 %a, buf.u8 %b) -> i64 {
  %v = buf.load.u8 %a, 0
  buf.store.u8 %b, 0, %v
  ret %v
}
fn caller(buf.u8 %b0) -> i64 {
  %r = call copy_bytes(%b0, %b0)
  ret %r
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_u8_alias, "caller", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_AFFINE_ALIAS_VIOLATION")
        );

        let bad_kind_mix = r#"
fn bad(buf.u8 %b0) -> i64 {
  %v = buf.load %b0, 0
  ret %v
}
"#;
        assert!(
            lower_nssa_module_to_llvm(bad_kind_mix, "bad", "bad.nssa", ".", false)
                .unwrap_err()
                .contains("E_TYPE_MISMATCH")
        );
    }

    #[test]
    fn r42_p1_d_retains_exact_source_order_fn_ordered_params() {
        // 1. Interleaved scalar/value-before-buffer signatures MUST fail closed with `E_ABI_INTERLEAVED_PARAMS`!
        let bad_interleaved_scalar = r#"
fn bad(%x: i64, buf.u8 %raw, %f: f64) -> i64 {
  %b = buf.load.u8 %raw, %x
  %fi = f64.to_i64 %f
  %s = i64.add %b, %fi
  ret %s
}
"#;
        let err1 = lower_nssa_module_to_llvm(bad_interleaved_scalar, "bad", "bad.nssa", ".", false)
            .expect_err("interleaved scalar-before-buf.u8 MUST fail closed");
        assert!(
            err1.contains("E_ABI_INTERLEAVED_PARAMS"),
            "expected E_ABI_INTERLEAVED_PARAMS, got: {err1}"
        );

        let bad_interleaved_struct = r#"
struct PairI64 { a: i64, b: i64 }
fn bad(%hdr: PairI64, buf %words, %k: i64) -> i64 {
  %a = struct.get %hdr, a
  %w = buf.load %words, %k
  %out = i64.add %a, %w
  ret %out
}
"#;
        let err2 = lower_nssa_module_to_llvm(bad_interleaved_struct, "bad", "bad.nssa", ".", false)
            .expect_err("interleaved struct-before-buf MUST fail closed");
        assert!(
            err2.contains("E_ABI_INTERLEAVED_PARAMS"),
            "expected E_ABI_INTERLEAVED_PARAMS, got: {err2}"
        );

        // 2. Valid buffers-first signatures with mixed buffer/scalar/ADT kinds retain exact `fn_ordered_params`!
        let src = r#"
struct PairI64 { a: i64, b: i64 }
enum Flag { Off, On(i64) }

fn helper_a(buf.u8 %raw, buf %words, %x: i64, %f: f64) -> i64 {
  %b = buf.load.u8 %raw, %x
  %w = buf.load %words, %x
  %fi = f64.to_i64 %f
  %s0 = i64.add %b, %w
  %s = i64.add %s0, %fi
  ret %s
}

fn helper_b(buf %words, buf.u8 %raw, %f: f64, %x: i64) -> i64 {
  %b = buf.load.u8 %raw, %x
  %w = buf.load %words, %x
  %fi = f64.to_i64 %f
  %s0 = i64.add %b, %w
  %s = i64.add %s0, %fi
  ret %s
}

fn entry(buf %words, buf.u8 %bytes, %hdr: PairI64, %fl: Flag, %k: i64) -> i64 {
  %a = struct.get %hdr, a
  %w = buf.load %words, %k
  %by = buf.load.u8 %bytes, %k
  %fv = match %fl {
    Flag::Off => { yield 0 }
    Flag::On(%v) => { yield %v }
  }
  %t0 = i64.add %a, %w
  %t1 = i64.add %t0, %by
  %out = i64.add %t1, %fv
  ret %out
}
"#;
        let art = lower_nssa_module_to_llvm(src, "entry", "ordered.nssa", ".", false)
            .expect("module with buffers-first params must lower");
        assert_eq!(
            art.fn_ordered_params.get("helper_a"),
            Some(&vec![
                OrderedSsaParam {
                    name: "%raw".to_string(),
                    kind: OrderedSsaParamKind::BufU8,
                },
                OrderedSsaParam {
                    name: "%words".to_string(),
                    kind: OrderedSsaParamKind::BufWord64,
                },
                OrderedSsaParam {
                    name: "%x".to_string(),
                    kind: OrderedSsaParamKind::I64,
                },
                OrderedSsaParam {
                    name: "%f".to_string(),
                    kind: OrderedSsaParamKind::F64,
                },
            ])
        );
        assert_eq!(
            art.fn_ordered_params.get("helper_b"),
            Some(&vec![
                OrderedSsaParam {
                    name: "%words".to_string(),
                    kind: OrderedSsaParamKind::BufWord64,
                },
                OrderedSsaParam {
                    name: "%raw".to_string(),
                    kind: OrderedSsaParamKind::BufU8,
                },
                OrderedSsaParam {
                    name: "%f".to_string(),
                    kind: OrderedSsaParamKind::F64,
                },
                OrderedSsaParam {
                    name: "%x".to_string(),
                    kind: OrderedSsaParamKind::I64,
                },
            ])
        );
        assert_ne!(
            art.fn_ordered_params.get("helper_a"),
            art.fn_ordered_params.get("helper_b")
        );
        assert_eq!(
            art.fn_ordered_params.get("entry"),
            Some(&vec![
                OrderedSsaParam {
                    name: "%words".to_string(),
                    kind: OrderedSsaParamKind::BufWord64,
                },
                OrderedSsaParam {
                    name: "%bytes".to_string(),
                    kind: OrderedSsaParamKind::BufU8,
                },
                OrderedSsaParam {
                    name: "%hdr".to_string(),
                    kind: OrderedSsaParamKind::Other("Struct(\"PairI64\")".to_string()),
                },
                OrderedSsaParam {
                    name: "%fl".to_string(),
                    kind: OrderedSsaParamKind::Other("Enum(\"Flag\")".to_string()),
                },
                OrderedSsaParam {
                    name: "%k".to_string(),
                    kind: OrderedSsaParamKind::I64,
                },
            ])
        );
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
            let err = lower_nssa_module_to_llvm(bad_src, "f", "bad.nssa", ".", false)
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
                "nested ret inside if",
                "fn f(%c: i64) -> i64 { %r = if %c { ret 1 } else { yield 2 }\n ret %r }",
                "E_NESTED_RET_FORBIDDEN",
            ),
            (
                "nested ret inside void iterate",
                "fn f(buf %b, %n: i64) -> i64 { iterate %n (%i) { ret 1 }\n ret 0 }",
                "E_NESTED_RET_FORBIDDEN",
            ),
            (
                "nested ret inside match arm",
                "enum E { A, B }\nfn f(%e: E) -> i64 { %r = match %e { E::A => { ret 1 } E::B => { yield 2 } }\n ret %r }",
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
            let err = lower_nssa_module_to_llvm(bad_src, "f", "bad.nssa", ".", false)
                .expect_err(&format!("{label} MUST fail closed with {expected_code}"));
            assert!(
                err.contains(expected_code),
                "expected {expected_code} for {label}, got: {err}"
            );
        }
    }

    #[test]
    fn r44_p2_3_utf8_lexer_never_panics() {
        for valid_comment in [
            "fn f(buf %b) -> i64 { // é🚀λ\n  ret 0\n}",
            "fn f() -> i64 { #aé\n  ret 0\n}",
        ] {
            assert!(
                lower_nssa_module_to_llvm(valid_comment, "f", "utf8.nssa", ".", false).is_ok(),
                "UTF-8 in comment `{valid_comment}` must parse cleanly without panicking"
            );
        }

        for bad_utf8 in [
            "fn f(buf %b) -> i64 { é }",
            "é",
            "->é",
            "|é",
            ":é",
            "é->a",
            "\"\\é",
            "\"é\"->a",
            "fn é() -> i64 { ret 0 }",
        ] {
            let _ = tokenize_nssa(bad_utf8);
            assert!(
                lower_nssa_module_to_llvm(bad_utf8, "f", "utf8.nssa", ".", false).is_err(),
                "invalid UTF-8 input `{bad_utf8}` must return Err without panicking"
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
            let parse_err = parse_nssa_module(src)
                .expect_err(&format!("{label} MUST be rejected by parse_nssa_module"));
            assert!(
                parse_err.contains("E_MISSING_RET"),
                "expected E_MISSING_RET from parse_nssa_module for {label}, got: {parse_err}"
            );

            let lower_err = lower_nssa_module_to_llvm(src, "empty", "empty.nssa", ".", false)
                .expect_err(&format!(
                    "{label} MUST be rejected by lower_nssa_module_to_llvm"
                ));
            assert!(
                lower_err.contains("E_MISSING_RET"),
                "expected E_MISSING_RET from lower_nssa_module_to_llvm for {label}, got: {lower_err}"
            );

            let merkle_err = crate::nssa_merkle::hash_nssa_source(src)
                .expect_err(&format!("{label} MUST be rejected by hash_nssa_source"));
            assert!(
                merkle_err.contains("E_MISSING_RET"),
                "expected E_MISSING_RET from hash_nssa_source for {label}, got: {merkle_err}"
            );
        }
    }

    #[test]
    fn r45_p2_6_newline_in_source_name_cannot_inject_llvm_ir() {
        let src = "fn f(%x: i64) -> i64 { ret %x }";
        let evil_name = "evil\ndefine i64 @spoof() {\n  ret i64 0\n}\n.nssa";
        let evil_dir = "/tmp/dir\r\n!999 = !{\"pwn\"}\0\"\\é";

        for debug_dwarf in [false, true] {
            let art = lower_nssa_module_to_llvm(src, "f", evil_name, evil_dir, debug_dwarf)
                .expect("malicious filename must be safely escaped, not inject IR");

            for (target_label, ir) in [
                ("x86_64", &art.llvm_x86_64_ir),
                ("aarch64_darwin", &art.llvm_aarch64_darwin_ir),
            ] {
                let sf_line = ir
                    .lines()
                    .find(|l| l.starts_with("source_filename = \""))
                    .expect("source_filename line must exist");
                assert!(
                    sf_line.contains("\\0A"),
                    "{target_label} source_filename must hex-escape LF as \\0A: {sf_line}"
                );
                assert!(
                    !sf_line.contains('\n') && !sf_line.contains('\r'),
                    "{target_label} source_filename must contain zero raw CR/LF: {sf_line}"
                );
                assert!(
                    sf_line.ends_with('"'),
                    "{target_label} source_filename must be a single quoted literal: {sf_line}"
                );

                // Comment lines must never contain untrusted filename text.
                for line in ir.lines().filter(|l| l.trim_start().starts_with(';')) {
                    assert!(
                        !line.contains("evil") && !line.contains("@spoof"),
                        "{target_label} comment line must not interpolate untrusted source_name: {line}"
                    );
                }

                // No non-quoted-metadata line may contain `@spoof` or an injected `define`.
                for line in ir.lines() {
                    if line.starts_with("source_filename = \"")
                        || line.contains("= !DIFile(")
                    {
                        continue;
                    }
                    assert!(
                        !line.contains("@spoof"),
                        "{target_label} injected @spoof line found in LLVM IR: {line}"
                    );
                    assert!(
                        !line.contains("!{\"pwn\"}"),
                        "{target_label} injected metadata line found in LLVM IR: {line}"
                    );
                }

                if debug_dwarf {
                    let di_file_line = ir
                        .lines()
                        .find(|l| l.contains("= !DIFile("))
                        .expect("DIFile metadata line must exist when debug_dwarf=true");
                    assert!(
                        di_file_line.contains("\\0A")
                            && di_file_line.contains("\\0D")
                            && di_file_line.contains("\\00")
                            && di_file_line.contains("\\22")
                            && di_file_line.contains("\\5C")
                            && di_file_line.contains("\\C3\\A9"),
                        "{target_label} DIFile must hex-escape control, quote, backslash, and UTF-8 bytes: {di_file_line}"
                    );
                }
            }
        }
    }

    #[test]
    fn r47_p2_4_rejects_invalid_struct_and_enum_type_names() {
        for (label, bad_src) in [
            (
                "struct embedded @",
                "struct Bad@Name { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "enum embedded @",
                "enum Bad@Enum { A }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "unique struct embedded @",
                "unique struct Bad@Name { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "unique enum embedded @",
                "unique enum Bad@Enum { A }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "quoted struct name",
                r#"struct "QuotedName" { x: i64 }
fn f(%x: i64) -> i64 { ret %x }"#,
            ),
            (
                "quoted struct injection",
                r#"struct "foo @bar(" { x: i64 }
fn f(%x: i64) -> i64 { ret %x }"#,
            ),
            (
                "quoted enum name",
                r#"enum "QuotedEnum" { A }
fn f(%x: i64) -> i64 { ret %x }"#,
            ),
            (
                "struct hyphen",
                "struct Bad-Name { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "enum hyphen",
                "enum Bad-Enum { A }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct dot",
                "struct Bad.Name { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "enum dot",
                "enum Bad.Enum { A }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct leading percent",
                "struct %Bad { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "enum leading percent",
                "enum %Bad { A }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct leading at",
                "struct @Bad { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct digit start",
                "struct 1Bad { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "enum digit start",
                "enum 2Bad { A }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct dollar punctuation",
                "struct Bad$Name { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct reserved i64",
                "struct i64 { x: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "enum reserved f64",
                "enum f64 { A }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct invalid field name with @",
                "struct GoodStruct { bad@field: i64 }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "struct quoted field name",
                r#"struct GoodStruct { "bad": i64 }
fn f(%x: i64) -> i64 { ret %x }"#,
            ),
            (
                "enum invalid variant name with @",
                "enum GoodEnum { Bad@Var }\nfn f(%x: i64) -> i64 { ret %x }",
            ),
            (
                "enum quoted variant name",
                r#"enum GoodEnum { "BadVar" }
fn f(%x: i64) -> i64 { ret %x }"#,
            ),
        ] {
            let parse_err = parse_nssa_module(bad_src).expect_err(&format!(
                "{label} MUST fail closed in parse_nssa_module with E_INVALID_TYPE_NAME"
            ));
            assert!(
                parse_err.contains("E_INVALID_TYPE_NAME"),
                "expected E_INVALID_TYPE_NAME from parse_nssa_module for {label}, got: {parse_err}"
            );

            let lower_err = lower_nssa_module_to_llvm(bad_src, "f", "bad.nssa", ".", false)
                .expect_err(&format!(
                    "{label} MUST fail closed in lower_nssa_module_to_llvm with E_INVALID_TYPE_NAME"
                ));
            assert!(
                lower_err.contains("E_INVALID_TYPE_NAME"),
                "expected E_INVALID_TYPE_NAME from lower_nssa_module_to_llvm for {label}, got: {lower_err}"
            );
        }

        let valid_src = r#"
struct Point_2D { x_coord: i64, y_coord: i64 }
enum OrderState { Pending, Filled(i64) }

fn f(%p: Point_2D, %st: OrderState) -> i64 {
  %x = struct.get %p, x_coord
  %y = struct.get %p, y_coord
  %sum = i64.add %x, %y
  %delta = match %st {
    OrderState::Pending => { yield 0 }
    OrderState::Filled(%qty) => { yield %qty }
  }
  %out = i64.add %sum, %delta
  ret %out
}
"#;
        let art = lower_nssa_module_to_llvm(valid_src, "f", "valid_types.nssa", ".", false)
            .expect("valid ASCII struct/enum identifiers must lower cleanly");
        assert!(
            art.llvm_x86_64_ir
                .contains("%struct.Point_2D = type { i64, i64 }"),
            "expected %struct.Point_2D declaration in IR"
        );
        assert!(
            art.llvm_x86_64_ir
                .contains("%enum.OrderState = type { i64, i64 }"),
            "expected %enum.OrderState declaration in IR"
        );
    }
}
