#![forbid(unsafe_code)]
//! Noble Core Lexer, Parser, Packed POD Layout Resolver, and Alpha-Normalized BLAKE3 Identity.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::Serialize;

/// Maximum permitted Noble Core source size (1 MiB).
pub const MAX_CORE_SOURCE_BYTES: usize = 1024 * 1024;

/// Maximum permitted nesting depth for expressions and control-flow blocks.
pub const MAX_CORE_NESTING_DEPTH: usize = 64;

/// Maximum permitted `Arena<T, N>` / `[T; N]` element count.
pub const MAX_ARENA_ELEMS: usize = 65_536;

/// Domain tag for alpha-normalized Noble Core module identity.
pub const CORE_ALPHA_DOMAIN: &str = "noble-core/alpha-ast/v1";

/// Domain tag for packed POD struct layout identity.
pub const CORE_LAYOUT_DOMAIN: &str = "noble-core/struct-layout/v1";

/// Closed set of fail-closed diagnostic codes emitted by `noble-core`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum CoreErrorCode {
    #[serde(rename = "E_NCORE_PARSE")]
    Parse,
    #[serde(rename = "E_NCORE_NON_POD")]
    NonPod,
    #[serde(rename = "E_NCORE_UNBOUNDED_LOOP")]
    UnboundedLoop,
    #[serde(rename = "E_NCORE_OOB_ARENA")]
    OobArena,
    #[serde(rename = "E_NCORE_UNKNOWN_IDENT")]
    UnknownIdent,
    #[serde(rename = "E_NCORE_SSA_VALIDATION")]
    SsaValidation,
    #[serde(rename = "E_NCORE_IO")]
    Io,
}

impl CoreErrorCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Parse => "E_NCORE_PARSE",
            Self::NonPod => "E_NCORE_NON_POD",
            Self::UnboundedLoop => "E_NCORE_UNBOUNDED_LOOP",
            Self::OobArena => "E_NCORE_OOB_ARENA",
            Self::UnknownIdent => "E_NCORE_UNKNOWN_IDENT",
            Self::SsaValidation => "E_NCORE_SSA_VALIDATION",
            Self::Io => "E_NCORE_IO",
        }
    }
}

/// Structured fail-closed error returned by the Noble Core parser, lowerer, and CLI.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CoreError {
    pub code: CoreErrorCode,
    pub line: Option<usize>,
    pub message: String,
}

impl CoreError {
    pub fn new(code: CoreErrorCode, line: Option<usize>, message: impl Into<String>) -> Self {
        Self {
            code,
            line,
            message: message.into(),
        }
    }
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.line {
            Some(line) => write!(f, "[{}] line {}: {}", self.code.as_str(), line, self.message),
            None => write!(f, "[{}] {}", self.code.as_str(), self.message),
        }
    }
}

impl std::error::Error for CoreError {}

/// Primitive POD scalar types supported in structs and parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum PrimType {
    U8,
    U16,
    U32,
    U64,
    I64,
}

impl PrimType {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "u8" => Some(Self::U8),
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            "i64" => Some(Self::I64),
            _ => None,
        }
    }

    pub const fn byte_size(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 | Self::I64 => 8,
        }
    }

    pub const fn ssa_width(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 | Self::I64 => "u64",
        }
    }

    pub const fn type_text(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::I64 => "i64",
        }
    }
}

/// POD field type inside a packed `struct`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FieldType {
    Prim(PrimType),
    Arena {
        elem: Box<FieldType>,
        count: usize,
        stride: usize,
        size: usize,
        is_arena_syntax: bool,
    },
    Struct {
        name: String,
        size: usize,
    },
}

impl FieldType {
    pub fn byte_size(&self) -> usize {
        match self {
            Self::Prim(p) => p.byte_size(),
            Self::Arena { size, .. } => *size,
            Self::Struct { size, .. } => *size,
        }
    }

    pub fn type_text(&self) -> String {
        match self {
            Self::Prim(p) => p.type_text().to_string(),
            Self::Arena {
                elem,
                count,
                is_arena_syntax,
                ..
            } => {
                if *is_arena_syntax {
                    format!("Arena<{}, {count}>", elem.type_text())
                } else {
                    format!("[{}; {count}]", elem.type_text())
                }
            }
            Self::Struct { name, .. } => name.clone(),
        }
    }
}

/// Packed field entry inside a `StructDef`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructField {
    pub name: String,
    pub offset: usize,
    pub size: usize,
    pub ty: FieldType,
}

/// Deterministic packed POD struct definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructDef {
    pub name: String,
    pub size: usize,
    pub stride: usize,
    pub fields: Vec<StructField>,
    pub field_index: BTreeMap<String, usize>,
    pub layout_blake3: String,
}

impl StructDef {
    pub fn field(&self, name: &str) -> Option<&StructField> {
        self.field_index.get(name).map(|&idx| &self.fields[idx])
    }
}

/// Tagged integer enum definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumDef {
    pub name: String,
    pub variants: BTreeMap<String, i128>,
    pub variant_order: Vec<(String, i128)>,
}

/// Imported hash-bound callee (`import @callee from "<blake3>";`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportDef {
    pub alias: String,
    pub hash: String,
    pub line: usize,
}

/// Reference to a function parameter in a `@pre` directive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ArgRef {
    Index(usize),
    Name(String),
}

/// Entry extent / bounds precondition (`@pre ...`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PreDirective {
    WritableConst {
        arg: ArgRef,
        bytes: u64,
        line: usize,
    },
    ReadableConst {
        arg: ArgRef,
        bytes: u64,
        line: usize,
    },
    ArgBounds {
        arg: ArgRef,
        lo: i128,
        hi: i128,
        line: usize,
    },
    ReadableSlice {
        ptr_arg: ArgRef,
        len_arg: ArgRef,
        max_len: u64,
        line: usize,
    },
    WritableTable {
        ptr_arg: ArgRef,
        cap_arg: ArgRef,
        stride: u64,
        max_cap: u64,
        line: usize,
    },
    HasWorldToken {
        value: bool,
        line: usize,
    },
}

/// Parameter type on a `fn` declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamType {
    RawBuf,
    Field(FieldType),
}

impl ParamType {
    pub fn type_text(&self) -> String {
        match self {
            Self::RawBuf => "u8".to_string(),
            Self::Field(ft) => ft.type_text(),
        }
    }
}

/// Function parameter definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamDef {
    pub name: String,
    pub is_buf: bool,
    pub ty: ParamType,
    pub index: usize,
}

/// Supported function return types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum RetType {
    I64,
    ResultI64,
}

impl RetType {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::I64 => "i64",
            Self::ResultI64 => "Result<i64, i64>",
        }
    }
}

/// Unary operator in expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    BitNot,
    LogNot,
}

impl UnaryOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Neg => "-",
            Self::BitNot => "~",
            Self::LogNot => "!",
        }
    }
}

/// Binary operator in expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    LogAnd,
    LogOr,
}

impl BinOp {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::BitAnd => "&",
            Self::BitOr => "|",
            Self::BitXor => "^",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::LogAnd => "&&",
            Self::LogOr => "||",
        }
    }

    pub const fn is_boolean(self) -> bool {
        matches!(
            self,
            Self::Eq
                | Self::Ne
                | Self::Lt
                | Self::Le
                | Self::Gt
                | Self::Ge
                | Self::LogAnd
                | Self::LogOr
        )
    }
}

/// One step in a typed memory access chain (`.field` or `[idx]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AccessStep {
    Field(String),
    Index(Expr),
}

/// Typed buffer/struct/arena memory access expression or lvalue.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemAccess {
    pub base: String,
    pub steps: Vec<AccessStep>,
    pub is_be: bool,
    pub line: usize,
}

/// Expression AST.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Num {
        value: i128,
        line: usize,
    },
    Ident {
        name: String,
        line: usize,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
        line: usize,
    },
    BinOp {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
        line: usize,
    },
    Mem(MemAccess),
    ResultOk {
        inner: Box<Expr>,
        line: usize,
    },
    ResultErr {
        inner: Box<Expr>,
        line: usize,
    },
    CallSw {
        callee: String,
        args: Vec<Expr>,
        line: usize,
    },
    CallBuiltin {
        callee: String,
        args: Vec<Expr>,
        line: usize,
    },
}

impl Expr {
    pub fn line(&self) -> usize {
        match self {
            Self::Num { line, .. }
            | Self::Ident { line, .. }
            | Self::Unary { line, .. }
            | Self::BinOp { line, .. }
            | Self::ResultOk { line, .. }
            | Self::ResultErr { line, .. }
            | Self::CallSw { line, .. }
            | Self::CallBuiltin { line, .. } => *line,
            Self::Mem(m) => m.line,
        }
    }
}

/// Pattern in a `match` arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MatchPattern {
    Values(Vec<i128>),
    Wildcard,
}

/// One arm of a `match` statement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArm {
    pub pattern: MatchPattern,
    pub body: Vec<Stmt>,
    pub line: usize,
}

/// Statement AST.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stmt {
    Let {
        name: String,
        is_mut: bool,
        init: Expr,
        line: usize,
    },
    Assign {
        name: String,
        value: Expr,
        line: usize,
    },
    Store {
        target: MemAccess,
        value: Expr,
        line: usize,
    },
    If {
        cond: Expr,
        then_stmts: Vec<Stmt>,
        else_stmts: Vec<Stmt>,
        line: usize,
    },
    For {
        iter_name: String,
        count_expr: Expr,
        body: Vec<Stmt>,
        line: usize,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
        line: usize,
    },
    Return {
        expr: Expr,
        line: usize,
    },
    ExprCall {
        expr: Expr,
        line: usize,
    },
}

/// Parsed function definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FunctionDef {
    pub name: String,
    pub params: Vec<ParamDef>,
    pub ret_type: RetType,
    pub pres: Vec<PreDirective>,
    pub body: Vec<Stmt>,
    pub line: usize,
}

/// Bare enum variant lookup entry (detects ambiguous unqualified variants across enums).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BareVariant {
    Unique(i128),
    Ambiguous,
}

/// Complete parsed Noble Core module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreModule {
    pub consts: BTreeMap<String, i128>,
    pub enums: BTreeMap<String, EnumDef>,
    pub bare_variants: BTreeMap<String, BareVariant>,
    pub structs: BTreeMap<String, StructDef>,
    pub imports: BTreeMap<String, ImportDef>,
    pub function: FunctionDef,
}

/// Convert a signed/unsigned `i128` constant to its canonical 64-bit two's-complement bit pattern.
pub fn to_u64_bits(v: i128) -> u64 {
    (v as i64) as u64
}

fn is_forbidden_non_pod(name: &str) -> bool {
    matches!(
        name,
        "ptr" | "raw_ptr" | "mut_ptr" | "ref" | "box" | "Box" | "gc_ref" | "closure" | "dyn" | "String" | "Vec"
    )
}

fn blake3_domain_bytes(domain: &str, payload: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(payload);
    hasher.finalize().to_hex().to_string()
}

// ============================================================================
// 1. Tokenizer
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokenKind {
    Kw(String),
    Ident(String),
    At(String),
    Str(String),
    Num(i128),
    Op(String),
    Punc(char),
    Eof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Token {
    kind: TokenKind,
    line: usize,
}

impl Token {
    fn is_kw(&self, kw: &str) -> bool {
        matches!(&self.kind, TokenKind::Kw(s) if s == kw)
    }

    fn is_op(&self, op: &str) -> bool {
        matches!(&self.kind, TokenKind::Op(s) if s == op)
    }

    fn is_punc(&self, ch: char) -> bool {
        matches!(self.kind, TokenKind::Punc(c) if c == ch)
    }

    fn is_at(&self, name: &str) -> bool {
        matches!(&self.kind, TokenKind::At(s) if s == name)
    }

    fn display_text(&self) -> String {
        match &self.kind {
            TokenKind::Kw(s) | TokenKind::Ident(s) | TokenKind::Op(s) => s.clone(),
            TokenKind::At(s) => format!("@{s}"),
            TokenKind::Str(s) => format!("\"{s}\""),
            TokenKind::Num(v) => v.to_string(),
            TokenKind::Punc(c) => c.to_string(),
            TokenKind::Eof => "<eof>".to_string(),
        }
    }
}

fn is_keyword(word: &str) -> bool {
    matches!(
        word,
        "const"
            | "enum"
            | "struct"
            | "pod"
            | "import"
            | "from"
            | "fn"
            | "buf"
            | "let"
            | "mut"
            | "if"
            | "else"
            | "for"
            | "in"
            | "match"
            | "return"
            | "call_sw"
            | "call"
            | "Ok"
            | "Err"
            | "Result"
            | "Arena"
            | "sizeof"
            | "offsetof"
            | "while"
            | "loop"
            | "true"
            | "false"
            | "_"
    )
}

fn tokenize(source: &str) -> Result<Vec<Token>, CoreError> {
    let bytes = source.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut tokens = Vec::new();

    while i < n {
        let ch = bytes[i];
        if ch == b' ' || ch == b'\t' || ch == b'\r' {
            i += 1;
            continue;
        }
        if ch == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if ch == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if ch == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            let start_line = line;
            i += 2;
            let mut closed = false;
            while i + 1 < n {
                if bytes[i] == b'\n' {
                    line += 1;
                }
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(start_line),
                    "unterminated block comment",
                ));
            }
            continue;
        }

        // String literal `"..."`
        if ch == b'"' {
            let start_line = line;
            i += 1;
            let start = i;
            while i < n && bytes[i] != b'"' {
                if bytes[i] == b'\n' {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(start_line),
                        "unterminated string literal before newline",
                    ));
                }
                i += 1;
            }
            if i >= n {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(start_line),
                    "unterminated string literal",
                ));
            }
            let content = source[start..i].to_string();
            i += 1;
            tokens.push(Token {
                kind: TokenKind::Str(content),
                line: start_line,
            });
            continue;
        }

        // Directive or callee symbol `@name`
        if ch == b'@' {
            let start = i + 1;
            let mut j = start;
            while j < n && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            if j == start {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(line),
                    "expected identifier after '@'",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::At(source[start..j].to_string()),
                line,
            });
            i = j;
            continue;
        }

        // Two-character operators
        if i + 1 < n {
            let two = &source[i..i + 2];
            if matches!(
                two,
                "->" | "=>"
                    | "::"
                    | ".."
                    | "=="
                    | "!="
                    | "<="
                    | ">="
                    | "<<"
                    | ">>"
                    | "&&"
                    | "||"
                    | "+="
                    | "-="
            ) {
                tokens.push(Token {
                    kind: TokenKind::Op(two.to_string()),
                    line,
                });
                i += 2;
                continue;
            }
        }

        // Single-character punctuation / operators
        if matches!(
            ch,
            b'{' | b'}'
                | b'('
                | b')'
                | b'['
                | b']'
                | b','
                | b':'
                | b';'
                | b'.'
                | b'+'
                | b'-'
                | b'*'
                | b'&'
                | b'|'
                | b'^'
                | b'<'
                | b'>'
                | b'='
                | b'!'
                | b'~'
        ) {
            tokens.push(Token {
                kind: TokenKind::Punc(ch as char),
                line,
            });
            i += 1;
            continue;
        }

        // Numeric literal (decimal or 0x hex, with optional `_` separators)
        if ch.is_ascii_digit() {
            let start = i;
            let val: i128 = if ch == b'0' && i + 1 < n && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                i += 2;
                let hex_start = i;
                while i < n && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                }
                let clean: String = source[hex_start..i].chars().filter(|&c| c != '_').collect();
                if clean.is_empty() {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(line),
                        format!("invalid hex literal '{}'", &source[start..i]),
                    ));
                }
                let parsed = u64::from_str_radix(&clean, 16).map_err(|e| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(line),
                        format!("invalid hex literal '{}': {e}", &source[start..i]),
                    )
                })?;
                i128::from(parsed)
            } else {
                while i < n && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
                let clean: String = source[start..i].chars().filter(|&c| c != '_').collect();
                let parsed = clean.parse::<u64>().map_err(|e| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(line),
                        format!("invalid decimal literal '{}': {e}", &source[start..i]),
                    )
                })?;
                i128::from(parsed)
            };
            tokens.push(Token {
                kind: TokenKind::Num(val),
                line,
            });
            continue;
        }

        // SSA-style `%ident`
        if ch == b'%' {
            let start = i + 1;
            let mut j = start;
            while j < n && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            if j == start {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(line),
                    "expected identifier after '%'",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::Ident(source[start..j].to_string()),
                line,
            });
            i = j;
            continue;
        }

        // Standard identifier or keyword
        if ch.is_ascii_alphabetic() || ch == b'_' {
            let start = i;
            let mut j = start;
            while j < n && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            let word = &source[start..j];
            let kind = if is_keyword(word) {
                TokenKind::Kw(word.to_string())
            } else {
                TokenKind::Ident(word.to_string())
            };
            tokens.push(Token { kind, line });
            i = j;
            continue;
        }

        return Err(CoreError::new(
            CoreErrorCode::Parse,
            Some(line),
            format!("unexpected character '{}'", ch as char),
        ));
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        line,
    });
    Ok(tokens)
}

// ============================================================================
// 2. Recursive-Descent Parser & Packed Layout Resolver
// ============================================================================

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    nesting: usize,
    consts: BTreeMap<String, i128>,
    enums: BTreeMap<String, EnumDef>,
    bare_variants: BTreeMap<String, BareVariant>,
    structs: BTreeMap<String, StructDef>,
    imports: BTreeMap<String, ImportDef>,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            nesting: 0,
            consts: BTreeMap::new(),
            enums: BTreeMap::new(),
            bare_variants: BTreeMap::new(),
            structs: BTreeMap::new(),
            imports: BTreeMap::new(),
        }
    }

    fn peek(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| &self.tokens[self.tokens.len() - 1])
    }

    fn next_tok(&mut self) -> Token {
        let idx = self.pos.min(self.tokens.len() - 1);
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        self.tokens[idx].clone()
    }

    fn expect_punc(&mut self, expected: char) -> Result<Token, CoreError> {
        let t = self.next_tok();
        if t.is_punc(expected) {
            Ok(t)
        } else {
            Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(t.line),
                format!("expected '{expected}', got '{}'", t.display_text()),
            ))
        }
    }

    fn expect_op(&mut self, expected: &str) -> Result<Token, CoreError> {
        let t = self.next_tok();
        if t.is_op(expected) {
            Ok(t)
        } else {
            Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(t.line),
                format!("expected '{expected}', got '{}'", t.display_text()),
            ))
        }
    }

    fn expect_kw(&mut self, expected: &str) -> Result<Token, CoreError> {
        let t = self.next_tok();
        if t.is_kw(expected) {
            Ok(t)
        } else {
            Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(t.line),
                format!("expected '{expected}', got '{}'", t.display_text()),
            ))
        }
    }

    fn expect_ident(&mut self) -> Result<(String, usize), CoreError> {
        let t = self.next_tok();
        match t.kind {
            TokenKind::Ident(s) => Ok((s, t.line)),
            _ => Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(t.line),
                format!("expected identifier, got '{}'", t.display_text()),
            )),
        }
    }

    fn expect_at_ident(&mut self) -> Result<(String, usize), CoreError> {
        let t = self.next_tok();
        match t.kind {
            TokenKind::At(s) => Ok((s, t.line)),
            _ => Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(t.line),
                format!("expected '@callee', got '{}'", t.display_text()),
            )),
        }
    }

    fn enter_nesting(&mut self, line: usize) -> Result<(), CoreError> {
        if self.nesting >= MAX_CORE_NESTING_DEPTH {
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(line),
                format!("nesting depth exceeds maximum {MAX_CORE_NESTING_DEPTH}"),
            ));
        }
        self.nesting += 1;
        Ok(())
    }

    fn leave_nesting(&mut self) {
        self.nesting = self.nesting.saturating_sub(1);
    }

    fn resolve_const_symbol(&self, name: &str, line: usize) -> Result<Option<i128>, CoreError> {
        if let Some(&v) = self.consts.get(name) {
            return Ok(Some(v));
        }
        if let Some(entry) = self.bare_variants.get(name) {
            return match entry {
                BareVariant::Unique(v) => Ok(Some(*v)),
                BareVariant::Ambiguous => Err(CoreError::new(
                    CoreErrorCode::UnknownIdent,
                    Some(line),
                    format!("ambiguous enum variant '{name}'; qualify as EnumName::{name}"),
                )),
            };
        }
        Ok(None)
    }

    fn parse_const_expr(&mut self) -> Result<i128, CoreError> {
        self.parse_const_bitor()
    }

    fn parse_const_bitor(&mut self) -> Result<i128, CoreError> {
        let mut left = self.parse_const_bitxor()?;
        while self.peek().is_punc('|') {
            self.next_tok();
            left |= self.parse_const_bitxor()?;
        }
        Ok(left)
    }

    fn parse_const_bitxor(&mut self) -> Result<i128, CoreError> {
        let mut left = self.parse_const_bitand()?;
        while self.peek().is_punc('^') {
            self.next_tok();
            left ^= self.parse_const_bitand()?;
        }
        Ok(left)
    }

    fn parse_const_bitand(&mut self) -> Result<i128, CoreError> {
        let mut left = self.parse_const_shift()?;
        while self.peek().is_punc('&') {
            self.next_tok();
            left &= self.parse_const_shift()?;
        }
        Ok(left)
    }

    fn parse_const_shift(&mut self) -> Result<i128, CoreError> {
        let mut left = self.parse_const_add()?;
        while self.peek().is_op("<<") || self.peek().is_op(">>") {
            let op = self.next_tok();
            let right = self.parse_const_add()?;
            let sh = u32::try_from(right).map_err(|_| {
                CoreError::new(
                    CoreErrorCode::Parse,
                    Some(op.line),
                    format!("invalid constant shift amount {right}"),
                )
            })?;
            if sh >= 64 {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(op.line),
                    format!("constant shift amount {sh} must be < 64"),
                ));
            }
            if op.is_op("<<") {
                left = i128::from(to_u64_bits(left).wrapping_shl(sh));
            } else {
                left = i128::from(to_u64_bits(left).wrapping_shr(sh));
            }
        }
        Ok(left)
    }

    fn parse_const_add(&mut self) -> Result<i128, CoreError> {
        let mut left = self.parse_const_mul()?;
        while self.peek().is_punc('+') || self.peek().is_punc('-') {
            let op = self.next_tok();
            let right = self.parse_const_mul()?;
            if op.is_punc('+') {
                left = left.checked_add(right).ok_or_else(|| {
                    CoreError::new(CoreErrorCode::Parse, Some(op.line), "constant addition overflow")
                })?;
            } else {
                left = left.checked_sub(right).ok_or_else(|| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(op.line),
                        "constant subtraction overflow",
                    )
                })?;
            }
        }
        Ok(left)
    }

    fn parse_const_mul(&mut self) -> Result<i128, CoreError> {
        let mut left = self.parse_const_unary()?;
        while self.peek().is_punc('*') {
            let op = self.next_tok();
            let right = self.parse_const_unary()?;
            left = left.checked_mul(right).ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::Parse,
                    Some(op.line),
                    "constant multiplication overflow",
                )
            })?;
        }
        Ok(left)
    }

    fn parse_const_unary(&mut self) -> Result<i128, CoreError> {
        let t = self.peek().clone();
        if t.is_punc('-') {
            self.next_tok();
            let inner = self.parse_const_unary()?;
            return inner.checked_neg().ok_or_else(|| {
                CoreError::new(CoreErrorCode::Parse, Some(t.line), "constant negation overflow")
            });
        }
        if t.is_punc('~') {
            self.next_tok();
            let inner = self.parse_const_unary()?;
            return Ok(i128::from(!to_u64_bits(inner)));
        }
        if t.is_punc('(') {
            self.next_tok();
            let v = self.parse_const_expr()?;
            self.expect_punc(')')?;
            return Ok(v);
        }
        if t.is_kw("sizeof") {
            self.next_tok();
            self.expect_punc('(')?;
            let (ty_name, ty_line) = self.expect_ident()?;
            self.expect_punc(')')?;
            if let Some(p) = PrimType::from_name(&ty_name) {
                return Ok(p.byte_size() as i128);
            }
            if let Some(st) = self.structs.get(&ty_name) {
                return Ok(st.size as i128);
            }
            return Err(CoreError::new(
                CoreErrorCode::UnknownIdent,
                Some(ty_line),
                format!("unknown type '{ty_name}' in sizeof()"),
            ));
        }
        if t.is_kw("offsetof") {
            self.next_tok();
            self.expect_punc('(')?;
            let (st_name, st_line) = self.expect_ident()?;
            self.expect_punc(',')?;
            let (f_name, _) = self.expect_ident()?;
            self.expect_punc(')')?;
            let st = self.structs.get(&st_name).ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::UnknownIdent,
                    Some(st_line),
                    format!("unknown struct '{st_name}' in offsetof()"),
                )
            })?;
            let f = st.field(&f_name).ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::UnknownIdent,
                    Some(st_line),
                    format!("unknown field '{st_name}.{f_name}' in offsetof()"),
                )
            })?;
            return Ok(f.offset as i128);
        }
        if let TokenKind::Num(v) = t.kind {
            self.next_tok();
            return Ok(v);
        }
        if let TokenKind::Ident(name) = t.kind {
            self.next_tok();
            if self.peek().is_op("::") {
                self.next_tok();
                let (variant, v_line) = self.expect_ident()?;
                let en = self.enums.get(&name).ok_or_else(|| {
                    CoreError::new(
                        CoreErrorCode::UnknownIdent,
                        Some(t.line),
                        format!("unknown enum '{name}'"),
                    )
                })?;
                let val = en.variants.get(&variant).copied().ok_or_else(|| {
                    CoreError::new(
                        CoreErrorCode::UnknownIdent,
                        Some(v_line),
                        format!("unknown enum variant '{name}::{variant}'"),
                    )
                })?;
                return Ok(val);
            }
            if let Some(val) = self.resolve_const_symbol(&name, t.line)? {
                return Ok(val);
            }
            return Err(CoreError::new(
                CoreErrorCode::UnknownIdent,
                Some(t.line),
                format!("unknown constant '{name}'"),
            ));
        }
        Err(CoreError::new(
            CoreErrorCode::Parse,
            Some(t.line),
            format!("expected constant expression, got '{}'", t.display_text()),
        ))
    }

    fn parse_field_type(&mut self, struct_name: &str, field_name: &str) -> Result<FieldType, CoreError> {
        let t = self.peek().clone();
        if t.is_punc('*') || t.is_punc('&') {
            return Err(CoreError::new(
                CoreErrorCode::NonPod,
                Some(t.line),
                format!(
                    "struct '{struct_name}' field '{field_name}' uses forbidden pointer/reference type"
                ),
            ));
        }
        // `Arena<ElemType, N>`
        if t.is_kw("Arena") {
            self.next_tok();
            self.expect_punc('<')?;
            let elem = self.parse_field_type(struct_name, field_name)?;
            self.expect_punc(',')?;
            let count_raw = self.parse_const_expr()?;
            self.expect_punc('>')?;
            let count = usize::try_from(count_raw).unwrap_or(0);
            if count == 0 || count > MAX_ARENA_ELEMS {
                return Err(CoreError::new(
                    CoreErrorCode::OobArena,
                    Some(t.line),
                    format!(
                        "Arena count {count_raw} in '{struct_name}.{field_name}' outside 1..={MAX_ARENA_ELEMS}"
                    ),
                ));
            }
            let stride = elem.byte_size();
            let size = stride.checked_mul(count).ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::OobArena,
                    Some(t.line),
                    format!("Arena byte size overflow in '{struct_name}.{field_name}'"),
                )
            })?;
            return Ok(FieldType::Arena {
                elem: Box::new(elem),
                count,
                stride,
                size,
                is_arena_syntax: true,
            });
        }
        // `[ElemType; N]`
        if t.is_punc('[') {
            self.next_tok();
            let elem = self.parse_field_type(struct_name, field_name)?;
            self.expect_punc(';')?;
            let count_raw = self.parse_const_expr()?;
            self.expect_punc(']')?;
            let count = usize::try_from(count_raw).unwrap_or(0);
            if count == 0 || count > MAX_ARENA_ELEMS {
                return Err(CoreError::new(
                    CoreErrorCode::OobArena,
                    Some(t.line),
                    format!(
                        "array count {count_raw} in '{struct_name}.{field_name}' outside 1..={MAX_ARENA_ELEMS}"
                    ),
                ));
            }
            let stride = elem.byte_size();
            let size = stride.checked_mul(count).ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::OobArena,
                    Some(t.line),
                    format!("array byte size overflow in '{struct_name}.{field_name}'"),
                )
            })?;
            return Ok(FieldType::Arena {
                elem: Box::new(elem),
                count,
                stride,
                size,
                is_arena_syntax: false,
            });
        }

        let (ty_name, ty_line) = self.expect_ident()?;
        if is_forbidden_non_pod(&ty_name) {
            return Err(CoreError::new(
                CoreErrorCode::NonPod,
                Some(ty_line),
                format!(
                    "struct '{struct_name}' field '{field_name}' uses forbidden non-POD type '{ty_name}'"
                ),
            ));
        }
        if let Some(p) = PrimType::from_name(&ty_name) {
            return Ok(FieldType::Prim(p));
        }
        if let Some(st) = self.structs.get(&ty_name) {
            return Ok(FieldType::Struct {
                name: st.name.clone(),
                size: st.size,
            });
        }
        Err(CoreError::new(
            CoreErrorCode::UnknownIdent,
            Some(ty_line),
            format!("unknown field type '{ty_name}' in '{struct_name}.{field_name}'"),
        ))
    }

    fn parse_arg_ref(&mut self) -> Result<ArgRef, CoreError> {
        let t = self.peek().clone();
        if let TokenKind::Num(v) = t.kind {
            self.next_tok();
            let idx = usize::try_from(v).map_err(|_| {
                CoreError::new(
                    CoreErrorCode::Parse,
                    Some(t.line),
                    format!("invalid @pre arg index {v}"),
                )
            })?;
            return Ok(ArgRef::Index(idx));
        }
        let (name, _) = self.expect_ident()?;
        Ok(ArgRef::Name(name))
    }

    fn parse_pre_directive(&mut self) -> Result<PreDirective, CoreError> {
        let at_tok = self.next_tok();
        if !at_tok.is_at("pre") {
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(at_tok.line),
                format!("expected '@pre', got '{}'", at_tok.display_text()),
            ));
        }
        let (kind, kind_line) = self.expect_ident()?;
        match kind.as_str() {
            "writable_const" => {
                let arg = self.parse_arg_ref()?;
                let bytes_raw = self.parse_const_expr()?;
                let bytes = u64::try_from(bytes_raw).map_err(|_| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(kind_line),
                        format!("invalid @pre writable_const bytes {bytes_raw}"),
                    )
                })?;
                Ok(PreDirective::WritableConst {
                    arg,
                    bytes,
                    line: at_tok.line,
                })
            }
            "readable_const" => {
                let arg = self.parse_arg_ref()?;
                let bytes_raw = self.parse_const_expr()?;
                let bytes = u64::try_from(bytes_raw).map_err(|_| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(kind_line),
                        format!("invalid @pre readable_const bytes {bytes_raw}"),
                    )
                })?;
                Ok(PreDirective::ReadableConst {
                    arg,
                    bytes,
                    line: at_tok.line,
                })
            }
            "arg_bounds" => {
                let arg = self.parse_arg_ref()?;
                let lo = self.parse_const_expr()?;
                let hi = self.parse_const_expr()?;
                Ok(PreDirective::ArgBounds {
                    arg,
                    lo,
                    hi,
                    line: at_tok.line,
                })
            }
            "readable_slice" => {
                let ptr_arg = self.parse_arg_ref()?;
                let len_arg = self.parse_arg_ref()?;
                let max_raw = self.parse_const_expr()?;
                let max_len = u64::try_from(max_raw).map_err(|_| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(kind_line),
                        format!("invalid @pre readable_slice max_len {max_raw}"),
                    )
                })?;
                Ok(PreDirective::ReadableSlice {
                    ptr_arg,
                    len_arg,
                    max_len,
                    line: at_tok.line,
                })
            }
            "writable_table" => {
                let ptr_arg = self.parse_arg_ref()?;
                let cap_arg = self.parse_arg_ref()?;
                let stride_raw = self.parse_const_expr()?;
                let max_cap_raw = self.parse_const_expr()?;
                let stride = u64::try_from(stride_raw).map_err(|_| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(kind_line),
                        format!("invalid @pre writable_table stride {stride_raw}"),
                    )
                })?;
                let max_cap = u64::try_from(max_cap_raw).map_err(|_| {
                    CoreError::new(
                        CoreErrorCode::Parse,
                        Some(kind_line),
                        format!("invalid @pre writable_table max_cap {max_cap_raw}"),
                    )
                })?;
                Ok(PreDirective::WritableTable {
                    ptr_arg,
                    cap_arg,
                    stride,
                    max_cap,
                    line: at_tok.line,
                })
            }
            "has_world_token" => {
                let tok = self.next_tok();
                if tok.is_kw("true") {
                    Ok(PreDirective::HasWorldToken {
                        value: true,
                        line: at_tok.line,
                    })
                } else if tok.is_kw("false") {
                    Ok(PreDirective::HasWorldToken {
                        value: false,
                        line: at_tok.line,
                    })
                } else {
                    Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(tok.line),
                        "expected 'true' or 'false' after @pre has_world_token",
                    ))
                }
            }
            other => Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(kind_line),
                format!("unsupported @pre directive '{other}'"),
            )),
        }
    }

    // ---- Expression Parser (Precedence Climbing) ----

    fn parse_expr(&mut self) -> Result<Expr, CoreError> {
        let line = self.peek().line;
        self.enter_nesting(line)?;
        let res = self.parse_log_or();
        self.leave_nesting();
        res
    }

    fn parse_log_or(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_log_and()?;
        while self.peek().is_op("||") {
            let line = self.next_tok().line;
            let right = self.parse_log_and()?;
            left = Expr::BinOp {
                op: BinOp::LogOr,
                left: Box::new(left),
                right: Box::new(right),
                line,
            };
        }
        Ok(left)
    }

    fn parse_log_and(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_bit_or()?;
        while self.peek().is_op("&&") {
            let line = self.next_tok().line;
            let right = self.parse_bit_or()?;
            left = Expr::BinOp {
                op: BinOp::LogAnd,
                left: Box::new(left),
                right: Box::new(right),
                line,
            };
        }
        Ok(left)
    }

    fn parse_bit_or(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_bit_xor()?;
        while self.peek().is_punc('|') {
            let line = self.next_tok().line;
            let right = self.parse_bit_xor()?;
            left = Expr::BinOp {
                op: BinOp::BitOr,
                left: Box::new(left),
                right: Box::new(right),
                line,
            };
        }
        Ok(left)
    }

    fn parse_bit_xor(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_bit_and()?;
        while self.peek().is_punc('^') {
            let line = self.next_tok().line;
            let right = self.parse_bit_and()?;
            left = Expr::BinOp {
                op: BinOp::BitXor,
                left: Box::new(left),
                right: Box::new(right),
                line,
            };
        }
        Ok(left)
    }

    fn parse_bit_and(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_eq()?;
        while self.peek().is_punc('&') {
            let line = self.next_tok().line;
            let right = self.parse_eq()?;
            left = Expr::BinOp {
                op: BinOp::BitAnd,
                left: Box::new(left),
                right: Box::new(right),
                line,
            };
        }
        Ok(left)
    }

    fn parse_eq(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_rel()?;
        while self.peek().is_op("==") || self.peek().is_op("!=") {
            let tok = self.next_tok();
            let op = if tok.is_op("==") { BinOp::Eq } else { BinOp::Ne };
            let right = self.parse_rel()?;
            left = Expr::BinOp {
                op,
                left: Box::new(left),
                right: Box::new(right),
                line: tok.line,
            };
        }
        Ok(left)
    }

    fn parse_rel(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_shift()?;
        while self.peek().is_punc('<')
            || self.peek().is_op("<=")
            || self.peek().is_punc('>')
            || self.peek().is_op(">=")
        {
            let tok = self.next_tok();
            let op = if tok.is_punc('<') {
                BinOp::Lt
            } else if tok.is_op("<=") {
                BinOp::Le
            } else if tok.is_punc('>') {
                BinOp::Gt
            } else {
                BinOp::Ge
            };
            let right = self.parse_shift()?;
            left = Expr::BinOp {
                op,
                left: Box::new(left),
                right: Box::new(right),
                line: tok.line,
            };
        }
        Ok(left)
    }

    fn parse_shift(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_add()?;
        while self.peek().is_op("<<") || self.peek().is_op(">>") {
            let tok = self.next_tok();
            let op = if tok.is_op("<<") {
                BinOp::Shl
            } else {
                BinOp::Shr
            };
            let right = self.parse_add()?;
            left = Expr::BinOp {
                op,
                left: Box::new(left),
                right: Box::new(right),
                line: tok.line,
            };
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_mul()?;
        while self.peek().is_punc('+') || self.peek().is_punc('-') {
            let tok = self.next_tok();
            let op = if tok.is_punc('+') {
                BinOp::Add
            } else {
                BinOp::Sub
            };
            let right = self.parse_mul()?;
            left = Expr::BinOp {
                op,
                left: Box::new(left),
                right: Box::new(right),
                line: tok.line,
            };
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, CoreError> {
        let mut left = self.parse_unary()?;
        while self.peek().is_punc('*') {
            let line = self.next_tok().line;
            let right = self.parse_unary()?;
            left = Expr::BinOp {
                op: BinOp::Mul,
                left: Box::new(left),
                right: Box::new(right),
                line,
            };
        }
        Ok(left)
    }

    fn parse_access_chain(
        &mut self,
        base: String,
        is_be: bool,
        line: usize,
    ) -> Result<MemAccess, CoreError> {
        let mut steps = Vec::new();
        while self.peek().is_punc('.') || self.peek().is_punc('[') {
            if self.peek().is_punc('.') {
                self.next_tok();
                let (field, _) = self.expect_ident()?;
                steps.push(AccessStep::Field(field));
            } else {
                self.next_tok();
                let idx_expr = self.parse_expr()?;
                self.expect_punc(']')?;
                steps.push(AccessStep::Index(idx_expr));
            }
        }
        Ok(MemAccess {
            base,
            steps,
            is_be,
            line,
        })
    }

    fn parse_unary(&mut self) -> Result<Expr, CoreError> {
        let t = self.peek().clone();
        if t.is_punc('-') || t.is_punc('~') || t.is_punc('!') {
            self.next_tok();
            let inner = self.parse_unary()?;
            if t.is_punc('-') {
                if let Expr::Num { value, .. } = inner {
                    let neg = value.checked_neg().ok_or_else(|| {
                        CoreError::new(
                            CoreErrorCode::Parse,
                            Some(t.line),
                            "integer literal negation overflow",
                        )
                    })?;
                    return Ok(Expr::Num {
                        value: neg,
                        line: t.line,
                    });
                }
            }
            let op = if t.is_punc('-') {
                UnaryOp::Neg
            } else if t.is_punc('~') {
                UnaryOp::BitNot
            } else {
                UnaryOp::LogNot
            };
            return Ok(Expr::Unary {
                op,
                expr: Box::new(inner),
                line: t.line,
            });
        }
        if t.is_at("be") {
            self.next_tok();
            let (base, base_line) = self.expect_ident()?;
            let mem = self.parse_access_chain(base, true, t.line)?;
            if mem.steps.is_empty() {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(base_line),
                    "expected field or index access after '@be <buf>'",
                ));
            }
            return Ok(Expr::Mem(mem));
        }
        self.parse_primary()
    }

    fn parse_call_args(&mut self) -> Result<Vec<Expr>, CoreError> {
        self.expect_punc('(')?;
        let mut args = Vec::new();
        while !self.peek().is_punc(')') && !matches!(self.peek().kind, TokenKind::Eof) {
            args.push(self.parse_expr()?);
            if self.peek().is_punc(',') {
                self.next_tok();
            } else {
                break;
            }
        }
        self.expect_punc(')')?;
        Ok(args)
    }

    fn parse_primary(&mut self) -> Result<Expr, CoreError> {
        let t = self.peek().clone();
        if t.is_punc('(') {
            self.next_tok();
            let inner = self.parse_expr()?;
            self.expect_punc(')')?;
            return Ok(inner);
        }
        if let TokenKind::Num(value) = t.kind {
            self.next_tok();
            return Ok(Expr::Num {
                value,
                line: t.line,
            });
        }
        if t.is_kw("Ok") {
            self.next_tok();
            self.expect_punc('(')?;
            let inner = self.parse_expr()?;
            self.expect_punc(')')?;
            return Ok(Expr::ResultOk {
                inner: Box::new(inner),
                line: t.line,
            });
        }
        if t.is_kw("Err") {
            self.next_tok();
            self.expect_punc('(')?;
            let inner = self.parse_expr()?;
            self.expect_punc(')')?;
            return Ok(Expr::ResultErr {
                inner: Box::new(inner),
                line: t.line,
            });
        }
        if t.is_kw("call_sw") {
            self.next_tok();
            let (callee, _) = self.expect_at_ident()?;
            let args = self.parse_call_args()?;
            return Ok(Expr::CallSw {
                callee,
                args,
                line: t.line,
            });
        }
        if t.is_kw("call") {
            self.next_tok();
            let (callee, _) = self.expect_at_ident()?;
            let args = self.parse_call_args()?;
            return Ok(Expr::CallBuiltin {
                callee,
                args,
                line: t.line,
            });
        }
        if t.is_kw("sizeof") {
            self.next_tok();
            self.expect_punc('(')?;
            let (ty_name, ty_line) = self.expect_ident()?;
            self.expect_punc(')')?;
            if let Some(p) = PrimType::from_name(&ty_name) {
                return Ok(Expr::Num {
                    value: p.byte_size() as i128,
                    line: t.line,
                });
            }
            if let Some(st) = self.structs.get(&ty_name) {
                return Ok(Expr::Num {
                    value: st.size as i128,
                    line: t.line,
                });
            }
            return Err(CoreError::new(
                CoreErrorCode::UnknownIdent,
                Some(ty_line),
                format!("unknown type '{ty_name}' in sizeof()"),
            ));
        }
        if t.is_kw("offsetof") {
            self.next_tok();
            self.expect_punc('(')?;
            let (st_name, st_line) = self.expect_ident()?;
            self.expect_punc(',')?;
            let (f_name, _) = self.expect_ident()?;
            self.expect_punc(')')?;
            let st = self.structs.get(&st_name).ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::UnknownIdent,
                    Some(st_line),
                    format!("unknown struct '{st_name}' in offsetof()"),
                )
            })?;
            let f = st.field(&f_name).ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::UnknownIdent,
                    Some(st_line),
                    format!("unknown field '{st_name}.{f_name}' in offsetof()"),
                )
            })?;
            return Ok(Expr::Num {
                value: f.offset as i128,
                line: t.line,
            });
        }
        if let TokenKind::Ident(name) = t.kind {
            self.next_tok();
            if self.peek().is_op("::") {
                self.next_tok();
                let (variant, v_line) = self.expect_ident()?;
                let en = self.enums.get(&name).ok_or_else(|| {
                    CoreError::new(
                        CoreErrorCode::UnknownIdent,
                        Some(t.line),
                        format!("unknown enum '{name}'"),
                    )
                })?;
                let val = en.variants.get(&variant).copied().ok_or_else(|| {
                    CoreError::new(
                        CoreErrorCode::UnknownIdent,
                        Some(v_line),
                        format!("unknown enum variant '{name}::{variant}'"),
                    )
                })?;
                return Ok(Expr::Num {
                    value: val,
                    line: t.line,
                });
            }
            if self.peek().is_punc('.') || self.peek().is_punc('[') {
                let mem = self.parse_access_chain(name, false, t.line)?;
                return Ok(Expr::Mem(mem));
            }
            return Ok(Expr::Ident {
                name,
                line: t.line,
            });
        }
        Err(CoreError::new(
            CoreErrorCode::Parse,
            Some(t.line),
            format!("unexpected token '{}' in expression", t.display_text()),
        ))
    }

    // ---- Statement Parser ----

    fn parse_block(&mut self) -> Result<Vec<Stmt>, CoreError> {
        let open = self.expect_punc('{')?;
        self.enter_nesting(open.line)?;
        let mut stmts = Vec::new();
        while !self.peek().is_punc('}') && !matches!(self.peek().kind, TokenKind::Eof) {
            match self.parse_stmt() {
                Ok(stmt) => stmts.push(stmt),
                Err(e) => {
                    self.leave_nesting();
                    return Err(e);
                }
            }
        }
        self.leave_nesting();
        self.expect_punc('}')?;
        Ok(stmts)
    }

    fn parse_match_stmt(&mut self, line: usize) -> Result<Stmt, CoreError> {
        let scrutinee = if self.peek().is_punc('(') {
            self.next_tok();
            let e = self.parse_expr()?;
            self.expect_punc(')')?;
            e
        } else {
            self.parse_expr()?
        };
        self.expect_punc('{')?;
        self.enter_nesting(line)?;
        let mut arms = Vec::new();
        let mut seen_values = BTreeSet::new();
        let mut seen_wildcard = false;

        while !self.peek().is_punc('}') && !matches!(self.peek().kind, TokenKind::Eof) {
            let arm_line = self.peek().line;
            if seen_wildcard {
                self.leave_nesting();
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(arm_line),
                    "wildcard '_' arm must be the last arm in 'match'",
                ));
            }
            let pattern = if self.peek().is_kw("_") {
                self.next_tok();
                seen_wildcard = true;
                MatchPattern::Wildcard
            } else {
                let mut vals = Vec::new();
                loop {
                    let val = match self.parse_const_bitxor() {
                        Ok(v) => v,
                        Err(e) => {
                            self.leave_nesting();
                            return Err(e);
                        }
                    };
                    if !seen_values.insert(to_u64_bits(val)) {
                        self.leave_nesting();
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(arm_line),
                            format!("duplicate match arm value {val}"),
                        ));
                    }
                    vals.push(val);
                    if self.peek().is_punc('|') {
                        self.next_tok();
                    } else {
                        break;
                    }
                }
                MatchPattern::Values(vals)
            };

            if let Err(e) = self.expect_op("=>") {
                self.leave_nesting();
                return Err(e);
            }

            let body = if self.peek().is_punc('{') {
                match self.parse_block() {
                    Ok(b) => b,
                    Err(e) => {
                        self.leave_nesting();
                        return Err(e);
                    }
                }
            } else {
                let single = match self.parse_stmt() {
                    Ok(s) => s,
                    Err(e) => {
                        self.leave_nesting();
                        return Err(e);
                    }
                };
                vec![single]
            };

            if self.peek().is_punc(',') {
                self.next_tok();
            }

            arms.push(MatchArm {
                pattern,
                body,
                line: arm_line,
            });
        }

        self.leave_nesting();
        self.expect_punc('}')?;
        if arms.is_empty() {
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(line),
                "empty 'match' statement is forbidden",
            ));
        }
        Ok(Stmt::Match {
            scrutinee,
            arms,
            line,
        })
    }

    fn parse_stmt(&mut self) -> Result<Stmt, CoreError> {
        let t = self.peek().clone();
        if t.is_kw("while") || t.is_kw("loop") {
            return Err(CoreError::new(
                CoreErrorCode::UnboundedLoop,
                Some(t.line),
                format!(
                    "unbounded '{}' loop is forbidden in Noble Core; use bounded 'for i in 0..N {{ ... }}'",
                    t.display_text()
                ),
            ));
        }

        if t.is_kw("let") {
            self.next_tok();
            let is_mut = if self.peek().is_kw("mut") {
                self.next_tok();
                true
            } else {
                false
            };
            let (name, _) = self.expect_ident()?;
            if self.peek().is_punc(':') {
                self.next_tok();
                let _ = self.parse_type_annotation()?;
            }
            self.expect_punc('=')?;
            let init = self.parse_expr()?;
            self.expect_punc(';')?;
            return Ok(Stmt::Let {
                name,
                is_mut,
                init,
                line: t.line,
            });
        }

        if t.is_kw("if") {
            self.next_tok();
            let cond = if self.peek().is_punc('(') {
                self.next_tok();
                let c = self.parse_expr()?;
                self.expect_punc(')')?;
                c
            } else {
                self.parse_expr()?
            };
            let then_stmts = self.parse_block()?;
            let else_stmts = if self.peek().is_kw("else") {
                self.next_tok();
                if self.peek().is_kw("if") {
                    vec![self.parse_stmt()?]
                } else {
                    self.parse_block()?
                }
            } else {
                Vec::new()
            };
            return Ok(Stmt::If {
                cond,
                then_stmts,
                else_stmts,
                line: t.line,
            });
        }

        if t.is_kw("for") {
            self.next_tok();
            let (iter_name, _) = self.expect_ident()?;
            self.expect_kw("in")?;
            let start_val = self.parse_const_expr()?;
            if start_val != 0 {
                return Err(CoreError::new(
                    CoreErrorCode::UnboundedLoop,
                    Some(t.line),
                    format!("bounded 'for' loops must start at 0 (got {start_val})"),
                ));
            }
            self.expect_op("..")?;
            let count_expr = self.parse_expr()?;
            let body = self.parse_block()?;
            return Ok(Stmt::For {
                iter_name,
                count_expr,
                body,
                line: t.line,
            });
        }

        if t.is_kw("match") {
            self.next_tok();
            return self.parse_match_stmt(t.line);
        }

        if t.is_kw("return") {
            self.next_tok();
            let expr = self.parse_expr()?;
            self.expect_punc(';')?;
            return Ok(Stmt::Return { expr, line: t.line });
        }

        if t.is_kw("call_sw") || t.is_kw("call") {
            let expr = self.parse_primary()?;
            self.expect_punc(';')?;
            return Ok(Stmt::ExprCall { expr, line: t.line });
        }

        if t.is_at("be") {
            self.next_tok();
            let (base, base_line) = self.expect_ident()?;
            let target = self.parse_access_chain(base, true, t.line)?;
            if target.steps.is_empty() {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(base_line),
                    "expected field/index target after '@be <buf>'",
                ));
            }
            self.expect_punc('=')?;
            let value = self.parse_expr()?;
            self.expect_punc(';')?;
            return Ok(Stmt::Store {
                target,
                value,
                line: t.line,
            });
        }

        if let TokenKind::Ident(name) = t.kind {
            self.next_tok();
            if self.peek().is_punc('.') || self.peek().is_punc('[') {
                let target = self.parse_access_chain(name, false, t.line)?;
                let op_tok = self.next_tok();
                if op_tok.is_punc('=') {
                    let value = self.parse_expr()?;
                    self.expect_punc(';')?;
                    return Ok(Stmt::Store {
                        target,
                        value,
                        line: t.line,
                    });
                }
                if op_tok.is_op("+=") || op_tok.is_op("-=") {
                    let rhs = self.parse_expr()?;
                    self.expect_punc(';')?;
                    let bin = if op_tok.is_op("+=") {
                        BinOp::Add
                    } else {
                        BinOp::Sub
                    };
                    let value = Expr::BinOp {
                        op: bin,
                        left: Box::new(Expr::Mem(target.clone())),
                        right: Box::new(rhs),
                        line: t.line,
                    };
                    return Ok(Stmt::Store {
                        target,
                        value,
                        line: t.line,
                    });
                }
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(op_tok.line),
                    format!("expected '=', '+=', or '-=', got '{}'", op_tok.display_text()),
                ));
            }
            let op_tok = self.next_tok();
            if op_tok.is_punc('=') {
                let value = self.parse_expr()?;
                self.expect_punc(';')?;
                return Ok(Stmt::Assign {
                    name,
                    value,
                    line: t.line,
                });
            }
            if op_tok.is_op("+=") || op_tok.is_op("-=") {
                let rhs = self.parse_expr()?;
                self.expect_punc(';')?;
                let bin = if op_tok.is_op("+=") {
                    BinOp::Add
                } else {
                    BinOp::Sub
                };
                let value = Expr::BinOp {
                    op: bin,
                    left: Box::new(Expr::Ident {
                        name: name.clone(),
                        line: t.line,
                    }),
                    right: Box::new(rhs),
                    line: t.line,
                };
                return Ok(Stmt::Assign {
                    name,
                    value,
                    line: t.line,
                });
            }
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(op_tok.line),
                format!(
                    "expected '=', '+=', or '-=' after '{name}', got '{}'",
                    op_tok.display_text()
                ),
            ));
        }

        Err(CoreError::new(
            CoreErrorCode::Parse,
            Some(t.line),
            format!("unexpected token '{}' in statement", t.display_text()),
        ))
    }

    fn parse_type_annotation(&mut self) -> Result<RetType, CoreError> {
        let t = self.peek().clone();
        if t.is_kw("Result") {
            self.next_tok();
            self.expect_punc('<')?;
            let (ok_ty, ok_line) = self.expect_ident()?;
            self.expect_punc(',')?;
            let (err_ty, err_line) = self.expect_ident()?;
            self.expect_punc('>')?;
            if ok_ty != "i64" && ok_ty != "u64" {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(ok_line),
                    format!("Result Ok type must be i64/u64, got '{ok_ty}'"),
                ));
            }
            if err_ty != "i64" {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(err_line),
                    format!("Result Err type must be i64, got '{err_ty}'"),
                ));
            }
            return Ok(RetType::ResultI64);
        }
        let (ty_name, ty_line) = self.expect_ident()?;
        if ty_name != "i64" && ty_name != "u64" {
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(ty_line),
                format!("unsupported scalar type annotation '{ty_name}' (expected i64/u64)"),
            ));
        }
        Ok(RetType::I64)
    }

    fn parse_module(mut self) -> Result<CoreModule, CoreError> {
        let mut pending_pres = Vec::new();
        let mut functions = Vec::new();

        while !matches!(self.peek().kind, TokenKind::Eof) {
            let t = self.peek().clone();

            if t.is_kw("const") {
                self.next_tok();
                let (name, _) = self.expect_ident()?;
                if self.peek().is_punc(':') {
                    self.next_tok();
                    let _ = self.expect_ident()?;
                }
                self.expect_punc('=')?;
                let val = self.parse_const_expr()?;
                self.expect_punc(';')?;
                self.consts.insert(name, val);
                continue;
            }

            if t.is_kw("pod") {
                self.next_tok();
                continue;
            }

            if t.is_kw("import") {
                self.next_tok();
                let (alias, alias_line) = self.expect_at_ident()?;
                self.expect_kw("from")?;
                let hash_tok = self.next_tok();
                let hash = match hash_tok.kind {
                    TokenKind::Str(s) => s,
                    _ => {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(hash_tok.line),
                            format!(
                                "expected quoted BLAKE3 hash string after 'from', got '{}'",
                                hash_tok.display_text()
                            ),
                        ));
                    }
                };
                self.expect_punc(';')?;
                let trimmed = hash.trim();
                if trimmed.len() < 8
                    || trimmed.len() > 64
                    || !trimmed.bytes().all(|b| b.is_ascii_hexdigit())
                {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(hash_tok.line),
                        format!(
                            "invalid import BLAKE3 hash '{trimmed}' for '@{alias}' (expected 8..=64 hex chars)"
                        ),
                    ));
                }
                if self.imports.contains_key(&alias) {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(alias_line),
                        format!("duplicate import '@{alias}'"),
                    ));
                }
                self.imports.insert(
                    alias.clone(),
                    ImportDef {
                        alias,
                        hash: trimmed.to_ascii_lowercase(),
                        line: t.line,
                    },
                );
                continue;
            }

            if t.is_kw("enum") {
                self.next_tok();
                let (name, _) = self.expect_ident()?;
                self.expect_punc('{')?;
                let mut variants = BTreeMap::new();
                let mut variant_order = Vec::new();
                let mut next_val: i128 = 0;
                while !self.peek().is_punc('}') && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (vname, vline) = self.expect_ident()?;
                    let val = if self.peek().is_punc('=') {
                        self.next_tok();
                        self.parse_const_expr()?
                    } else {
                        next_val
                    };
                    if variants.insert(vname.clone(), val).is_some() {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(vline),
                            format!("duplicate enum variant '{name}::{vname}'"),
                        ));
                    }
                    variant_order.push((vname.clone(), val));
                    match self.bare_variants.get(&vname) {
                        Some(_) => {
                            self.bare_variants.insert(vname, BareVariant::Ambiguous);
                        }
                        None => {
                            self.bare_variants.insert(vname, BareVariant::Unique(val));
                        }
                    }
                    next_val = val.saturating_add(1);
                    if self.peek().is_punc(',') {
                        self.next_tok();
                    }
                }
                self.expect_punc('}')?;
                if self.peek().is_punc(';') {
                    self.next_tok();
                }
                self.enums.insert(
                    name.clone(),
                    EnumDef {
                        name,
                        variants,
                        variant_order,
                    },
                );
                continue;
            }

            if t.is_kw("struct") {
                self.next_tok();
                let (name, _) = self.expect_ident()?;
                self.expect_punc('{')?;
                let mut fields = Vec::new();
                let mut field_index = BTreeMap::new();
                let mut offset = 0usize;
                while !self.peek().is_punc('}') && !matches!(self.peek().kind, TokenKind::Eof) {
                    let (fname, fline) = self.expect_ident()?;
                    self.expect_punc(':')?;
                    let fty = self.parse_field_type(&name, &fname)?;
                    let fsize = fty.byte_size();
                    let next_off = offset.checked_add(fsize).ok_or_else(|| {
                        CoreError::new(
                            CoreErrorCode::OobArena,
                            Some(fline),
                            format!("struct '{name}' byte offset overflow"),
                        )
                    })?;
                    if field_index.insert(fname.clone(), fields.len()).is_some() {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(fline),
                            format!("duplicate field '{fname}' in struct '{name}'"),
                        ));
                    }
                    fields.push(StructField {
                        name: fname,
                        offset,
                        size: fsize,
                        ty: fty,
                    });
                    offset = next_off;
                    if self.peek().is_punc(',') {
                        self.next_tok();
                    }
                }
                self.expect_punc('}')?;
                if self.peek().is_punc(';') {
                    self.next_tok();
                }
                let mut layout_canon = format!("size={offset};");
                for f in &fields {
                    layout_canon.push_str(&format!("{}:{}:{};", f.offset, f.size, f.ty.type_text()));
                }
                let layout_blake3 = blake3_domain_bytes(CORE_LAYOUT_DOMAIN, layout_canon.as_bytes());
                self.structs.insert(
                    name.clone(),
                    StructDef {
                        name,
                        size: offset,
                        stride: offset,
                        fields,
                        field_index,
                        layout_blake3,
                    },
                );
                continue;
            }

            if t.is_at("pre") {
                pending_pres.push(self.parse_pre_directive()?);
                continue;
            }

            if t.is_kw("fn") {
                self.next_tok();
                let (fn_name, fn_line) = self.expect_ident()?;
                self.expect_punc('(')?;
                let mut params = Vec::new();
                let mut seen_params = BTreeSet::new();
                while !self.peek().is_punc(')') && !matches!(self.peek().kind, TokenKind::Eof) {
                    let is_buf = if self.peek().is_kw("buf") {
                        self.next_tok();
                        if self.peek().is_punc('.') {
                            self.next_tok();
                            let _ = self.expect_ident()?;
                        }
                        true
                    } else {
                        false
                    };
                    let (pname, pline) = self.expect_ident()?;
                    if !seen_params.insert(pname.clone()) {
                        return Err(CoreError::new(
                            CoreErrorCode::Parse,
                            Some(pline),
                            format!("duplicate parameter '{pname}' in fn '{fn_name}'"),
                        ));
                    }
                    let param_ty = if self.peek().is_punc(':') {
                        self.next_tok();
                        if is_buf {
                            ParamType::Field(self.parse_field_type(&fn_name, &pname)?)
                        } else {
                            let (ty_name, ty_line) = self.expect_ident()?;
                            if is_forbidden_non_pod(&ty_name) {
                                return Err(CoreError::new(
                                    CoreErrorCode::NonPod,
                                    Some(ty_line),
                                    format!(
                                        "parameter '{pname}' uses forbidden non-POD type '{ty_name}'"
                                    ),
                                ));
                            }
                            match ty_name.as_str() {
                                "i64" => ParamType::Field(FieldType::Prim(PrimType::I64)),
                                "u64" => ParamType::Field(FieldType::Prim(PrimType::U64)),
                                other => {
                                    return Err(CoreError::new(
                                        CoreErrorCode::Parse,
                                        Some(ty_line),
                                        format!(
                                            "StoreWorld scalar parameter '{pname}' must be i64/u64, got '{other}'"
                                        ),
                                    ));
                                }
                            }
                        }
                    } else if is_buf {
                        ParamType::RawBuf
                    } else {
                        ParamType::Field(FieldType::Prim(PrimType::I64))
                    };
                    let idx = params.len();
                    params.push(ParamDef {
                        name: pname,
                        is_buf,
                        ty: param_ty,
                        index: idx,
                    });
                    if self.peek().is_punc(',') {
                        self.next_tok();
                    }
                }
                self.expect_punc(')')?;
                self.expect_op("->")?;
                let ret_type = self.parse_type_annotation()?;
                if params.is_empty() || params.len() > 4 {
                    return Err(CoreError::new(
                        CoreErrorCode::Parse,
                        Some(fn_line),
                        format!(
                            "StoreWorld fn '{fn_name}' must have 1..=4 parameters (got {})",
                            params.len()
                        ),
                    ));
                }
                let body = self.parse_block()?;
                functions.push(FunctionDef {
                    name: fn_name,
                    params,
                    ret_type,
                    pres: std::mem::take(&mut pending_pres),
                    body,
                    line: fn_line,
                });
                continue;
            }

            return Err(CoreError::new(
                CoreErrorCode::Parse,
                Some(t.line),
                format!("unexpected top-level token '{}'", t.display_text()),
            ));
        }

        if functions.len() != 1 {
            return Err(CoreError::new(
                CoreErrorCode::Parse,
                None,
                format!(
                    "Noble Core StoreWorld module must contain exactly 1 function (found {})",
                    functions.len()
                ),
            ));
        }

        let function = functions.remove(0);
        Ok(CoreModule {
            consts: self.consts,
            enums: self.enums,
            bare_variants: self.bare_variants,
            structs: self.structs,
            imports: self.imports,
            function,
        })
    }
}

/// Parse a Noble Core (`.ncore`) source string into a typed `CoreModule`.
pub fn parse_noble_core(source: &str) -> Result<CoreModule, CoreError> {
    if source.len() > MAX_CORE_SOURCE_BYTES {
        return Err(CoreError::new(
            CoreErrorCode::Parse,
            None,
            format!(
                "source size {} exceeds limit {}",
                source.len(),
                MAX_CORE_SOURCE_BYTES
            ),
        ));
    }
    if source.trim().is_empty() {
        return Err(CoreError::new(
            CoreErrorCode::Parse,
            Some(1),
            "empty Noble Core source",
        ));
    }
    let tokens = tokenize(source)?;
    let parser = Parser::new(tokens);
    parser.parse_module()
}

// ============================================================================
// 3. Alpha-Normalized Canonical BLAKE3 Identity
// ============================================================================

/// Resolve a `@pre` parameter reference (`0..3` or `%name`) to its 0-based parameter index.
pub fn resolve_pre_arg_index(arg: &ArgRef, fn_def: &FunctionDef, line: usize) -> Result<usize, CoreError> {
    match arg {
        ArgRef::Index(idx) => {
            if *idx >= fn_def.params.len() {
                return Err(CoreError::new(
                    CoreErrorCode::Parse,
                    Some(line),
                    format!(
                        "@pre arg index {idx} out of bounds for {} parameters",
                        fn_def.params.len()
                    ),
                ));
            }
            Ok(*idx)
        }
        ArgRef::Name(name) => fn_def
            .params
            .iter()
            .find(|p| p.name == *name)
            .map(|p| p.index)
            .ok_or_else(|| {
                CoreError::new(
                    CoreErrorCode::UnknownIdent,
                    Some(line),
                    format!("@pre references unknown parameter '{name}'"),
                )
            }),
    }
}

struct AlphaEncoder<'a> {
    module: &'a CoreModule,
    next_slot: usize,
    out: String,
}

impl<'a> AlphaEncoder<'a> {
    fn encode_expr(&mut self, expr: &Expr, scope: &BTreeMap<String, String>) {
        match expr {
            Expr::Num { value, .. } => {
                self.out.push_str(&format!("(num:{:016x})", to_u64_bits(*value)));
            }
            Expr::Ident { name, .. } => {
                if let Some(id) = scope.get(name) {
                    self.out.push_str(&format!("(var:{id})"));
                } else if let Some(&v) = self.module.consts.get(name) {
                    self.out.push_str(&format!("(num:{:016x})", to_u64_bits(v)));
                } else if let Some(BareVariant::Unique(v)) = self.module.bare_variants.get(name) {
                    self.out.push_str(&format!("(num:{:016x})", to_u64_bits(*v)));
                } else {
                    self.out.push_str(&format!("(ident:{name})"));
                }
            }
            Expr::Unary { op, expr, .. } => {
                self.out.push_str(&format!("(un:{}", op.as_str()));
                self.encode_expr(expr, scope);
                self.out.push(')');
            }
            Expr::BinOp {
                op, left, right, ..
            } => {
                self.out.push_str(&format!("(bin:{}", op.as_str()));
                self.encode_expr(left, scope);
                self.encode_expr(right, scope);
                self.out.push(')');
            }
            Expr::Mem(m) => {
                self.encode_mem(m, scope);
            }
            Expr::ResultOk { inner, .. } => {
                self.out.push_str("(ok:");
                self.encode_expr(inner, scope);
                self.out.push(')');
            }
            Expr::ResultErr { inner, .. } => {
                self.out.push_str("(err:");
                self.encode_expr(inner, scope);
                self.out.push(')');
            }
            Expr::CallSw { callee, args, .. } => {
                let hash = self
                    .module
                    .imports
                    .get(callee)
                    .map(|imp| imp.hash.as_str())
                    .unwrap_or(callee.as_str());
                self.out.push_str(&format!("(call_sw:{hash}:"));
                for a in args {
                    self.encode_expr(a, scope);
                }
                self.out.push(')');
            }
            Expr::CallBuiltin { callee, args, .. } => {
                let hash = self
                    .module
                    .imports
                    .get(callee)
                    .map(|imp| imp.hash.as_str())
                    .unwrap_or(callee.as_str());
                self.out.push_str(&format!("(call:{hash}:"));
                for a in args {
                    self.encode_expr(a, scope);
                }
                self.out.push(')');
            }
        }
    }

    fn encode_mem(&mut self, mem: &MemAccess, scope: &BTreeMap<String, String>) {
        let base_id = scope
            .get(&mem.base)
            .map(String::as_str)
            .unwrap_or(mem.base.as_str());
        let endian = if mem.is_be { "be" } else { "le" };
        self.out.push_str(&format!("(mem:{endian}:{base_id}:"));
        for step in &mem.steps {
            match step {
                AccessStep::Field(f) => self.out.push_str(&format!(".{f}")),
                AccessStep::Index(idx) => {
                    self.out.push('[');
                    self.encode_expr(idx, scope);
                    self.out.push(']');
                }
            }
        }
        self.out.push(')');
    }

    fn encode_stmts(&mut self, stmts: &[Stmt], parent_scope: &BTreeMap<String, String>) {
        let mut scope = parent_scope.clone();
        self.out.push('[');
        for stmt in stmts {
            match stmt {
                Stmt::Let {
                    name, is_mut, init, ..
                } => {
                    let mut_flag = if *is_mut { 1 } else { 0 };
                    self.out.push_str(&format!("(let:{mut_flag}:"));
                    self.encode_expr(init, &scope);
                    let id = format!("l{}", self.next_slot);
                    self.next_slot += 1;
                    scope.insert(name.clone(), id.clone());
                    self.out.push_str(&format!("->{id})"));
                }
                Stmt::Assign { name, value, .. } => {
                    let id = scope
                        .get(name)
                        .map(String::as_str)
                        .unwrap_or(name.as_str());
                    self.out.push_str(&format!("(assign:{id}:"));
                    self.encode_expr(value, &scope);
                    self.out.push(')');
                }
                Stmt::Store { target, value, .. } => {
                    self.out.push_str("(store:");
                    self.encode_mem(target, &scope);
                    self.encode_expr(value, &scope);
                    self.out.push(')');
                }
                Stmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                    ..
                } => {
                    self.out.push_str("(if:");
                    self.encode_expr(cond, &scope);
                    self.encode_stmts(then_stmts, &scope);
                    self.encode_stmts(else_stmts, &scope);
                    self.out.push(')');
                }
                Stmt::For {
                    iter_name,
                    count_expr,
                    body,
                    ..
                } => {
                    self.out.push_str("(for:");
                    self.encode_expr(count_expr, &scope);
                    let mut loop_scope = scope.clone();
                    let id = format!("l{}", self.next_slot);
                    self.next_slot += 1;
                    loop_scope.insert(iter_name.clone(), id.clone());
                    self.out.push_str(&format!(":{id}:"));
                    self.encode_stmts(body, &loop_scope);
                    self.out.push(')');
                }
                Stmt::Match {
                    scrutinee, arms, ..
                } => {
                    self.out.push_str("(match:");
                    self.encode_expr(scrutinee, &scope);
                    for arm in arms {
                        match &arm.pattern {
                            MatchPattern::Wildcard => self.out.push_str("(_=>"),
                            MatchPattern::Values(vals) => {
                                self.out.push('(');
                                for v in vals {
                                    self.out.push_str(&format!("{:016x}|", to_u64_bits(*v)));
                                }
                                self.out.push_str("=>");
                            }
                        }
                        self.encode_stmts(&arm.body, &scope);
                        self.out.push(')');
                    }
                    self.out.push(')');
                }
                Stmt::Return { expr, .. } => {
                    self.out.push_str("(ret:");
                    self.encode_expr(expr, &scope);
                    self.out.push(')');
                }
                Stmt::ExprCall { expr, .. } => {
                    self.out.push_str("(ecall:");
                    self.encode_expr(expr, &scope);
                    self.out.push(')');
                }
            }
        }
        self.out.push(']');
    }
}

/// Compute the alpha-normalized BLAKE3 digest of a parsed `CoreModule`.
///
/// Invariant under local/parameter renaming, comments, and whitespace reformatting.
pub fn compute_core_alpha_blake3(module: &CoreModule) -> Result<String, CoreError> {
    let fn_def = &module.function;
    let mut enc = AlphaEncoder {
        module,
        next_slot: 0,
        out: String::new(),
    };
    enc.out.push_str(&format!(
        "arity={};ret={};",
        fn_def.params.len(),
        fn_def.ret_type.as_str()
    ));
    for p in &fn_def.params {
        let kind = if p.is_buf { "buf" } else { "i64" };
        enc.out
            .push_str(&format!("p{}:{}:{};", p.index, kind, p.ty.type_text()));
    }
    for pre in &fn_def.pres {
        match pre {
            PreDirective::WritableConst { arg, bytes, line } => {
                let idx = resolve_pre_arg_index(arg, fn_def, *line)?;
                enc.out.push_str(&format!("pre:wc:{idx}:{bytes};"));
            }
            PreDirective::ReadableConst { arg, bytes, line } => {
                let idx = resolve_pre_arg_index(arg, fn_def, *line)?;
                enc.out.push_str(&format!("pre:rc:{idx}:{bytes};"));
            }
            PreDirective::ArgBounds { arg, lo, hi, line } => {
                let idx = resolve_pre_arg_index(arg, fn_def, *line)?;
                enc.out.push_str(&format!(
                    "pre:ab:{idx}:{:016x}:{:016x};",
                    to_u64_bits(*lo),
                    to_u64_bits(*hi)
                ));
            }
            PreDirective::ReadableSlice {
                ptr_arg,
                len_arg,
                max_len,
                line,
            } => {
                let pi = resolve_pre_arg_index(ptr_arg, fn_def, *line)?;
                let li = resolve_pre_arg_index(len_arg, fn_def, *line)?;
                enc.out.push_str(&format!("pre:rs:{pi}:{li}:{max_len};"));
            }
            PreDirective::WritableTable {
                ptr_arg,
                cap_arg,
                stride,
                max_cap,
                line,
            } => {
                let pi = resolve_pre_arg_index(ptr_arg, fn_def, *line)?;
                let ci = resolve_pre_arg_index(cap_arg, fn_def, *line)?;
                enc.out
                    .push_str(&format!("pre:wt:{pi}:{ci}:{stride}:{max_cap};"));
            }
            PreDirective::HasWorldToken { value, .. } => {
                enc.out.push_str(&format!("pre:wtok:{value};"));
            }
        }
    }
    for (name, st) in &module.structs {
        enc.out
            .push_str(&format!("st:{name}:{}:{};", st.size, st.layout_blake3));
    }
    let mut root_scope = BTreeMap::new();
    for p in &fn_def.params {
        root_scope.insert(p.name.clone(), format!("p{}", p.index));
    }
    enc.encode_stmts(&fn_def.body, &root_scope);
    Ok(blake3_domain_bytes(CORE_ALPHA_DOMAIN, enc.out.as_bytes()))
}
