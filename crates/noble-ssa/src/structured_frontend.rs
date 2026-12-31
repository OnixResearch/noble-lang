#![forbid(unsafe_code)]
//! Strictly Untrusted Structured Rust-Subset -> Canonical StoreWorld `.nssa` Frontend.
//!
//! Parses a deterministic, first-order Rust-like surface syntax (`.nsrc`) and lowers it
//! into canonical `StoreWorld` `.nssa` verified end-to-end by `nssa_store_world_ir::parse_store_world_ssa`
//! (enforcing definite assignment, slot bounds, and alpha-normalized BLAKE3 identity).
//!
//! Supported surface constructs:
//! - Typed packed big-endian / little-endian wire struct views:
//!   `#[repr(packed)] struct Frame { magic: u32be, len: u16be, flags: u16be }`
//!   bound via `let hdr = Frame::view(buf, 0);` or `let mut hdr = Frame::view_mut(buf, off);`
//!   and lowered automatically to bounds-checked `buf.load_be.*` / `buf.store_be.*` / `buf.load.*` / `buf.store.*`.
//! - Precondition annotations (`@pre readable_const(buf, 64)`, `@pre writable_const(out, 64)`,
//!   `@pre readable_slice(buf, len, 4096)`, `@pre writable_table(tbl, cap, 64, 1024)`,
//!   `@pre arg_bounds(n, 0, 1024)`, `@pre has_world_token(true)`).
//! - Bounded structured loops `for i in 0..n` with inline `@invariant(...)` clauses and `break_if(cond);` / `if cond { break; }`.
//! - Direct `let x = ...;`, `let mut acc = 0;`, `if cond { ... } else { ... }`, arithmetic/bitwise/comparison
//!   expressions (`+`, `-`, `*`, `&`, `|`, `^`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `!`, `~`, unary `-`).
//! - First-class `uses { ... }` effect declarations, lexical `split_mut(buf, mid) { |left, right| ... }`,
//!   and `par_split_mut(buf, mid) { |left, right| ... }` disjoint sub-slice annotations.
//!
//! Security & TCB invariants:
//! - `#![forbid(unsafe_code)]`, ZERO subprocess spawning, ZERO `#[allow(...)]`, ZERO `..` wildcards.
//! - Rejects `unsafe`, raw pointers (`*const`/`*mut`), unbounded `while`/`loop`, uninitialized vars,
//!   variable shadowing, immutable reassignment, read-only writes, out-of-bounds static struct/split accesses,
//!   frozen-parent accesses inside `split_mut`/`par_split_mut`, and trailing garbage (`E_STRUCTURED_*`).
//! - Strictly untrusted frontend: `LoweredStructuredProgram::execution_admitted() == false`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::effect_handlers::EffectCapKind;
use crate::ir::blake3_domain;
use crate::nssa_call_ir::{Blake3Hex, CalleeRegistry};
use crate::nssa_store_world_ir::parse_store_world_ssa;
use crate::sw_merkle_bridge::hash_store_world_as_merkle_v2;

/// Canonical BLAKE3 domain tag for structured surface source digests.
pub const STRUCTURED_SOURCE_DOMAIN: &str = "noble-structured-frontend-src/v1";

/// Maximum accepted structured source size in bytes (256 KiB).
pub const MAX_STRUCTURED_SOURCE_BYTES: usize = 256 * 1024;

/// Maximum permitted tokens in a single structured source unit.
pub const MAX_STRUCTURED_TOKENS: usize = 32_768;

/// Maximum permitted control-flow / expression nesting depth.
pub const MAX_STRUCTURED_NESTING_DEPTH: usize = 64;

/// Maximum permitted packed struct definitions per unit.
pub const MAX_PACKED_STRUCTS: usize = 64;

/// Maximum permitted fields per packed struct.
pub const MAX_PACKED_STRUCT_FIELDS: usize = 64;

pub const E_STRUCTURED_SOURCE_TOO_LARGE: &str = "E_STRUCTURED_SOURCE_TOO_LARGE";
pub const E_STRUCTURED_UNSAFE_FORBIDDEN: &str = "E_STRUCTURED_UNSAFE_FORBIDDEN";
pub const E_STRUCTURED_RAW_POINTER_FORBIDDEN: &str = "E_STRUCTURED_RAW_POINTER_FORBIDDEN";
pub const E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN: &str = "E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN";
pub const E_STRUCTURED_LEX: &str = "E_STRUCTURED_LEX";
pub const E_STRUCTURED_PARSE: &str = "E_STRUCTURED_PARSE";
pub const E_STRUCTURED_TRAILING_SOURCE: &str = "E_STRUCTURED_TRAILING_SOURCE";
pub const E_STRUCTURED_SHADOWING: &str = "E_STRUCTURED_SHADOWING";
pub const E_STRUCTURED_UNINIT_VAR: &str = "E_STRUCTURED_UNINIT_VAR";
pub const E_STRUCTURED_IMMUTABLE_ASSIGN: &str = "E_STRUCTURED_IMMUTABLE_ASSIGN";
pub const E_STRUCTURED_RO_WRITE: &str = "E_STRUCTURED_RO_WRITE";
pub const E_STRUCTURED_BOUNDS_OOB: &str = "E_STRUCTURED_BOUNDS_OOB";
pub const E_STRUCTURED_PARENT_FROZEN: &str = "E_STRUCTURED_PARENT_FROZEN";
pub const E_STRUCTURED_LOOP_MUTATION: &str = "E_STRUCTURED_LOOP_MUTATION";
pub const E_STRUCTURED_BREAK_OUTSIDE_LOOP: &str = "E_STRUCTURED_BREAK_OUTSIDE_LOOP";
pub const E_STRUCTURED_NONTERMINAL_RETURN: &str = "E_STRUCTURED_NONTERMINAL_RETURN";
pub const E_STRUCTURED_UNREACHABLE_AFTER_RETURN: &str = "E_STRUCTURED_UNREACHABLE_AFTER_RETURN";
pub const E_STRUCTURED_MISSING_RETURN: &str = "E_STRUCTURED_MISSING_RETURN";
pub const E_STRUCTURED_NESTING_TOO_DEEP: &str = "E_STRUCTURED_NESTING_TOO_DEEP";
pub const E_STRUCTURED_UNKNOWN_STRUCT: &str = "E_STRUCTURED_UNKNOWN_STRUCT";
pub const E_STRUCTURED_UNKNOWN_FIELD: &str = "E_STRUCTURED_UNKNOWN_FIELD";
pub const E_STRUCTURED_INVALID_EFFECT: &str = "E_STRUCTURED_INVALID_EFFECT";
pub const E_STRUCTURED_NSSA_VERIFY: &str = "E_STRUCTURED_NSSA_VERIFY";

/// Structured fail-closed error returned by the Rust-subset frontend.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredError {
    code: &'static str,
    message: String,
    line: usize,
    col: usize,
}

impl StructuredError {
    fn new(code: &'static str, message: impl Into<String>, line: usize, col: usize) -> Self {
        Self {
            code,
            message: message.into(),
            line,
            col,
        }
    }

    pub const fn code(&self) -> &'static str {
        self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub const fn line(&self) -> usize {
        self.line
    }

    pub const fn col(&self) -> usize {
        self.col
    }
}

impl fmt::Display for StructuredError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (line {}, col {}): {}",
            self.code, self.line, self.col, self.message
        )
    }
}

impl std::error::Error for StructuredError {}

/// Source-span entry mapping an emitted `.nssa` line back to structured surface source coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceSpan {
    pub nssa_line: usize,
    pub src_line: usize,
    pub src_col: usize,
    pub kind: String,
}

/// Wire scalar field type inside a `#[repr(packed)]` view struct.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WireFieldType {
    U8,
    U16Be,
    U32Be,
    U64Be,
    U16Le,
    U32Le,
    U64Le,
}

impl WireFieldType {
    pub fn parse(ident: &str) -> Option<Self> {
        match ident {
            "u8" => Some(Self::U8),
            "u16be" => Some(Self::U16Be),
            "u32be" => Some(Self::U32Be),
            "u64be" => Some(Self::U64Be),
            "u16le" | "u16" => Some(Self::U16Le),
            "u32le" | "u32" => Some(Self::U32Le),
            "u64le" | "u64" => Some(Self::U64Le),
            _ => None,
        }
    }

    pub const fn byte_len(self) -> u64 {
        match self {
            Self::U8 => 1,
            Self::U16Be | Self::U16Le => 2,
            Self::U32Be | Self::U32Le => 4,
            Self::U64Be | Self::U64Le => 8,
        }
    }

    pub const fn is_be(self) -> bool {
        match self {
            Self::U16Be | Self::U32Be | Self::U64Be => true,
            Self::U8 | Self::U16Le | Self::U32Le | Self::U64Le => false,
        }
    }

    pub const fn nssa_load_op(self) -> &'static str {
        match self {
            Self::U8 => "buf.load.u8",
            Self::U16Be => "buf.load_be.u16",
            Self::U32Be => "buf.load_be.u32",
            Self::U64Be => "buf.load_be.u64",
            Self::U16Le => "buf.load.u16",
            Self::U32Le => "buf.load.u32",
            Self::U64Le => "buf.load.u64",
        }
    }

    pub const fn nssa_store_op(self) -> &'static str {
        match self {
            Self::U8 => "buf.store.u8",
            Self::U16Be => "buf.store_be.u16",
            Self::U32Be => "buf.store_be.u32",
            Self::U64Be => "buf.store_be.u64",
            Self::U16Le => "buf.store.u16",
            Self::U32Le => "buf.store.u32",
            Self::U64Le => "buf.store.u64",
        }
    }
}

/// One field inside a `#[repr(packed)]` wire struct definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedStructField {
    pub name: String,
    pub ty: WireFieldType,
    pub offset: u64,
}

/// Validated `#[repr(packed)]` wire struct layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedStructDef {
    pub name: String,
    pub fields: Vec<PackedStructField>,
    pub total_bytes: u64,
}

impl PackedStructDef {
    pub fn field(&self, name: &str) -> Option<&PackedStructField> {
        self.fields.iter().find(|f| f.name == name)
    }
}

/// Captured `@invariant(...)` clause attached to a structured `for i in 0..n` loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredLoopInvariant {
    pub loop_index: usize,
    pub iter_var: String,
    pub bound_expr: String,
    pub clause: String,
    pub src_line: usize,
}

/// Disjoint lexical split annotation kind (`split_mut` vs `par_split_mut`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitAnnotationKind {
    SplitMut,
    ParSplitMut,
}

/// Disjoint split-borrow metadata discharged during structured lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisjointSplitAnnotation {
    pub kind: SplitAnnotationKind,
    pub parent_buf: String,
    pub split_offset: u64,
    pub left_name: String,
    pub right_name: String,
    pub left_offset: u64,
    pub left_len: u64,
    pub right_offset: u64,
    pub right_len: u64,
    pub src_line: usize,
}

/// Sealed lowered structured program minted SOLELY by [`lower_structured_to_nssa`].
///
/// All fields are strictly private (zero `pub fn new()`, zero `Default`, zero `Deserialize`) so
/// external callers cannot forge an unverified `nssa_source` / `ssa_blake3` pairing:
///
/// ```compile_fail,E0451
/// use noble_ssa::nssa_call_ir::Blake3Hex;
/// use noble_ssa::structured_frontend::LoweredStructuredProgram;
///
/// fn forge(h: Blake3Hex) -> LoweredStructuredProgram {
///     LoweredStructuredProgram {
///         fn_name: String::from("forged"),
///         nssa_source: String::new(),
///         ssa_blake3: h.clone(),
///         merkle_blake3: h.clone(),
///         structured_source_blake3: h,
///         source_spans: Vec::new(),
///         packed_structs: Vec::new(),
///         declared_effects: Vec::new(),
///         loop_invariants: Vec::new(),
///         split_annotations: Vec::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoweredStructuredProgram {
    fn_name: String,
    nssa_source: String,
    ssa_blake3: Blake3Hex,
    merkle_blake3: Blake3Hex,
    structured_source_blake3: Blake3Hex,
    source_spans: Vec<SourceSpan>,
    packed_structs: Vec<PackedStructDef>,
    declared_effects: Vec<String>,
    loop_invariants: Vec<StructuredLoopInvariant>,
    split_annotations: Vec<DisjointSplitAnnotation>,
}

impl LoweredStructuredProgram {
    /// Function identifier declared in the structured source.
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    /// Emitted canonical StoreWorld `.nssa` source, verified by `parse_store_world_ssa`.
    pub fn nssa_source(&self) -> &str {
        &self.nssa_source
    }

    /// Alpha-normalized `StoreWorld` SSA BLAKE3 digest (`noble-pcc-store-world-ssa/v1`).
    pub fn ssa_blake3(&self) -> &Blake3Hex {
        &self.ssa_blake3
    }

    /// Unified `noble-merkle-ssa/v1` (`store_world_v2`) alpha-normalized Merkle digest.
    pub fn merkle_blake3(&self) -> &Blake3Hex {
        &self.merkle_blake3
    }

    /// Domain-separated BLAKE3 digest of the raw structured surface source.
    pub fn structured_source_blake3(&self) -> &Blake3Hex {
        &self.structured_source_blake3
    }

    /// Line-level map from emitted `.nssa` lines back to structured source coordinates.
    pub fn source_spans(&self) -> &[SourceSpan] {
        &self.source_spans
    }

    /// Validated `#[repr(packed)]` wire struct layouts declared in this unit.
    pub fn packed_structs(&self) -> &[PackedStructDef] {
        &self.packed_structs
    }

    /// First-class `uses { ... }` effects declared on the function.
    pub fn declared_effects(&self) -> &[String] {
        &self.declared_effects
    }

    /// Captured `@invariant(...)` clauses attached to bounded `for` loops.
    pub fn loop_invariants(&self) -> &[StructuredLoopInvariant] {
        &self.loop_invariants
    }

    /// Discharged lexical `split_mut` / `par_split_mut` disjoint partition annotations.
    pub fn split_annotations(&self) -> &[DisjointSplitAnnotation] {
        &self.split_annotations
    }

    /// Honest boundary: untrusted frontend lowering NEVER admits native execution.
    pub const fn execution_admitted(&self) -> bool {
        false
    }

    /// Honest boundary: untrusted frontend lowering NEVER mints a proof admission.
    pub const fn admitted(&self) -> bool {
        false
    }
}

// ============================================================================
// Lexer (zero-unsafe, UTF-8 safe, line/col spans, immediate forbidden-construct checks)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokKind {
    Ident(String),
    Int(u64),
    At,
    Hash,
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    ColonColon,
    Semi,
    Dot,
    DotDot,
    Arrow,
    Plus,
    Minus,
    Star,
    Amp,
    Pipe,
    Caret,
    Bang,
    Tilde,
    Shl,
    Shr,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    PlusEq,
    MinusEq,
    XorEq,
    OrEq,
    AndEq,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Token {
    kind: TokKind,
    line: usize,
    col: usize,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn parse_int_literal(raw: &str, line: usize, col: usize) -> Result<u64, StructuredError> {
    let cleaned = raw.replace('_', "");
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        if hex.is_empty() {
            return Err(StructuredError::new(
                E_STRUCTURED_LEX,
                format!("empty hex integer literal `{raw}`"),
                line,
                col,
            ));
        }
        u64::from_str_radix(hex, 16).map_err(|_| {
            StructuredError::new(
                E_STRUCTURED_LEX,
                format!("invalid u64 hex literal `{raw}`"),
                line,
                col,
            )
        })
    } else {
        cleaned.parse::<u64>().map_err(|_| {
            StructuredError::new(
                E_STRUCTURED_LEX,
                format!("invalid u64 integer literal `{raw}`"),
                line,
                col,
            )
        })
    }
}

fn lex_structured(src: &str) -> Result<Vec<Token>, StructuredError> {
    if src.len() > MAX_STRUCTURED_SOURCE_BYTES {
        return Err(StructuredError::new(
            E_STRUCTURED_SOURCE_TOO_LARGE,
            format!(
                "source size {} exceeds maximum {} bytes",
                src.len(),
                MAX_STRUCTURED_SOURCE_BYTES
            ),
            1,
            1,
        ));
    }
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut tokens = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            i += 1;
            line += 1;
            col = 1;
            continue;
        }
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            col += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            col += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start_line = line;
            let start_col = col;
            i += 2;
            col += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    col += 2;
                    closed = true;
                    break;
                }
                if bytes[i] == b'\n' {
                    line += 1;
                    col = 1;
                } else {
                    col += 1;
                }
                i += 1;
            }
            if !closed {
                return Err(StructuredError::new(
                    E_STRUCTURED_LEX,
                    "unterminated block comment `/*`",
                    start_line,
                    start_col,
                ));
            }
            continue;
        }

        if tokens.len() >= MAX_STRUCTURED_TOKENS {
            return Err(StructuredError::new(
                E_STRUCTURED_LEX,
                format!("token count exceeds cap {MAX_STRUCTURED_TOKENS}"),
                line,
                col,
            ));
        }

        let start_col = col;
        if is_ident_start(b) {
            let start = i;
            while i < bytes.len() && is_ident_cont(bytes[i]) {
                i += 1;
                col += 1;
            }
            let ident = &src[start..i];
            match ident {
                "unsafe" => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_UNSAFE_FORBIDDEN,
                        "`unsafe` is strictly forbidden in Noble structured frontend",
                        line,
                        start_col,
                    ));
                }
                "while" | "loop" => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN,
                        format!(
                            "unbounded `{ident}` loop is forbidden; use bounded `for i in 0..n`"
                        ),
                        line,
                        start_col,
                    ));
                }
                _ => {}
            }
            tokens.push(Token {
                kind: TokKind::Ident(ident.to_string()),
                line,
                col: start_col,
            });
            continue;
        }

        if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                i += 2;
                col += 2;
                while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                    col += 1;
                }
            } else {
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                    col += 1;
                }
            }
            let val = parse_int_literal(&src[start..i], line, start_col)?;
            tokens.push(Token {
                kind: TokKind::Int(val),
                line,
                col: start_col,
            });
            continue;
        }

        let next = bytes.get(i + 1).copied();
        let (kind, advance) = match (b, next) {
            (b':', Some(b':')) => (TokKind::ColonColon, 2),
            (b'.', Some(b'.')) => (TokKind::DotDot, 2),
            (b'-', Some(b'>')) => (TokKind::Arrow, 2),
            (b'<', Some(b'<')) => (TokKind::Shl, 2),
            (b'>', Some(b'>')) => (TokKind::Shr, 2),
            (b'=', Some(b'=')) => (TokKind::EqEq, 2),
            (b'!', Some(b'=')) => (TokKind::Ne, 2),
            (b'<', Some(b'=')) => (TokKind::Le, 2),
            (b'>', Some(b'=')) => (TokKind::Ge, 2),
            (b'+', Some(b'=')) => (TokKind::PlusEq, 2),
            (b'-', Some(b'=')) => (TokKind::MinusEq, 2),
            (b'^', Some(b'=')) => (TokKind::XorEq, 2),
            (b'|', Some(b'=')) => (TokKind::OrEq, 2),
            (b'&', Some(b'=')) => (TokKind::AndEq, 2),
            (b'@', _) => (TokKind::At, 1),
            (b'#', _) => (TokKind::Hash, 1),
            (b'(', _) => (TokKind::LParen, 1),
            (b')', _) => (TokKind::RParen, 1),
            (b'{', _) => (TokKind::LBrace, 1),
            (b'}', _) => (TokKind::RBrace, 1),
            (b'[', _) => (TokKind::LBracket, 1),
            (b']', _) => (TokKind::RBracket, 1),
            (b',', _) => (TokKind::Comma, 1),
            (b':', _) => (TokKind::Colon, 1),
            (b';', _) => (TokKind::Semi, 1),
            (b'.', _) => (TokKind::Dot, 1),
            (b'+', _) => (TokKind::Plus, 1),
            (b'-', _) => (TokKind::Minus, 1),
            (b'*', _) => (TokKind::Star, 1),
            (b'&', _) => (TokKind::Amp, 1),
            (b'|', _) => (TokKind::Pipe, 1),
            (b'^', _) => (TokKind::Caret, 1),
            (b'!', _) => (TokKind::Bang, 1),
            (b'~', _) => (TokKind::Tilde, 1),
            (b'=', _) => (TokKind::Eq, 1),
            (b'<', _) => (TokKind::Lt, 1),
            (b'>', _) => (TokKind::Gt, 1),
            _ => {
                let ch = src[i..].chars().next().unwrap_or('?');
                return Err(StructuredError::new(
                    E_STRUCTURED_LEX,
                    format!("unexpected character `{ch}`"),
                    line,
                    start_col,
                ));
            }
        };
        i += advance;
        col += advance;
        tokens.push(Token {
            kind,
            line,
            col: start_col,
        });
    }

    // Immediate post-lex pass catching raw pointer types `*const` / `*mut` anywhere.
    for pair in tokens.windows(2) {
        if pair[0].kind == TokKind::Star {
            if let TokKind::Ident(ref kw) = pair[1].kind {
                if kw == "const" || kw == "mut" {
                    return Err(StructuredError::new(
                        E_STRUCTURED_RAW_POINTER_FORBIDDEN,
                        format!(
                            "raw pointer `*{kw}` is strictly forbidden; use `&[u8]` / `&mut [u8]` buffer parameters"
                        ),
                        pair[0].line,
                        pair[0].col,
                    ));
                }
            }
        }
    }

    Ok(tokens)
}

// ============================================================================
// AST Representation
// ============================================================================

#[derive(Clone, Debug)]
enum ArgRef {
    Index(usize),
    Name(String),
}

#[derive(Clone, Debug)]
enum PreClause {
    ReadableConst {
        arg: ArgRef,
        bytes: u64,
        line: usize,
        col: usize,
    },
    WritableConst {
        arg: ArgRef,
        bytes: u64,
        line: usize,
        col: usize,
    },
    ReadableSlice {
        ptr_arg: ArgRef,
        len_arg: ArgRef,
        max_len: u64,
        line: usize,
        col: usize,
    },
    WritableTable {
        ptr_arg: ArgRef,
        cap_arg: ArgRef,
        stride: u64,
        max_cap: u64,
        line: usize,
        col: usize,
    },
    ArgBounds {
        arg: ArgRef,
        lo: u64,
        hi: u64,
        line: usize,
        col: usize,
    },
    HasWorldToken {
        value: bool,
        line: usize,
        col: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamKind {
    BufRo,
    BufMut,
    Scalar,
}

#[derive(Clone, Debug)]
struct FnParam {
    name: String,
    kind: ParamKind,
    line: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BinOp {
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
    Ugt,
    Uge,
}

impl BinOp {
    const fn nssa_op(self) -> &'static str {
        match self {
            Self::Add => "i64.add",
            Self::Sub => "i64.sub",
            Self::Mul => "i64.mul",
            Self::Band => "i64.and",
            Self::Bor => "i64.or",
            Self::Bxor => "i64.xor",
            Self::Shl => "i64.shl",
            Self::Shr => "i64.shr",
            Self::Eq => "i64.eq",
            Self::Ne => "i64.ne",
            Self::Ult => "i64.ult",
            Self::Ule => "i64.ule",
            Self::Ugt => "i64.ugt",
            Self::Uge => "i64.uge",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnaryOp {
    LogicalNot,
    BitNot,
    Neg,
}

#[derive(Clone, Debug)]
enum Expr {
    Int(u64, usize, usize),
    Var(String, usize, usize),
    FieldRead {
        view: String,
        field: String,
        line: usize,
        col: usize,
    },
    BufLoad {
        buf: String,
        ty: WireFieldType,
        offset: Box<Expr>,
        line: usize,
        col: usize,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
        line: usize,
        col: usize,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        line: usize,
        col: usize,
    },
    SignedCmp {
        is_le: bool,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        line: usize,
        col: usize,
    },
}

impl Expr {
    fn span(&self) -> (usize, usize) {
        match self {
            Self::Int(_, l, c)
            | Self::Var(_, l, c)
            | Self::FieldRead {
                view: _,
                field: _,
                line: l,
                col: c,
            }
            | Self::BufLoad {
                buf: _,
                ty: _,
                offset: _,
                line: l,
                col: c,
            }
            | Self::Unary {
                op: _,
                expr: _,
                line: l,
                col: c,
            }
            | Self::Binary {
                op: _,
                lhs: _,
                rhs: _,
                line: l,
                col: c,
            }
            | Self::SignedCmp {
                is_le: _,
                lhs: _,
                rhs: _,
                line: l,
                col: c,
            } => (*l, *c),
        }
    }
}

#[derive(Clone, Debug)]
enum Stmt {
    LetScalar {
        name: String,
        mutable: bool,
        init: Expr,
        line: usize,
        col: usize,
    },
    LetStructView {
        name: String,
        mutable: bool,
        struct_name: String,
        buf_name: String,
        offset: Expr,
        line: usize,
        col: usize,
    },
    AssignScalar {
        name: String,
        expr: Expr,
        line: usize,
        col: usize,
    },
    FieldWrite {
        view: String,
        field: String,
        val: Expr,
        line: usize,
        col: usize,
    },
    BufStore {
        buf: String,
        ty: WireFieldType,
        offset: Expr,
        val: Expr,
        line: usize,
        col: usize,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        line: usize,
        col: usize,
    },
    For {
        iter_var: String,
        bound: Expr,
        bound_text: String,
        invariants: Vec<(String, usize)>,
        body: Vec<Stmt>,
        line: usize,
        col: usize,
    },
    Split {
        kind: SplitAnnotationKind,
        parent_buf: String,
        split_offset: u64,
        left_name: String,
        right_name: String,
        body: Vec<Stmt>,
        line: usize,
        col: usize,
    },
    Break {
        cond: Option<Expr>,
        line: usize,
        col: usize,
    },
    Return {
        expr: Expr,
        line: usize,
        col: usize,
    },
}

struct ParsedUnit {
    packed_structs: Vec<PackedStructDef>,
    pre_clauses: Vec<PreClause>,
    fn_name: String,
    params: Vec<FnParam>,
    declared_effects: Vec<String>,
    body: Vec<Stmt>,
}

// ============================================================================
// Recursive-Descent Parser
// ============================================================================

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
}

impl Parser {
    fn new(tokens: Vec<Token>) -> Self {
        Self {
            tokens,
            pos: 0,
            depth: 0,
        }
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos)
    }

    fn peek_n(&self, offset: usize) -> Option<&Token> {
        self.tokens.get(self.pos.saturating_add(offset))
    }

    fn eof_span(&self) -> (usize, usize) {
        self.tokens
            .last()
            .map(|t| (t.line, t.col))
            .unwrap_or((1, 1))
    }

    fn bump(&mut self) -> Option<Token> {
        let tok = self.tokens.get(self.pos).cloned()?;
        self.pos += 1;
        Some(tok)
    }

    fn expect(&mut self, expected: &TokKind, desc: &str) -> Result<Token, StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected EOF, expected {desc}"),
                l,
                c,
            ));
        };
        if &tok.kind != expected {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected {desc}, got `{:?}`", tok.kind),
                tok.line,
                tok.col,
            ));
        }
        Ok(tok)
    }

    fn expect_ident(&mut self, desc: &str) -> Result<(String, usize, usize), StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected EOF, expected {desc}"),
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Ident(s) => Ok((s, tok.line, tok.col)),
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected {desc}, got `{other:?}`"),
                tok.line,
                tok.col,
            )),
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(usize, usize), StructuredError> {
        let (ident, line, col) = self.expect_ident(kw)?;
        if ident != kw {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected keyword `{kw}`, got `{ident}`"),
                line,
                col,
            ));
        }
        Ok((line, col))
    }

    fn expect_int(&mut self, desc: &str) -> Result<(u64, usize, usize), StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected EOF, expected {desc}"),
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Int(v) => Ok((v, tok.line, tok.col)),
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected {desc}, got `{other:?}`"),
                tok.line,
                tok.col,
            )),
        }
    }

    fn is_ident(&self, kw: &str) -> bool {
        matches!(self.peek().map(|t| &t.kind), Some(TokKind::Ident(s)) if s == kw)
    }

    fn enter_depth(&mut self, line: usize, col: usize) -> Result<(), StructuredError> {
        if self.depth >= MAX_STRUCTURED_NESTING_DEPTH {
            return Err(StructuredError::new(
                E_STRUCTURED_NESTING_TOO_DEEP,
                format!("nesting depth exceeds cap {MAX_STRUCTURED_NESTING_DEPTH}"),
                line,
                col,
            ));
        }
        self.depth += 1;
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn parse_unit(&mut self) -> Result<ParsedUnit, StructuredError> {
        let mut packed_structs = Vec::new();
        let mut seen_structs = BTreeSet::new();
        let mut pre_clauses = Vec::new();

        while let Some(tok) = self.peek().cloned() {
            match &tok.kind {
                TokKind::Hash => {
                    if packed_structs.len() >= MAX_PACKED_STRUCTS {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("packed struct count exceeds cap {MAX_PACKED_STRUCTS}"),
                            tok.line,
                            tok.col,
                        ));
                    }
                    let def = self.parse_packed_struct()?;
                    if !seen_structs.insert(def.name.clone()) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("duplicate packed struct `{}`", def.name),
                            tok.line,
                            tok.col,
                        ));
                    }
                    packed_structs.push(def);
                }
                TokKind::At => {
                    pre_clauses.push(self.parse_pre_clause()?);
                }
                TokKind::Ident(s) if s == "fn" => break,
                other => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!(
                            "expected `#[repr(packed)] struct`, `@pre`, or `fn`, got `{other:?}`"
                        ),
                        tok.line,
                        tok.col,
                    ));
                }
            }
        }

        let (fn_line, fn_col) = self.expect_kw("fn")?;
        let (fn_name, _, _) = self.expect_ident("function name")?;
        self.expect(&TokKind::LParen, "`(`")?;
        let mut params = Vec::new();
        let mut seen_params = BTreeSet::new();
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RParen)) {
            let (pname, pl, pc) = self.expect_ident("parameter name")?;
            if !seen_params.insert(pname.clone()) {
                return Err(StructuredError::new(
                    E_STRUCTURED_SHADOWING,
                    format!("duplicate parameter `{pname}`"),
                    pl,
                    pc,
                ));
            }
            self.expect(&TokKind::Colon, "`:`")?;
            let pkind = self.parse_param_type()?;
            params.push(FnParam {
                name: pname,
                kind: pkind,
                line: pl,
            });
            if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokKind::RParen, "`)`")?;
        if params.is_empty() || params.len() > 6 {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("function `{fn_name}` must declare 1..=6 parameters"),
                fn_line,
                fn_col,
            ));
        }

        let mut declared_effects = Vec::new();
        if self.is_ident("uses") {
            self.bump();
            self.expect(&TokKind::LBrace, "`{` after `uses`")?;
            let mut seen_eff = BTreeSet::new();
            while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
                let (eff_name, el, ec) = self.expect_ident("effect name")?;
                let is_builtin_effect = matches!(
                    EffectCapKind::parse(&eff_name),
                    Ok(EffectCapKind::Clock
                        | EffectCapKind::Kv
                        | EffectCapKind::Net
                        | EffectCapKind::Blk
                        | EffectCapKind::Crypto
                        | EffectCapKind::Sip)
                );
                if !is_builtin_effect {
                    return Err(StructuredError::new(
                        E_STRUCTURED_INVALID_EFFECT,
                        format!(
                            "unknown effect `{eff_name}` in `uses` clause (allowed: Clock, Kv, Net, Blk, Crypto, Sip)"
                        ),
                        el,
                        ec,
                    ));
                }
                if !seen_eff.insert(eff_name.clone()) {
                    return Err(StructuredError::new(
                        E_STRUCTURED_INVALID_EFFECT,
                        format!("duplicate effect `{eff_name}` in `uses` clause"),
                        el,
                        ec,
                    ));
                }
                declared_effects.push(eff_name);
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(&TokKind::RBrace, "`}` closing `uses` clause")?;
        }

        self.expect(&TokKind::Arrow, "`->` return type")?;
        let (ret_ty, rl, rc) = self.expect_ident("return type (`i64` or `u64`)")?;
        if ret_ty != "i64" && ret_ty != "u64" {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unsupported return type `{ret_ty}` (expected `i64` or `u64`)"),
                rl,
                rc,
            ));
        }

        let body = self.parse_block()?;

        if let Some(trailing) = self.peek() {
            return Err(StructuredError::new(
                E_STRUCTURED_TRAILING_SOURCE,
                format!(
                    "unexpected trailing token `{:?}` after function body",
                    trailing.kind
                ),
                trailing.line,
                trailing.col,
            ));
        }

        Ok(ParsedUnit {
            packed_structs,
            pre_clauses,
            fn_name,
            params,
            declared_effects,
            body,
        })
    }

    fn parse_packed_struct(&mut self) -> Result<PackedStructDef, StructuredError> {
        self.expect(&TokKind::Hash, "`#`")?;
        self.expect(&TokKind::LBracket, "`[`")?;
        self.expect_kw("repr")?;
        self.expect(&TokKind::LParen, "`(`")?;
        self.expect_kw("packed")?;
        self.expect(&TokKind::RParen, "`)`")?;
        self.expect(&TokKind::RBracket, "`]`")?;
        let (sline, scol) = self.expect_kw("struct")?;
        let (name, _, _) = self.expect_ident("struct name")?;
        self.expect(&TokKind::LBrace, "`{`")?;

        let mut fields = Vec::new();
        let mut seen = BTreeSet::new();
        let mut offset = 0u64;
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if fields.len() >= MAX_PACKED_STRUCT_FIELDS {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("packed struct `{name}` exceeds {MAX_PACKED_STRUCT_FIELDS} fields"),
                    sline,
                    scol,
                ));
            }
            let (fname, fl, fc) = self.expect_ident("field name")?;
            if !seen.insert(fname.clone()) {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("duplicate field `{fname}` in struct `{name}`"),
                    fl,
                    fc,
                ));
            }
            self.expect(&TokKind::Colon, "`:`")?;
            let (ty_ident, tl, tc) = self.expect_ident("wire field type")?;
            let ty = WireFieldType::parse(&ty_ident).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!(
                        "unsupported packed wire type `{ty_ident}` (expected u8/u16be/u32be/u64be/u16le/u32le/u64le)"
                    ),
                    tl,
                    tc,
                )
            })?;
            fields.push(PackedStructField {
                name: fname,
                ty,
                offset,
            });
            offset = offset.checked_add(ty.byte_len()).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    "packed struct size overflow",
                    tl,
                    tc,
                )
            })?;
            if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(&TokKind::RBrace, "`}`")?;
        if fields.is_empty() {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("packed struct `{name}` must declare at least one field"),
                sline,
                scol,
            ));
        }
        Ok(PackedStructDef {
            name,
            fields,
            total_bytes: offset,
        })
    }

    fn parse_arg_ref(&mut self) -> Result<ArgRef, StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "unexpected EOF in `@pre` argument",
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Int(v) => {
                let idx = usize::try_from(v).map_err(|_| {
                    StructuredError::new(
                        E_STRUCTURED_PARSE,
                        "@pre arg index overflow",
                        tok.line,
                        tok.col,
                    )
                })?;
                Ok(ArgRef::Index(idx))
            }
            TokKind::Ident(s) => Ok(ArgRef::Name(s)),
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected parameter name or index in `@pre`, got `{other:?}`"),
                tok.line,
                tok.col,
            )),
        }
    }

    fn parse_pre_clause(&mut self) -> Result<PreClause, StructuredError> {
        let at = self.expect(&TokKind::At, "`@`")?;
        let (dir, dl, dc) = self.expect_ident("`pre`")?;
        if dir != "pre" {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("expected `@pre` before `fn`, got `@{dir}`"),
                dl,
                dc,
            ));
        }
        let outer_paren = if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen)) {
            self.bump();
            true
        } else {
            false
        };
        let (kind, kl, kc) = self.expect_ident("`@pre` clause kind")?;
        let call_paren = if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen)) {
            self.bump();
            true
        } else {
            false
        };
        let consume_sep = |p: &mut Self| {
            if matches!(p.peek().map(|t| &t.kind), Some(TokKind::Comma)) {
                p.bump();
            }
        };
        let clause = match kind.as_str() {
            "readable_const" => {
                let arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (bytes, _, _) = self.expect_int("byte length")?;
                PreClause::ReadableConst {
                    arg,
                    bytes,
                    line: at.line,
                    col: at.col,
                }
            }
            "writable_const" => {
                let arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (bytes, _, _) = self.expect_int("byte length")?;
                PreClause::WritableConst {
                    arg,
                    bytes,
                    line: at.line,
                    col: at.col,
                }
            }
            "readable_slice" => {
                let ptr_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let len_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (max_len, _, _) = self.expect_int("max slice length")?;
                PreClause::ReadableSlice {
                    ptr_arg,
                    len_arg,
                    max_len,
                    line: at.line,
                    col: at.col,
                }
            }
            "writable_table" => {
                let ptr_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let cap_arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (stride, _, _) = self.expect_int("stride")?;
                consume_sep(self);
                let (max_cap, _, _) = self.expect_int("max capacity")?;
                PreClause::WritableTable {
                    ptr_arg,
                    cap_arg,
                    stride,
                    max_cap,
                    line: at.line,
                    col: at.col,
                }
            }
            "arg_bounds" | "arg_bound" => {
                let arg = self.parse_arg_ref()?;
                consume_sep(self);
                let (lo, _, _) = self.expect_int("lower bound")?;
                consume_sep(self);
                let (hi, _, _) = self.expect_int("upper bound")?;
                PreClause::ArgBounds {
                    arg,
                    lo,
                    hi,
                    line: at.line,
                    col: at.col,
                }
            }
            "has_world_token" => {
                let (val_s, vl, vc) = self.expect_ident("`true` or `false`")?;
                let value = match val_s.as_str() {
                    "true" => true,
                    "false" => false,
                    _ => {
                        return Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("expected `true` or `false`, got `{val_s}`"),
                            vl,
                            vc,
                        ));
                    }
                };
                PreClause::HasWorldToken {
                    value,
                    line: at.line,
                    col: at.col,
                }
            }
            _ => {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("unsupported `@pre` clause `{kind}`"),
                    kl,
                    kc,
                ));
            }
        };
        if call_paren {
            self.expect(&TokKind::RParen, "`)` closing `@pre` arguments")?;
        }
        if outer_paren {
            self.expect(&TokKind::RParen, "`)` closing `@pre(...)`")?;
        }
        Ok(clause)
    }

    fn parse_param_type(&mut self) -> Result<ParamKind, StructuredError> {
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Amp)) {
            self.bump();
            let is_mut = if self.is_ident("mut") {
                self.bump();
                true
            } else {
                false
            };
            self.expect(&TokKind::LBracket, "`[` in slice type")?;
            let (elem, el, ec) = self.expect_ident("`u8`")?;
            if elem != "u8" {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!(
                        "only byte slices `&[u8]` / `&mut [u8]` are supported, got `&[{elem}]`"
                    ),
                    el,
                    ec,
                ));
            }
            self.expect(&TokKind::RBracket, "`]` in slice type")?;
            return Ok(if is_mut {
                ParamKind::BufMut
            } else {
                ParamKind::BufRo
            });
        }
        let (ty_name, tl, tc) = self.expect_ident("parameter type")?;
        match ty_name.as_str() {
            "u64" | "i64" | "usize" => Ok(ParamKind::Scalar),
            _ => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!(
                    "unsupported parameter type `{ty_name}` (expected `&[u8]`, `&mut [u8]`, `u64`, `i64`, or `usize`)"
                ),
                tl,
                tc,
            )),
        }
    }

    fn parse_block(&mut self) -> Result<Vec<Stmt>, StructuredError> {
        let open = self.expect(&TokKind::LBrace, "`{`")?;
        self.enter_depth(open.line, open.col)?;
        let mut stmts = Vec::new();
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if self.peek().is_none() {
                self.leave_depth();
                let (l, c) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "unexpected EOF before closing `}`",
                    l,
                    c,
                ));
            }
            let stmt = match self.parse_stmt() {
                Ok(s) => s,
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
            };
            stmts.push(stmt);
        }
        self.expect(&TokKind::RBrace, "`}`")?;
        self.leave_depth();
        Ok(stmts)
    }

    fn parse_invariant_clauses(&mut self) -> Result<Vec<(String, usize)>, StructuredError> {
        let mut out = Vec::new();
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::At)) {
            let Some(at) = self.bump() else {
                break;
            };
            let (kw, kl, kc) = self.expect_ident("`invariant`")?;
            if kw != "invariant" && kw != "inv" {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("expected `@invariant(...)`, got `@{kw}`"),
                    kl,
                    kc,
                ));
            }
            self.expect(&TokKind::LParen, "`(` after `@invariant`")?;
            let mut paren_depth = 1usize;
            let mut parts = Vec::new();
            while paren_depth > 0 {
                let Some(tok) = self.bump() else {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        "unterminated `@invariant(...)` clause",
                        at.line,
                        at.col,
                    ));
                };
                match tok.kind {
                    TokKind::LParen => {
                        paren_depth += 1;
                        parts.push("(".to_string());
                    }
                    TokKind::RParen => {
                        paren_depth -= 1;
                        if paren_depth > 0 {
                            parts.push(")".to_string());
                        }
                    }
                    other => parts.push(render_tok(&other)),
                }
            }
            let clause = parts.join(" ");
            if clause.trim().is_empty() {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "empty `@invariant()` clause",
                    at.line,
                    at.col,
                ));
            }
            out.push((clause, at.line));
        }
        Ok(out)
    }

    fn parse_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let pending_invs = if matches!(self.peek().map(|t| &t.kind), Some(TokKind::At)) {
            self.parse_invariant_clauses()?
        } else {
            Vec::new()
        };

        if !pending_invs.is_empty() && !self.is_ident("for") {
            let (_, line) = pending_invs[0];
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "`@invariant(...)` must immediately precede a `for` loop",
                line,
                1,
            ));
        }

        if self.is_ident("for") {
            return self.parse_for_stmt(pending_invs);
        }
        if self.is_ident("let") {
            return self.parse_let_stmt();
        }
        if self.is_ident("if") {
            return self.parse_if_stmt();
        }
        if self.is_ident("split_mut") || self.is_ident("par_split_mut") {
            return self.parse_split_stmt();
        }
        if self.is_ident("return") {
            let (l, c) = self.expect_kw("return")?;
            let expr = self.parse_expr()?;
            self.expect(&TokKind::Semi, "`;` after `return`")?;
            return Ok(Stmt::Return {
                expr,
                line: l,
                col: c,
            });
        }
        if self.is_ident("break") {
            let (l, c) = self.expect_kw("break")?;
            self.expect(&TokKind::Semi, "`;` after `break`")?;
            return Ok(Stmt::Break {
                cond: None,
                line: l,
                col: c,
            });
        }
        if self.is_ident("break_if") {
            let (l, c) = self.expect_kw("break_if")?;
            self.expect(&TokKind::LParen, "`(` after `break_if`")?;
            let cond = self.parse_expr()?;
            self.expect(&TokKind::RParen, "`)` after `break_if` condition")?;
            self.expect(&TokKind::Semi, "`;` after `break_if(...)`")?;
            return Ok(Stmt::Break {
                cond: Some(cond),
                line: l,
                col: c,
            });
        }

        // Assignment, field store, or buffer store:
        // - `buf.store_be_u32(off, val);`
        // - `hdr.field = val;`
        // - `buf[off] = val;`
        // - `x = expr;` / `x += expr;` / `x ^= expr;` / ...
        let (name, l, c) = self.expect_ident("statement")?;
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Dot)) {
            self.bump();
            let (member, ml, mc) = self.expect_ident("field or store method")?;
            if let Some(store_ty) = parse_buf_store_method(&member) {
                self.expect(&TokKind::LParen, "`(`")?;
                let offset = self.parse_expr()?;
                self.expect(&TokKind::Comma, "`,`")?;
                let val = self.parse_expr()?;
                self.expect(&TokKind::RParen, "`)`")?;
                self.expect(&TokKind::Semi, "`;`")?;
                return Ok(Stmt::BufStore {
                    buf: name,
                    ty: store_ty,
                    offset,
                    val,
                    line: l,
                    col: c,
                });
            }
            self.expect(&TokKind::Eq, "`=` for struct field write")?;
            let val = self.parse_expr()?;
            self.expect(&TokKind::Semi, "`;`")?;
            return Ok(Stmt::FieldWrite {
                view: name,
                field: member,
                val,
                line: ml,
                col: mc,
            });
        }

        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LBracket)) {
            self.bump();
            let offset = self.parse_expr()?;
            self.expect(&TokKind::RBracket, "`]`")?;
            self.expect(&TokKind::Eq, "`=`")?;
            let val = self.parse_expr()?;
            self.expect(&TokKind::Semi, "`;`")?;
            return Ok(Stmt::BufStore {
                buf: name,
                ty: WireFieldType::U8,
                offset,
                val,
                line: l,
                col: c,
            });
        }

        let op_tok = self.bump().ok_or_else(|| {
            StructuredError::new(E_STRUCTURED_PARSE, "expected assignment operator", l, c)
        })?;
        let rhs = self.parse_expr()?;
        self.expect(&TokKind::Semi, "`;` after assignment")?;
        let expr = match op_tok.kind {
            TokKind::Eq => rhs,
            TokKind::PlusEq => Expr::Binary {
                op: BinOp::Add,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::MinusEq => Expr::Binary {
                op: BinOp::Sub,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::XorEq => Expr::Binary {
                op: BinOp::Bxor,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::OrEq => Expr::Binary {
                op: BinOp::Bor,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            TokKind::AndEq => Expr::Binary {
                op: BinOp::Band,
                lhs: Box::new(Expr::Var(name.clone(), l, c)),
                rhs: Box::new(rhs),
                line: op_tok.line,
                col: op_tok.col,
            },
            other => {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("expected assignment operator, got `{other:?}`"),
                    op_tok.line,
                    op_tok.col,
                ));
            }
        };
        Ok(Stmt::AssignScalar {
            name,
            expr,
            line: l,
            col: c,
        })
    }

    fn parse_let_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let (l, c) = self.expect_kw("let")?;
        let mutable = if self.is_ident("mut") {
            self.bump();
            true
        } else {
            false
        };
        let (name, _, _) = self.expect_ident("variable name")?;
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Colon)) {
            self.bump();
            let (ty_name, tl, tc) = self.expect_ident("local type annotation")?;
            if ty_name != "u64" && ty_name != "i64" && ty_name != "usize" {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("unsupported local scalar type `{ty_name}`"),
                    tl,
                    tc,
                ));
            }
        }
        self.expect(&TokKind::Eq, "`=` in `let` binding")?;

        // Check for packed struct view constructor: `Frame::view(buf, off)` / `Frame::view_mut(buf, off)`.
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Ident(_)))
            && matches!(self.peek_n(1).map(|t| &t.kind), Some(TokKind::ColonColon))
        {
            let (struct_name, _, _) = self.expect_ident("struct name")?;
            self.expect(&TokKind::ColonColon, "`::`")?;
            let (ctor, cl, cc) = self.expect_ident("`view` or `view_mut`")?;
            let ctor_mut = match ctor.as_str() {
                "view" | "view_at" => false,
                "view_mut" | "view_mut_at" => true,
                _ => {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!("unknown struct view constructor `{struct_name}::{ctor}`"),
                        cl,
                        cc,
                    ));
                }
            };
            if ctor_mut && !mutable {
                return Err(StructuredError::new(
                    E_STRUCTURED_RO_WRITE,
                    format!(
                        "`{struct_name}::{ctor}` requires `let mut {name} = ...` mutable view binding"
                    ),
                    l,
                    c,
                ));
            }
            self.expect(&TokKind::LParen, "`(`")?;
            let (buf_name, _, _) = self.expect_ident("buffer parameter name")?;
            self.expect(&TokKind::Comma, "`,`")?;
            let offset = self.parse_expr()?;
            self.expect(&TokKind::RParen, "`)`")?;
            self.expect(&TokKind::Semi, "`;`")?;
            return Ok(Stmt::LetStructView {
                name,
                mutable: ctor_mut,
                struct_name,
                buf_name,
                offset,
                line: l,
                col: c,
            });
        }

        let init = self.parse_expr()?;
        self.expect(&TokKind::Semi, "`;` after `let` binding")?;
        Ok(Stmt::LetScalar {
            name,
            mutable,
            init,
            line: l,
            col: c,
        })
    }

    fn parse_if_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let (l, c) = self.expect_kw("if")?;
        let cond = self.parse_expr()?;
        let then_body = self.parse_block()?;
        let else_body = if self.is_ident("else") {
            let else_tok = self.bump();
            if self.is_ident("if") {
                let (el, ec) = else_tok.map(|t| (t.line, t.col)).unwrap_or((l, c));
                self.enter_depth(el, ec)?;
                let nested = self.parse_if_stmt();
                self.leave_depth();
                vec![nested?]
            } else {
                self.parse_block()?
            }
        } else {
            Vec::new()
        };
        Ok(Stmt::If {
            cond,
            then_body,
            else_body,
            line: l,
            col: c,
        })
    }

    fn parse_for_stmt(
        &mut self,
        mut invariants: Vec<(String, usize)>,
    ) -> Result<Stmt, StructuredError> {
        let (l, c) = self.expect_kw("for")?;
        let (iter_var, _, _) = self.expect_ident("loop iterator variable")?;
        self.expect_kw("in")?;
        let (start_val, sl, sc) = self.expect_int("`0`")?;
        if start_val != 0 {
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("`for` loop range must start at `0..`, got `{start_val}..`"),
                sl,
                sc,
            ));
        }
        self.expect(&TokKind::DotDot, "`..`")?;
        let bound_start = self.pos;
        let bound = self.parse_expr()?;
        let bound_text = self.tokens[bound_start..self.pos]
            .iter()
            .map(|t| render_tok(&t.kind))
            .collect::<Vec<_>>()
            .join(" ");
        if matches!(self.peek().map(|t| &t.kind), Some(TokKind::At)) {
            let inline_invs = self.parse_invariant_clauses()?;
            invariants.extend(inline_invs);
        }
        let body = self.parse_block()?;
        Ok(Stmt::For {
            iter_var,
            bound,
            bound_text,
            invariants,
            body,
            line: l,
            col: c,
        })
    }

    fn parse_split_stmt(&mut self) -> Result<Stmt, StructuredError> {
        let (kw, l, c) = self.expect_ident("`split_mut` or `par_split_mut`")?;
        let kind = match kw.as_str() {
            "split_mut" => SplitAnnotationKind::SplitMut,
            "par_split_mut" => SplitAnnotationKind::ParSplitMut,
            _ => {
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    format!("unexpected split keyword `{kw}`"),
                    l,
                    c,
                ));
            }
        };
        self.expect(&TokKind::LParen, "`(`")?;
        let (parent_buf, _, _) = self.expect_ident("buffer to split")?;
        self.expect(&TokKind::Comma, "`,`")?;
        let (split_offset, _, _) = self.expect_int("static split byte offset")?;
        self.expect(&TokKind::RParen, "`)`")?;
        let open = self.expect(&TokKind::LBrace, "`{`")?;
        self.enter_depth(open.line, open.col)?;
        self.expect(&TokKind::Pipe, "`|` opening split bindings")?;
        let (left_name, _, _) = self.expect_ident("left sub-slice name")?;
        self.expect(&TokKind::Comma, "`,`")?;
        let (right_name, _, _) = self.expect_ident("right sub-slice name")?;
        self.expect(&TokKind::Pipe, "`|` closing split bindings")?;
        let mut body = Vec::new();
        while !matches!(self.peek().map(|t| &t.kind), Some(TokKind::RBrace)) {
            if self.peek().is_none() {
                self.leave_depth();
                let (el, ec) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "unexpected EOF inside split block",
                    el,
                    ec,
                ));
            }
            match self.parse_stmt() {
                Ok(s) => body.push(s),
                Err(e) => {
                    self.leave_depth();
                    return Err(e);
                }
            }
        }
        self.expect(&TokKind::RBrace, "`}`")?;
        self.leave_depth();
        Ok(Stmt::Split {
            kind,
            parent_buf,
            split_offset,
            left_name,
            right_name,
            body,
            line: l,
            col: c,
        })
    }

    fn parse_expr(&mut self) -> Result<Expr, StructuredError> {
        self.parse_bitor()
    }

    fn parse_bitor(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Pipe)) {
            let Some(tok) = self.bump() else {
                break;
            };
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Binary {
                op: BinOp::Bor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: tok.line,
                col: tok.col,
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Caret)) {
            let Some(tok) = self.bump() else {
                break;
            };
            let rhs = self.parse_bitand()?;
            lhs = Expr::Binary {
                op: BinOp::Bxor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: tok.line,
                col: tok.col,
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_cmp()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Amp)) {
            let Some(tok) = self.bump() else {
                break;
            };
            let rhs = self.parse_cmp()?;
            lhs = Expr::Binary {
                op: BinOp::Band,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: tok.line,
                col: tok.col,
            };
        }
        Ok(lhs)
    }

    fn parse_cmp(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_shift()?;
        while let Some(tok) = self.peek() {
            let op = match tok.kind {
                TokKind::EqEq => BinOp::Eq,
                TokKind::Ne => BinOp::Ne,
                TokKind::Lt => BinOp::Ult,
                TokKind::Le => BinOp::Ule,
                TokKind::Gt => BinOp::Ugt,
                TokKind::Ge => BinOp::Uge,
                _ => break,
            };
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_shift()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_add()?;
        while let Some(tok) = self.peek() {
            let op = match tok.kind {
                TokKind::Shl => BinOp::Shl,
                TokKind::Shr => BinOp::Shr,
                _ => break,
            };
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_add()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_mul()?;
        while let Some(tok) = self.peek() {
            let op = match tok.kind {
                TokKind::Plus => BinOp::Add,
                TokKind::Minus => BinOp::Sub,
                _ => break,
            };
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_mul()?;
            lhs = Expr::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, StructuredError> {
        let mut lhs = self.parse_unary()?;
        while matches!(self.peek().map(|t| &t.kind), Some(TokKind::Star)) {
            let Some(t) = self.bump() else {
                break;
            };
            let rhs = self.parse_unary()?;
            lhs = Expr::Binary {
                op: BinOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
                line: t.line,
                col: t.col,
            };
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, StructuredError> {
        let Some(tok) = self.peek() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "unexpected EOF in expression",
                l,
                c,
            ));
        };
        let op = match tok.kind {
            TokKind::Bang => Some(UnaryOp::LogicalNot),
            TokKind::Tilde => Some(UnaryOp::BitNot),
            TokKind::Minus => Some(UnaryOp::Neg),
            _ => None,
        };
        if let Some(uop) = op {
            let Some(t) = self.bump() else {
                let (l, c) = self.eof_span();
                return Err(StructuredError::new(
                    E_STRUCTURED_PARSE,
                    "unexpected EOF in unary expression",
                    l,
                    c,
                ));
            };
            self.enter_depth(t.line, t.col)?;
            let inner = self.parse_unary();
            self.leave_depth();
            return Ok(Expr::Unary {
                op: uop,
                expr: Box::new(inner?),
                line: t.line,
                col: t.col,
            });
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<Expr, StructuredError> {
        let Some(tok) = self.bump() else {
            let (l, c) = self.eof_span();
            return Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                "unexpected EOF in primary expression",
                l,
                c,
            ));
        };
        match tok.kind {
            TokKind::Int(v) => Ok(Expr::Int(v, tok.line, tok.col)),
            TokKind::LParen => {
                self.enter_depth(tok.line, tok.col)?;
                let inner = self.parse_expr();
                self.leave_depth();
                let inner = inner?;
                self.expect(&TokKind::RParen, "`)`")?;
                Ok(inner)
            }
            TokKind::Ident(name) => {
                // Signed comparison intrinsics: `slt(a, b)`, `sle(a, b)`.
                if (name == "slt" || name == "sle")
                    && matches!(self.peek().map(|t| &t.kind), Some(TokKind::LParen))
                {
                    self.bump();
                    self.enter_depth(tok.line, tok.col)?;
                    let res = (|| -> Result<Expr, StructuredError> {
                        let lhs = self.parse_expr()?;
                        self.expect(&TokKind::Comma, "`,`")?;
                        let rhs = self.parse_expr()?;
                        self.expect(&TokKind::RParen, "`)`")?;
                        Ok(Expr::SignedCmp {
                            is_le: name == "sle",
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                            line: tok.line,
                            col: tok.col,
                        })
                    })();
                    self.leave_depth();
                    return res;
                }
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::Dot)) {
                    self.bump();
                    let (member, ml, mc) = self.expect_ident("field or load method")?;
                    if let Some(load_ty) = parse_buf_load_method(&member) {
                        self.expect(&TokKind::LParen, "`(`")?;
                        self.enter_depth(ml, mc)?;
                        let res = (|| -> Result<Expr, StructuredError> {
                            let offset = self.parse_expr()?;
                            self.expect(&TokKind::RParen, "`)`")?;
                            Ok(Expr::BufLoad {
                                buf: name,
                                ty: load_ty,
                                offset: Box::new(offset),
                                line: ml,
                                col: mc,
                            })
                        })();
                        self.leave_depth();
                        return res;
                    }
                    return Ok(Expr::FieldRead {
                        view: name,
                        field: member,
                        line: ml,
                        col: mc,
                    });
                }
                if matches!(self.peek().map(|t| &t.kind), Some(TokKind::LBracket)) {
                    self.bump();
                    self.enter_depth(tok.line, tok.col)?;
                    let res = (|| -> Result<Expr, StructuredError> {
                        let offset = self.parse_expr()?;
                        self.expect(&TokKind::RBracket, "`]`")?;
                        Ok(Expr::BufLoad {
                            buf: name,
                            ty: WireFieldType::U8,
                            offset: Box::new(offset),
                            line: tok.line,
                            col: tok.col,
                        })
                    })();
                    self.leave_depth();
                    return res;
                }
                Ok(Expr::Var(name, tok.line, tok.col))
            }
            other => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("unexpected token `{other:?}` in expression"),
                tok.line,
                tok.col,
            )),
        }
    }
}

fn parse_buf_load_method(name: &str) -> Option<WireFieldType> {
    match name {
        "load_u8" => Some(WireFieldType::U8),
        "load_be_u16" => Some(WireFieldType::U16Be),
        "load_be_u32" => Some(WireFieldType::U32Be),
        "load_be_u64" => Some(WireFieldType::U64Be),
        "load_le_u16" | "load_u16" => Some(WireFieldType::U16Le),
        "load_le_u32" | "load_u32" => Some(WireFieldType::U32Le),
        "load_le_u64" | "load_u64" => Some(WireFieldType::U64Le),
        _ => None,
    }
}

fn parse_buf_store_method(name: &str) -> Option<WireFieldType> {
    match name {
        "store_u8" => Some(WireFieldType::U8),
        "store_be_u16" => Some(WireFieldType::U16Be),
        "store_be_u32" => Some(WireFieldType::U32Be),
        "store_be_u64" => Some(WireFieldType::U64Be),
        "store_le_u16" | "store_u16" => Some(WireFieldType::U16Le),
        "store_le_u32" | "store_u32" => Some(WireFieldType::U32Le),
        "store_le_u64" | "store_u64" => Some(WireFieldType::U64Le),
        _ => None,
    }
}

fn render_tok(kind: &TokKind) -> String {
    match kind {
        TokKind::Ident(s) => s.clone(),
        TokKind::Int(v) => v.to_string(),
        TokKind::At => "@".to_string(),
        TokKind::Hash => "#".to_string(),
        TokKind::LParen => "(".to_string(),
        TokKind::RParen => ")".to_string(),
        TokKind::LBrace => "{".to_string(),
        TokKind::RBrace => "}".to_string(),
        TokKind::LBracket => "[".to_string(),
        TokKind::RBracket => "]".to_string(),
        TokKind::Comma => ",".to_string(),
        TokKind::Colon => ":".to_string(),
        TokKind::ColonColon => "::".to_string(),
        TokKind::Semi => ";".to_string(),
        TokKind::Dot => ".".to_string(),
        TokKind::DotDot => "..".to_string(),
        TokKind::Arrow => "->".to_string(),
        TokKind::Plus => "+".to_string(),
        TokKind::Minus => "-".to_string(),
        TokKind::Star => "*".to_string(),
        TokKind::Amp => "&".to_string(),
        TokKind::Pipe => "|".to_string(),
        TokKind::Caret => "^".to_string(),
        TokKind::Bang => "!".to_string(),
        TokKind::Tilde => "~".to_string(),
        TokKind::Shl => "<<".to_string(),
        TokKind::Shr => ">>".to_string(),
        TokKind::Eq => "=".to_string(),
        TokKind::EqEq => "==".to_string(),
        TokKind::Ne => "!=".to_string(),
        TokKind::Lt => "<".to_string(),
        TokKind::Le => "<=".to_string(),
        TokKind::Gt => ">".to_string(),
        TokKind::Ge => ">=".to_string(),
        TokKind::PlusEq => "+=".to_string(),
        TokKind::MinusEq => "-=".to_string(),
        TokKind::XorEq => "^=".to_string(),
        TokKind::OrEq => "|=".to_string(),
        TokKind::AndEq => "&=".to_string(),
    }
}

// ============================================================================
// Deterministic Lowerer -> Canonical StoreWorld `.nssa`
// ============================================================================

#[derive(Clone, Debug)]
enum ViewBaseOffset {
    Const(u64),
    Reg(String),
}

#[derive(Clone, Debug)]
enum VarBinding {
    Scalar {
        reg: String,
        mutable: bool,
    },
    Buffer {
        base_reg: String,
        base_offset: u64,
        static_len: Option<u64>,
        writable: bool,
        frozen: bool,
        parent_bufs: Vec<String>,
    },
    StructView {
        struct_name: String,
        base_reg: String,
        base_offset: ViewBaseOffset,
        static_buf_len: Option<u64>,
        writable: bool,
        parent_bufs: Vec<String>,
    },
}

struct Lowerer {
    structs: BTreeMap<String, PackedStructDef>,
    vars: BTreeMap<String, VarBinding>,
    defined: BTreeSet<String>,
    frozen_loop_vars: BTreeSet<String>,
    next_reg: usize,
    loop_depth: usize,
    next_loop_index: usize,
    lines: Vec<String>,
    spans: Vec<SourceSpan>,
    loop_invariants: Vec<StructuredLoopInvariant>,
    split_annotations: Vec<DisjointSplitAnnotation>,
}

impl Lowerer {
    fn new(packed_structs: &[PackedStructDef]) -> Self {
        let mut structs = BTreeMap::new();
        for def in packed_structs {
            structs.insert(def.name.clone(), def.clone());
        }
        Self {
            structs,
            vars: BTreeMap::new(),
            defined: BTreeSet::new(),
            frozen_loop_vars: BTreeSet::new(),
            next_reg: 0,
            loop_depth: 0,
            next_loop_index: 0,
            lines: Vec::new(),
            spans: Vec::new(),
            loop_invariants: Vec::new(),
            split_annotations: Vec::new(),
        }
    }

    fn alloc_reg(&mut self) -> String {
        let id = self.next_reg;
        self.next_reg += 1;
        format!("%v{id}")
    }

    fn emit(&mut self, indent: usize, text: String, src_line: usize, src_col: usize, kind: &str) {
        let pad = "  ".repeat(indent);
        self.lines.push(format!("{pad}{text}"));
        let nssa_line = self.lines.len();
        self.spans.push(SourceSpan {
            nssa_line,
            src_line,
            src_col,
            kind: kind.to_string(),
        });
    }

    fn resolve_arg_ref(
        params: &[FnParam],
        arg: &ArgRef,
        line: usize,
        col: usize,
    ) -> Result<usize, StructuredError> {
        match arg {
            ArgRef::Index(idx) => {
                if *idx >= params.len() || *idx >= 4 {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!("@pre arg index {idx} out of range"),
                        line,
                        col,
                    ));
                }
                Ok(*idx)
            }
            ArgRef::Name(name) => params
                .iter()
                .position(|p| p.name == *name)
                .ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_UNINIT_VAR,
                        format!("@pre references unknown parameter `{name}`"),
                        line,
                        col,
                    )
                })
                .and_then(|idx| {
                    if idx >= 4 {
                        Err(StructuredError::new(
                            E_STRUCTURED_PARSE,
                            format!("@pre parameter `{name}` (index {idx}) exceeds StoreWorld arg cap 0..4"),
                            line,
                            col,
                        ))
                    } else {
                        Ok(idx)
                    }
                }),
        }
    }

    fn check_static_bounds(
        buf_name: &str,
        static_len: Option<u64>,
        off: u64,
        access_len: u64,
        line: usize,
        col: usize,
    ) -> Result<(), StructuredError> {
        if let Some(limit) = static_len {
            let end = off.checked_add(access_len).ok_or_else(|| {
                StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!("offset overflow accessing `{buf_name}`"),
                    line,
                    col,
                )
            })?;
            if end > limit {
                return Err(StructuredError::new(
                    E_STRUCTURED_BOUNDS_OOB,
                    format!(
                        "static bounds check failed on `{buf_name}`: [{off}..{end}) exceeds extent {limit}"
                    ),
                    line,
                    col,
                ));
            }
        }
        Ok(())
    }

    fn lower_offset_with_base(
        &mut self,
        indent: usize,
        base_offset: u64,
        expr: &Expr,
    ) -> Result<(String, Option<u64>), StructuredError> {
        if let Expr::Int(imm, l, c) = expr {
            let total = base_offset.checked_add(*imm).ok_or_else(|| {
                StructuredError::new(E_STRUCTURED_BOUNDS_OOB, "static offset overflow", *l, *c)
            })?;
            return Ok((total.to_string(), Some(total)));
        }
        let op = self.lower_operand(indent, expr)?;
        if base_offset == 0 {
            return Ok((op, None));
        }
        let (l, c) = expr.span();
        let sum_reg = self.alloc_reg();
        self.emit(
            indent,
            format!("{sum_reg} = i64.add {op}, {base_offset}"),
            l,
            c,
            "offset_add",
        );
        Ok((sum_reg, None))
    }

    fn check_ancestors_not_frozen(
        &self,
        view: &str,
        parent_bufs: &[String],
        line: usize,
        col: usize,
    ) -> Result<(), StructuredError> {
        for anc in parent_bufs {
            if let Some(VarBinding::Buffer {
                base_reg: _,
                base_offset: _,
                static_len: _,
                writable: _,
                frozen,
                parent_bufs: _,
            }) = self.vars.get(anc)
            {
                if *frozen {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARENT_FROZEN,
                        format!(
                            "struct view `{view}` cannot access frozen ancestor buffer `{anc}` while split"
                        ),
                        line,
                        col,
                    ));
                }
            }
        }
        Ok(())
    }

    fn lookup_buffer(
        &self,
        name: &str,
        need_write: bool,
        line: usize,
        col: usize,
    ) -> Result<(String, u64, Option<u64>, Vec<String>), StructuredError> {
        match self.vars.get(name) {
            Some(VarBinding::Buffer {
                base_reg,
                base_offset,
                static_len,
                writable,
                frozen,
                parent_bufs,
            }) => {
                if *frozen {
                    return Err(StructuredError::new(
                        E_STRUCTURED_PARENT_FROZEN,
                        format!(
                            "parent buffer `{name}` is frozen while split across disjoint sub-slices"
                        ),
                        line,
                        col,
                    ));
                }
                if need_write && !*writable {
                    return Err(StructuredError::new(
                        E_STRUCTURED_RO_WRITE,
                        format!("cannot write through read-only buffer `{name}`"),
                        line,
                        col,
                    ));
                }
                Ok((
                    base_reg.clone(),
                    *base_offset,
                    *static_len,
                    parent_bufs.clone(),
                ))
            }
            Some(_) => Err(StructuredError::new(
                E_STRUCTURED_PARSE,
                format!("`{name}` is not a buffer"),
                line,
                col,
            )),
            None => Err(StructuredError::new(
                E_STRUCTURED_UNINIT_VAR,
                format!("use of undeclared buffer `{name}`"),
                line,
                col,
            )),
        }
    }

    fn lower_operand(&mut self, indent: usize, expr: &Expr) -> Result<String, StructuredError> {
        match expr {
            Expr::Int(v, _, _) => Ok(v.to_string()),
            Expr::Var(name, l, c) => {
                if !self.defined.contains(name) {
                    return Err(StructuredError::new(
                        E_STRUCTURED_UNINIT_VAR,
                        format!("use of uninitialized variable `{name}`"),
                        *l,
                        *c,
                    ));
                }
                match self.vars.get(name) {
                    Some(VarBinding::Scalar { reg, mutable: _ }) => Ok(reg.clone()),
                    Some(_) => Err(StructuredError::new(
                        E_STRUCTURED_PARSE,
                        format!("`{name}` is not a scalar value"),
                        *l,
                        *c,
                    )),
                    None => Err(StructuredError::new(
                        E_STRUCTURED_UNINIT_VAR,
                        format!("use of undeclared variable `{name}`"),
                        *l,
                        *c,
                    )),
                }
            }
            _ => {
                let dst = self.alloc_reg();
                self.lower_expr_into(indent, expr, &dst)?;
                Ok(dst)
            }
        }
    }

    fn lower_expr_into(
        &mut self,
        indent: usize,
        expr: &Expr,
        dst: &str,
    ) -> Result<(), StructuredError> {
        match expr {
            Expr::Int(v, l, c) => {
                self.emit(indent, format!("{dst} = const {v}"), *l, *c, "const");
                Ok(())
            }
            Expr::Var(name, l, c) => {
                let src = self.lower_operand(indent, expr)?;
                if src != dst {
                    self.emit(indent, format!("{dst} = copy {src}"), *l, *c, "copy");
                }
                let _ = (name, l, c);
                Ok(())
            }
            Expr::FieldRead {
                view,
                field,
                line,
                col,
            } => {
                let (struct_name, base_reg, base_offset, static_buf_len, parent_bufs) =
                    match self.vars.get(view) {
                        Some(VarBinding::StructView {
                            struct_name,
                            base_reg,
                            base_offset,
                            static_buf_len,
                            writable: _,
                            parent_bufs,
                        }) => (
                            struct_name.clone(),
                            base_reg.clone(),
                            base_offset.clone(),
                            *static_buf_len,
                            parent_bufs.clone(),
                        ),
                        Some(_) => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_PARSE,
                                format!("`{view}` is not a packed struct view"),
                                *line,
                                *col,
                            ));
                        }
                        None => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_UNINIT_VAR,
                                format!("use of undeclared struct view `{view}`"),
                                *line,
                                *col,
                            ));
                        }
                    };
                self.check_ancestors_not_frozen(view, &parent_bufs, *line, *col)?;
                let def = self.structs.get(&struct_name).cloned().ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_UNKNOWN_STRUCT,
                        format!("unknown struct `{struct_name}`"),
                        *line,
                        *col,
                    )
                })?;
                let f = def.field(field).ok_or_else(|| {
                    StructuredError::new(
                        E_STRUCTURED_UNKNOWN_FIELD,
                        format!("unknown field `{field}` on packed struct `{struct_name}`"),
                        *line,
                        *col,
                    )
                })?;
                let off_op = match base_offset {
                    ViewBaseOffset::Const(base_off) => {
                        let abs_off = base_off.checked_add(f.offset).ok_or_else(|| {
                            StructuredError::new(
                                E_STRUCTURED_BOUNDS_OOB,
                                "field offset overflow",
                                *line,
                                *col,
                            )
                        })?;
                        Self::check_static_bounds(
                            view,
                            static_buf_len,
                            abs_off,
                            f.ty.byte_len(),
                            *line,
                            *col,
                        )?;
                        abs_off.to_string()
                    }
                    ViewBaseOffset::Reg(base_r) => {
                        if f.offset == 0 {
                            base_r
                        } else {
                            let tmp = self.alloc_reg();
                            self.emit(
                                indent,
                                format!("{tmp} = i64.add {base_r}, {}", f.offset),
                                *line,
                                *col,
                                "field_offset",
                            );
                            tmp
                        }
                    }
                };
                self.emit(
                    indent,
                    format!("{dst} = {} {base_reg}, {off_op}", f.ty.nssa_load_op()),
                    *line,
                    *col,
                    "struct_field_load",
                );
                Ok(())
            }
            Expr::BufLoad {
                buf,
                ty,
                offset,
                line,
                col,
            } => {
                let (base_reg, base_off, static_len, _) =
                    self.lookup_buffer(buf, false, *line, *col)?;
                let (off_op, static_off) = self.lower_offset_with_base(indent, base_off, offset)?;
                if let Some(abs_off) = static_off {
                    let rel_off = abs_off.saturating_sub(base_off);
                    Self::check_static_bounds(
                        buf,
                        static_len,
                        rel_off,
                        ty.byte_len(),
                        *line,
                        *col,
                    )?;
                }
                self.emit(
                    indent,
                    format!("{dst} = {} {base_reg}, {off_op}", ty.nssa_load_op()),
                    *line,
                    *col,
                    "buf_load",
                );
                Ok(())
            }
            Expr::Unary {
                op,
                expr,
                line,
                col,
            } => {
                let inner = self.lower_operand(indent, expr)?;
                match op {
                    UnaryOp::LogicalNot => {
                        self.emit(
                            indent,
                            format!("{dst} = i64.eq {inner}, 0"),
                            *line,
                            *col,
                            "unary_not",
                        );
                    }
                    UnaryOp::BitNot => {
                        self.emit(
                            indent,
                            format!("{dst} = i64.xor {inner}, 18446744073709551615"),
                            *line,
                            *col,
                            "unary_bitnot",
                        );
                    }
                    UnaryOp::Neg => {
                        self.emit(
                            indent,
                            format!("{dst} = i64.sub 0, {inner}"),
                            *line,
                            *col,
                            "unary_neg",
                        );
                    }
                }
                Ok(())
            }
            Expr::Binary {
                op,
                lhs,
                rhs,
                line,
                col,
            } => {
                let l_op = self.lower_operand(indent, lhs)?;
                let r_op = self.lower_operand(indent, rhs)?;
                self.emit(
                    indent,
                    format!("{dst} = {} {l_op}, {r_op}", op.nssa_op()),
                    *line,
                    *col,
                    "binop",
                );
                Ok(())
            }
            Expr::SignedCmp {
                is_le,
                lhs,
                rhs,
                line,
                col,
            } => {
                let l_op = self.lower_operand(indent, lhs)?;
                let r_op = self.lower_operand(indent, rhs)?;
                let op_str = if *is_le { "i64.sle" } else { "i64.slt" };
                self.emit(
                    indent,
                    format!("{dst} = {op_str} {l_op}, {r_op}"),
                    *line,
                    *col,
                    "signed_cmp",
                );
                Ok(())
            }
        }
    }

    fn lower_block(
        &mut self,
        stmts: &[Stmt],
        indent: usize,
        is_top_level: bool,
    ) -> Result<bool, StructuredError> {
        let mut saw_return = false;
        let saved_keys: BTreeSet<String> = self.vars.keys().cloned().collect();

        for stmt in stmts {
            if saw_return {
                let (l, c) = stmt_span(stmt);
                return Err(StructuredError::new(
                    E_STRUCTURED_UNREACHABLE_AFTER_RETURN,
                    "unreachable statement after terminal `return`",
                    l,
                    c,
                ));
            }
            match stmt {
                Stmt::LetScalar {
                    name,
                    mutable,
                    init,
                    line,
                    col,
                } => {
                    if self.vars.contains_key(name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("variable shadowing of `{name}` is forbidden"),
                            *line,
                            *col,
                        ));
                    }
                    let reg = self.alloc_reg();
                    self.lower_expr_into(indent, init, &reg)?;
                    self.vars.insert(
                        name.clone(),
                        VarBinding::Scalar {
                            reg,
                            mutable: *mutable,
                        },
                    );
                    self.defined.insert(name.clone());
                }
                Stmt::LetStructView {
                    name,
                    mutable,
                    struct_name,
                    buf_name,
                    offset,
                    line,
                    col,
                } => {
                    if self.vars.contains_key(name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("variable shadowing of `{name}` is forbidden"),
                            *line,
                            *col,
                        ));
                    }
                    let def = self.structs.get(struct_name).cloned().ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_UNKNOWN_STRUCT,
                            format!("unknown packed struct `{struct_name}`"),
                            *line,
                            *col,
                        )
                    })?;
                    let (base_reg, base_off, static_len, mut parent_bufs) =
                        self.lookup_buffer(buf_name, *mutable, *line, *col)?;
                    parent_bufs.push(buf_name.clone());
                    let (off_op, static_off) =
                        self.lower_offset_with_base(indent, base_off, offset)?;
                    let view_offset = if let Some(abs_off) = static_off {
                        let rel_off = abs_off.saturating_sub(base_off);
                        Self::check_static_bounds(
                            buf_name,
                            static_len,
                            rel_off,
                            def.total_bytes,
                            *line,
                            *col,
                        )?;
                        ViewBaseOffset::Const(abs_off)
                    } else {
                        ViewBaseOffset::Reg(off_op)
                    };
                    self.vars.insert(
                        name.clone(),
                        VarBinding::StructView {
                            struct_name: struct_name.clone(),
                            base_reg,
                            base_offset: view_offset,
                            static_buf_len: static_len.map(|l| l.saturating_add(base_off)),
                            writable: *mutable,
                            parent_bufs,
                        },
                    );
                    self.defined.insert(name.clone());
                }
                Stmt::AssignScalar {
                    name,
                    expr,
                    line,
                    col,
                } => {
                    if self.frozen_loop_vars.contains(name) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_LOOP_MUTATION,
                            format!("cannot mutate enclosing loop variable/bound `{name}`"),
                            *line,
                            *col,
                        ));
                    }
                    let reg = match self.vars.get(name) {
                        Some(VarBinding::Scalar { reg, mutable }) => {
                            if !*mutable {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_IMMUTABLE_ASSIGN,
                                    format!("cannot reassign immutable `let` binding `{name}`"),
                                    *line,
                                    *col,
                                ));
                            }
                            reg.clone()
                        }
                        Some(_) => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_PARSE,
                                format!("cannot assign scalar expression to non-scalar `{name}`"),
                                *line,
                                *col,
                            ));
                        }
                        None => {
                            return Err(StructuredError::new(
                                E_STRUCTURED_UNINIT_VAR,
                                format!("assignment to undeclared variable `{name}`"),
                                *line,
                                *col,
                            ));
                        }
                    };
                    self.lower_expr_into(indent, expr, &reg)?;
                    self.defined.insert(name.clone());
                }
                Stmt::FieldWrite {
                    view,
                    field,
                    val,
                    line,
                    col,
                } => {
                    let (struct_name, base_reg, base_offset, static_buf_len, writable, parent_bufs) =
                        match self.vars.get(view) {
                            Some(VarBinding::StructView {
                                struct_name,
                                base_reg,
                                base_offset,
                                static_buf_len,
                                writable,
                                parent_bufs,
                            }) => (
                                struct_name.clone(),
                                base_reg.clone(),
                                base_offset.clone(),
                                *static_buf_len,
                                *writable,
                                parent_bufs.clone(),
                            ),
                            Some(_) => {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_PARSE,
                                    format!("`{view}` is not a packed struct view"),
                                    *line,
                                    *col,
                                ));
                            }
                            None => {
                                return Err(StructuredError::new(
                                    E_STRUCTURED_UNINIT_VAR,
                                    format!("use of undeclared struct view `{view}`"),
                                    *line,
                                    *col,
                                ));
                            }
                        };
                    self.check_ancestors_not_frozen(view, &parent_bufs, *line, *col)?;
                    if !writable {
                        return Err(StructuredError::new(
                            E_STRUCTURED_RO_WRITE,
                            format!("cannot write field `{field}` on read-only view `{view}`"),
                            *line,
                            *col,
                        ));
                    }
                    let def = self.structs.get(&struct_name).cloned().ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_UNKNOWN_STRUCT,
                            format!("unknown struct `{struct_name}`"),
                            *line,
                            *col,
                        )
                    })?;
                    let f = def.field(field).ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_UNKNOWN_FIELD,
                            format!("unknown field `{field}` on packed struct `{struct_name}`"),
                            *line,
                            *col,
                        )
                    })?;
                    let off_op = match base_offset {
                        ViewBaseOffset::Const(base_off) => {
                            let abs_off = base_off.checked_add(f.offset).ok_or_else(|| {
                                StructuredError::new(
                                    E_STRUCTURED_BOUNDS_OOB,
                                    "field offset overflow",
                                    *line,
                                    *col,
                                )
                            })?;
                            Self::check_static_bounds(
                                view,
                                static_buf_len,
                                abs_off,
                                f.ty.byte_len(),
                                *line,
                                *col,
                            )?;
                            abs_off.to_string()
                        }
                        ViewBaseOffset::Reg(base_r) => {
                            if f.offset == 0 {
                                base_r
                            } else {
                                let tmp = self.alloc_reg();
                                self.emit(
                                    indent,
                                    format!("{tmp} = i64.add {base_r}, {}", f.offset),
                                    *line,
                                    *col,
                                    "field_offset",
                                );
                                tmp
                            }
                        }
                    };
                    let val_op = self.lower_operand(indent, val)?;
                    self.emit(
                        indent,
                        format!("{} {base_reg}, {off_op}, {val_op}", f.ty.nssa_store_op()),
                        *line,
                        *col,
                        "struct_field_store",
                    );
                }
                Stmt::BufStore {
                    buf,
                    ty,
                    offset,
                    val,
                    line,
                    col,
                } => {
                    let (base_reg, base_off, static_len, _) =
                        self.lookup_buffer(buf, true, *line, *col)?;
                    let (off_op, static_off) =
                        self.lower_offset_with_base(indent, base_off, offset)?;
                    if let Some(abs_off) = static_off {
                        let rel_off = abs_off.saturating_sub(base_off);
                        Self::check_static_bounds(
                            buf,
                            static_len,
                            rel_off,
                            ty.byte_len(),
                            *line,
                            *col,
                        )?;
                    }
                    let val_op = self.lower_operand(indent, val)?;
                    self.emit(
                        indent,
                        format!("{} {base_reg}, {off_op}, {val_op}", ty.nssa_store_op()),
                        *line,
                        *col,
                        "buf_store",
                    );
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    line,
                    col,
                } => {
                    let cond_op = self.lower_operand(indent, cond)?;
                    self.emit(indent, format!("if {cond_op} {{"), *line, *col, "if");
                    let pre_defined = self.defined.clone();
                    let _ = self.lower_block(then_body, indent + 1, false)?;
                    let then_defined = self.defined.clone();
                    if else_body.is_empty() {
                        self.emit(indent, "}".to_string(), *line, *col, "if_end");
                        self.defined = pre_defined;
                    } else {
                        self.emit(indent, "} else {".to_string(), *line, *col, "else");
                        self.defined = pre_defined;
                        let _ = self.lower_block(else_body, indent + 1, false)?;
                        let else_defined = self.defined.clone();
                        self.emit(indent, "}".to_string(), *line, *col, "if_end");
                        self.defined = then_defined.intersection(&else_defined).cloned().collect();
                    }
                }
                Stmt::For {
                    iter_var,
                    bound,
                    bound_text,
                    invariants,
                    body,
                    line,
                    col,
                } => {
                    if self.vars.contains_key(iter_var) {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("loop iterator `{iter_var}` shadows an existing binding"),
                            *line,
                            *col,
                        ));
                    }
                    let bound_op = self.lower_operand(indent, bound)?;
                    let loop_index = self.next_loop_index;
                    self.next_loop_index += 1;
                    for (clause, inv_line) in invariants {
                        self.emit(
                            indent,
                            format!("// @invariant({clause})"),
                            *inv_line,
                            1,
                            "loop_invariant",
                        );
                        self.loop_invariants.push(StructuredLoopInvariant {
                            loop_index,
                            iter_var: iter_var.clone(),
                            bound_expr: bound_text.clone(),
                            clause: clause.clone(),
                            src_line: *inv_line,
                        });
                    }
                    let iter_reg = self.alloc_reg();
                    self.emit(
                        indent,
                        format!("for {iter_reg} in 0..{bound_op} {{"),
                        *line,
                        *col,
                        "for",
                    );
                    let pre_defined = self.defined.clone();
                    let bound_var_opt = if let Expr::Var(ref bv, _, _) = bound {
                        Some(bv.clone())
                    } else {
                        None
                    };
                    self.vars.insert(
                        iter_var.clone(),
                        VarBinding::Scalar {
                            reg: iter_reg,
                            mutable: false,
                        },
                    );
                    self.defined.insert(iter_var.clone());
                    let inserted_iter = self.frozen_loop_vars.insert(iter_var.clone());
                    let inserted_bound = bound_var_opt
                        .as_ref()
                        .map(|bv| self.frozen_loop_vars.insert(bv.clone()))
                        .unwrap_or(false);
                    self.loop_depth += 1;
                    let body_res = self.lower_block(body, indent + 1, false);
                    self.loop_depth = self.loop_depth.saturating_sub(1);
                    if inserted_iter {
                        self.frozen_loop_vars.remove(iter_var);
                    }
                    if inserted_bound {
                        if let Some(bv) = bound_var_opt {
                            self.frozen_loop_vars.remove(&bv);
                        }
                    }
                    self.vars.remove(iter_var);
                    self.defined = pre_defined;
                    body_res?;
                    self.emit(indent, "}".to_string(), *line, *col, "for_end");
                }
                Stmt::Split {
                    kind,
                    parent_buf,
                    split_offset,
                    left_name,
                    right_name,
                    body,
                    line,
                    col,
                } => {
                    if left_name == right_name
                        || self.vars.contains_key(left_name)
                        || self.vars.contains_key(right_name)
                    {
                        return Err(StructuredError::new(
                            E_STRUCTURED_SHADOWING,
                            format!("split bindings `|{left_name}, {right_name}|` shadow an existing binding"),
                            *line,
                            *col,
                        ));
                    }
                    let (base_reg, base_off, static_len, mut child_parents) =
                        self.lookup_buffer(parent_buf, true, *line, *col)?;
                    child_parents.push(parent_buf.clone());
                    let total_len = static_len.ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            format!(
                                "split on `{parent_buf}` requires a static `@pre writable_const` byte extent"
                            ),
                            *line,
                            *col,
                        )
                    })?;
                    if *split_offset > total_len {
                        return Err(StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            format!(
                                "split offset {split_offset} exceeds `{parent_buf}` extent {total_len}"
                            ),
                            *line,
                            *col,
                        ));
                    }
                    let right_offset = base_off.checked_add(*split_offset).ok_or_else(|| {
                        StructuredError::new(
                            E_STRUCTURED_BOUNDS_OOB,
                            "split right offset overflow",
                            *line,
                            *col,
                        )
                    })?;
                    let right_len = total_len - *split_offset;
                    let kind_label = match kind {
                        SplitAnnotationKind::SplitMut => "split_mut",
                        SplitAnnotationKind::ParSplitMut => "par_split_mut",
                    };
                    self.emit(
                        indent,
                        format!(
                            "// @{kind_label} {parent_buf} @ {split_offset} -> |{left_name}: [0..{split_offset}), {right_name}: [{split_offset}..{total_len})|"
                        ),
                        *line,
                        *col,
                        kind_label,
                    );
                    self.split_annotations.push(DisjointSplitAnnotation {
                        kind: *kind,
                        parent_buf: parent_buf.clone(),
                        split_offset: *split_offset,
                        left_name: left_name.clone(),
                        right_name: right_name.clone(),
                        left_offset: base_off,
                        left_len: *split_offset,
                        right_offset,
                        right_len,
                        src_line: *line,
                    });

                    // Freeze parent buffer for lexical duration of the split block.
                    if let Some(VarBinding::Buffer {
                        base_reg: _,
                        base_offset: _,
                        static_len: _,
                        writable: _,
                        frozen,
                        parent_bufs: _,
                    }) = self.vars.get_mut(parent_buf)
                    {
                        *frozen = true;
                    }
                    self.vars.insert(
                        left_name.clone(),
                        VarBinding::Buffer {
                            base_reg: base_reg.clone(),
                            base_offset: base_off,
                            static_len: Some(*split_offset),
                            writable: true,
                            frozen: false,
                            parent_bufs: child_parents.clone(),
                        },
                    );
                    self.vars.insert(
                        right_name.clone(),
                        VarBinding::Buffer {
                            base_reg,
                            base_offset: right_offset,
                            static_len: Some(right_len),
                            writable: true,
                            frozen: false,
                            parent_bufs: child_parents,
                        },
                    );
                    let res = self.lower_block(body, indent, false);
                    self.vars.remove(left_name);
                    self.vars.remove(right_name);
                    if let Some(VarBinding::Buffer {
                        base_reg: _,
                        base_offset: _,
                        static_len: _,
                        writable: _,
                        frozen,
                        parent_bufs: _,
                    }) = self.vars.get_mut(parent_buf)
                    {
                        *frozen = false;
                    }
                    res?;
                }
                Stmt::Break { cond, line, col } => {
                    if self.loop_depth == 0 {
                        return Err(StructuredError::new(
                            E_STRUCTURED_BREAK_OUTSIDE_LOOP,
                            "`break` / `break_if` is only permitted inside a `for` loop",
                            *line,
                            *col,
                        ));
                    }
                    let cond_op = match cond {
                        Some(expr) => self.lower_operand(indent, expr)?,
                        None => "1".to_string(),
                    };
                    self.emit(
                        indent,
                        format!("break_if {cond_op}"),
                        *line,
                        *col,
                        "break_if",
                    );
                }
                Stmt::Return { expr, line, col } => {
                    if !is_top_level {
                        return Err(StructuredError::new(
                            E_STRUCTURED_NONTERMINAL_RETURN,
                            "`return` is only permitted as the terminal top-level statement",
                            *line,
                            *col,
                        ));
                    }
                    let ret_op = self.lower_operand(indent, expr)?;
                    self.emit(indent, format!("ret {ret_op}"), *line, *col, "ret");
                    saw_return = true;
                }
            }
        }

        // Remove block-scoped locals on block exit so sibling blocks stay clean.
        if !is_top_level {
            let current_keys: Vec<String> = self.vars.keys().cloned().collect();
            for k in current_keys {
                if !saved_keys.contains(&k) {
                    self.vars.remove(&k);
                    self.defined.remove(&k);
                }
            }
        }
        Ok(saw_return)
    }
}

fn stmt_span(stmt: &Stmt) -> (usize, usize) {
    match stmt {
        Stmt::LetScalar {
            name: _,
            mutable: _,
            init: _,
            line,
            col,
        }
        | Stmt::LetStructView {
            name: _,
            mutable: _,
            struct_name: _,
            buf_name: _,
            offset: _,
            line,
            col,
        }
        | Stmt::AssignScalar {
            name: _,
            expr: _,
            line,
            col,
        }
        | Stmt::FieldWrite {
            view: _,
            field: _,
            val: _,
            line,
            col,
        }
        | Stmt::BufStore {
            buf: _,
            ty: _,
            offset: _,
            val: _,
            line,
            col,
        }
        | Stmt::If {
            cond: _,
            then_body: _,
            else_body: _,
            line,
            col,
        }
        | Stmt::For {
            iter_var: _,
            bound: _,
            bound_text: _,
            invariants: _,
            body: _,
            line,
            col,
        }
        | Stmt::Split {
            kind: _,
            parent_buf: _,
            split_offset: _,
            left_name: _,
            right_name: _,
            body: _,
            line,
            col,
        }
        | Stmt::Break { cond: _, line, col }
        | Stmt::Return { expr: _, line, col } => (*line, *col),
    }
}

/// Parse, statically check, lower to canonical StoreWorld `.nssa`, and round-trip verify
/// through `parse_store_world_ssa` + `store_world_to_merkle_node`.
pub fn lower_structured_to_nssa(src: &str) -> Result<LoweredStructuredProgram, StructuredError> {
    let tokens = lex_structured(src)?;
    let mut parser = Parser::new(tokens);
    let unit = parser.parse_unit()?;

    let mut lowerer = Lowerer::new(&unit.packed_structs);

    // Resolve `@pre` clauses and record static buffer extents per parameter index.
    let mut readable_extents: BTreeMap<usize, u64> = BTreeMap::new();
    let mut writable_extents: BTreeMap<usize, u64> = BTreeMap::new();
    let mut writable_tables: BTreeSet<usize> = BTreeSet::new();
    for pre in &unit.pre_clauses {
        match pre {
            PreClause::ReadableConst {
                arg,
                bytes,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&unit.params, arg, *line, *col)?;
                readable_extents.insert(idx, *bytes);
                lowerer.emit(
                    0,
                    format!("@pre readable_const {idx} {bytes}"),
                    *line,
                    *col,
                    "pre_readable_const",
                );
            }
            PreClause::WritableConst {
                arg,
                bytes,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&unit.params, arg, *line, *col)?;
                writable_extents.insert(idx, *bytes);
                readable_extents.entry(idx).or_insert(*bytes);
                lowerer.emit(
                    0,
                    format!("@pre writable_const {idx} {bytes}"),
                    *line,
                    *col,
                    "pre_writable_const",
                );
            }
            PreClause::ReadableSlice {
                ptr_arg,
                len_arg,
                max_len,
                line,
                col,
            } => {
                let p = Lowerer::resolve_arg_ref(&unit.params, ptr_arg, *line, *col)?;
                let l = Lowerer::resolve_arg_ref(&unit.params, len_arg, *line, *col)?;
                lowerer.emit(
                    0,
                    format!("@pre readable_slice {p} {l} {max_len}"),
                    *line,
                    *col,
                    "pre_readable_slice",
                );
            }
            PreClause::WritableTable {
                ptr_arg,
                cap_arg,
                stride,
                max_cap,
                line,
                col,
            } => {
                let p = Lowerer::resolve_arg_ref(&unit.params, ptr_arg, *line, *col)?;
                let c = Lowerer::resolve_arg_ref(&unit.params, cap_arg, *line, *col)?;
                writable_tables.insert(p);
                lowerer.emit(
                    0,
                    format!("@pre writable_table {p} {c} {stride} {max_cap}"),
                    *line,
                    *col,
                    "pre_writable_table",
                );
            }
            PreClause::ArgBounds {
                arg,
                lo,
                hi,
                line,
                col,
            } => {
                let idx = Lowerer::resolve_arg_ref(&unit.params, arg, *line, *col)?;
                lowerer.emit(
                    0,
                    format!("@pre arg_bounds {idx} {lo} {hi}"),
                    *line,
                    *col,
                    "pre_arg_bounds",
                );
            }
            PreClause::HasWorldToken { value, line, col } => {
                lowerer.emit(
                    0,
                    format!("@pre has_world_token {value}"),
                    *line,
                    *col,
                    "pre_world_token",
                );
            }
        }
    }

    if !unit.declared_effects.is_empty() {
        lowerer.emit(
            0,
            format!("// uses {{ {} }}", unit.declared_effects.join(", ")),
            1,
            1,
            "uses_effects",
        );
    }

    // Bind parameters into scope and emit canonical `fn <name>(...) -> i64 {` header.
    let mut param_strs = Vec::with_capacity(unit.params.len());
    for (idx, p) in unit.params.iter().enumerate() {
        let reg = format!("%{}", p.name);
        match p.kind {
            ParamKind::BufRo => {
                param_strs.push(format!("buf.u8 {reg}"));
                lowerer.vars.insert(
                    p.name.clone(),
                    VarBinding::Buffer {
                        base_reg: reg,
                        base_offset: 0,
                        static_len: readable_extents.get(&idx).copied(),
                        writable: false,
                        frozen: false,
                        parent_bufs: Vec::new(),
                    },
                );
            }
            ParamKind::BufMut => {
                let static_len = writable_extents.get(&idx).copied();
                if static_len.is_none() && !writable_tables.contains(&idx) {
                    return Err(StructuredError::new(
                        E_STRUCTURED_RO_WRITE,
                        format!(
                            "mutable buffer parameter `{}` requires an explicit writable `@pre` (`writable_const` or `writable_table`)",
                            p.name
                        ),
                        p.line,
                        1,
                    ));
                }
                param_strs.push(format!("buf.u8 {reg}"));
                lowerer.vars.insert(
                    p.name.clone(),
                    VarBinding::Buffer {
                        base_reg: reg,
                        base_offset: 0,
                        static_len,
                        writable: true,
                        frozen: false,
                        parent_bufs: Vec::new(),
                    },
                );
            }
            ParamKind::Scalar => {
                param_strs.push(format!("{reg}: i64"));
                lowerer.vars.insert(
                    p.name.clone(),
                    VarBinding::Scalar {
                        reg,
                        mutable: false,
                    },
                );
            }
        }
        lowerer.defined.insert(p.name.clone());
    }

    let first_param_line = unit.params.first().map(|p| p.line).unwrap_or(1);
    lowerer.emit(
        0,
        format!("fn {}({}) -> i64 {{", unit.fn_name, param_strs.join(", ")),
        first_param_line,
        1,
        "fn_header",
    );

    let saw_return = lowerer.lower_block(&unit.body, 1, true)?;
    if !saw_return {
        return Err(StructuredError::new(
            E_STRUCTURED_MISSING_RETURN,
            format!(
                "function `{}` missing terminal `return <expr>;`",
                unit.fn_name
            ),
            first_param_line,
            1,
        ));
    }
    lowerer.emit(0, "}".to_string(), first_param_line, 1, "fn_end");

    let nssa_source = format!("{}\n", lowerer.lines.join("\n"));

    // Mandatory round-trip parse + definite-assignment + type/slot verification via StoreWorld IR.
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_sw = parse_store_world_ssa(&nssa_source, &registry).map_err(|e| {
        StructuredError::new(
            E_STRUCTURED_NSSA_VERIFY,
            format!(
                "emitted .nssa failed StoreWorld verification ({}): {}",
                e.code, e.message
            ),
            1,
            1,
        )
    })?;
    let merkle_node = hash_store_world_as_merkle_v2(&parsed_sw).map_err(|e| {
        StructuredError::new(
            E_STRUCTURED_NSSA_VERIFY,
            format!(
                "emitted .nssa Merkle bridge failed ({}): {}",
                e.code, e.message
            ),
            1,
            1,
        )
    })?;
    let ssa_blake3 = Blake3Hex::parse(parsed_sw.ssa_blake3())
        .map_err(|e| StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, 1, 1))?;
    let structured_source_blake3 =
        Blake3Hex::parse(&blake3_domain(STRUCTURED_SOURCE_DOMAIN, src.as_bytes()))
            .map_err(|e| StructuredError::new(E_STRUCTURED_NSSA_VERIFY, e.message, 1, 1))?;

    Ok(LoweredStructuredProgram {
        fn_name: unit.fn_name,
        nssa_source,
        ssa_blake3,
        merkle_blake3: merkle_node.merkle_blake3,
        structured_source_blake3,
        source_spans: lowerer.spans,
        packed_structs: unit.packed_structs,
        declared_effects: unit.declared_effects,
        loop_invariants: lowerer.loop_invariants,
        split_annotations: lowerer.split_annotations,
    })
}
