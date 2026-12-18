#![forbid(unsafe_code)]
//! Typed AST, inline contract annotations, source-span diagnostics, and error types
//! for the strictly untrusted Rust-subset -> `.nssa` transpiler.

use std::fmt;

use noble_ssa_ast::Blake3Hex;

pub const MAX_SOURCE_BYTES: usize = 512 * 1024;
pub const MAX_NESTING_DEPTH: usize = 48;

/// 1-based line and column source position for precise diagnostics.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SourceSpan {
    pub line: usize,
    pub column: usize,
}

impl SourceSpan {
    pub const fn new(line: usize, column: usize) -> Self {
        Self { line, column }
    }

    pub const fn line_only(line: usize) -> Self {
        Self { line, column: 0 }
    }
}

impl fmt::Display for SourceSpan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.line > 0 && self.column > 0 {
            write!(f, "line {}:{}", self.line, self.column)
        } else if self.line > 0 {
            write!(f, "line {}", self.line)
        } else {
            write!(f, "line ?")
        }
    }
}

/// Fail-closed structured error with explicit diagnostic code (`E_R2N_*`),
/// exact 1-based line/column span, optional concrete counterexample, and fix hint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranspileError {
    pub code: String,
    pub line: usize,
    pub column: usize,
    pub message: String,
    pub counterexample: Option<String>,
    pub hint: Option<String>,
}

impl TranspileError {
    pub fn new(code: impl Into<String>, line: usize, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            line,
            column: 0,
            message: message.into(),
            counterexample: None,
            hint: None,
        }
    }

    pub fn with_span(
        code: impl Into<String>,
        span: SourceSpan,
        message: impl Into<String>,
    ) -> Self {
        Self {
            code: code.into(),
            line: span.line,
            column: span.column,
            message: message.into(),
            counterexample: None,
            hint: None,
        }
    }

    pub fn with_counterexample(mut self, cex: impl Into<String>) -> Self {
        self.counterexample = Some(cex.into());
        self
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    pub const fn span(&self) -> SourceSpan {
        SourceSpan {
            line: self.line,
            column: self.column,
        }
    }
}

impl fmt::Display for TranspileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.line > 0 && self.column > 0 {
            write!(
                f,
                "{} (line {}:{}): {}",
                self.code, self.line, self.column, self.message
            )?;
        } else if self.line > 0 {
            write!(f, "{} (line {}): {}", self.code, self.line, self.message)?;
        } else {
            write!(f, "{}: {}", self.code, self.message)?;
        }
        if let Some(cex) = &self.counterexample {
            write!(f, "\n  counterexample: {cex}")?;
        }
        if let Some(hint) = &self.hint {
            write!(f, "\n  hint: {hint}")?;
        }
        Ok(())
    }
}

impl std::error::Error for TranspileError {}

/// Source frontend language governing language-specific semantics (e.g., C unsigned wrapping
/// vs C signed-overflow UB, Rust checked overflow).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceLang {
    Rust,
    C,
}

/// Supported scalar & buffer parameter/variable types in the deterministic Rust subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RustType {
    U8,
    U32,
    U64,
    I64,
    Bool,
    SliceU8,
    MutSliceU8,
}

impl RustType {
    pub const fn is_signed(self) -> bool {
        matches!(self, Self::I64)
    }

    pub const fn is_unsigned_int(self) -> bool {
        matches!(self, Self::U8 | Self::U32 | Self::U64)
    }

    pub const fn is_narrow_unsigned(self) -> bool {
        matches!(self, Self::U8 | Self::U32)
    }

    pub const fn width_mask(self) -> Option<u64> {
        match self {
            Self::U8 => Some(0xff),
            Self::U32 => Some(0xffff_ffff),
            Self::U64 | Self::I64 | Self::Bool | Self::SliceU8 | Self::MutSliceU8 => None,
        }
    }

    pub const fn bit_width(self) -> Option<u32> {
        match self {
            Self::U8 => Some(8),
            Self::U32 => Some(32),
            Self::U64 | Self::I64 => Some(64),
            Self::Bool | Self::SliceU8 | Self::MutSliceU8 => None,
        }
    }

    pub const fn is_buf(self) -> bool {
        matches!(self, Self::SliceU8 | Self::MutSliceU8)
    }
}

/// Precondition directive extracted from `/// @pre ...` doc comments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustPreDirective {
    pub line: usize,
    pub column: usize,
    pub raw_directive: String,
}

impl RustPreDirective {
    pub const fn span(&self) -> SourceSpan {
        SourceSpan {
            line: self.line,
            column: self.column,
        }
    }
}

/// Structured postcondition or loop-invariant clause (`/// @post ...`, `/// @inv ...`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractClause {
    pub span: SourceSpan,
    pub expr: String,
}

/// Constant-time information-flow policy (`/// @ct public(...) secret(...)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtPolicyAnnotation {
    pub span: SourceSpan,
    pub public_params: Vec<String>,
    pub secret_params: Vec<String>,
}

/// Structured inline contract annotations attached to a [`RustFn`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ContractAnnotations {
    pub pre: Vec<RustPreDirective>,
    pub requires: Vec<ContractClause>,
    pub post: Vec<ContractClause>,
    pub inv: Vec<ContractClause>,
    pub ct: Option<CtPolicyAnnotation>,
}

impl ContractAnnotations {
    pub fn is_empty(&self) -> bool {
        let Self {
            pre,
            requires,
            post,
            inv,
            ct,
        } = self;
        pre.is_empty() && requires.is_empty() && post.is_empty() && inv.is_empty() && ct.is_none()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustParam {
    pub name: String,
    pub ty: RustType,
    pub line: usize,
    pub column: usize,
}

impl RustParam {
    pub const fn span(&self) -> SourceSpan {
        SourceSpan {
            line: self.line,
            column: self.column,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustFn {
    pub source_lang: SourceLang,
    pub pre_directives: Vec<RustPreDirective>,
    pub contracts: ContractAnnotations,
    pub name: String,
    pub params: Vec<RustParam>,
    pub ret_ty: RustType,
    pub body: Vec<RustStmt>,
    pub line: usize,
    pub column: usize,
}

impl RustFn {
    pub const fn span(&self) -> SourceSpan {
        SourceSpan {
            line: self.line,
            column: self.column,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Rotl32,
    Rotr32,
    Rotl64,
    Rotr64,
    /// Type-directed `.rotate_left(k)` method (dispatches to 8-, 32-, or 64-bit rotation).
    RotateLeft,
    /// Type-directed `.rotate_right(k)` method (dispatches to 8-, 32-, or 64-bit rotation).
    RotateRight,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    LogAnd,
    LogOr,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
    /// Rust `!`: logical NOT on `bool`, bitwise NOT on integer types.
    RustNot,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    BitOrAssign,
    BitAndAssign,
    BitXorAssign,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RustExpr {
    IntLit {
        val: u64,
        signed: bool,
        ty: Option<RustType>,
        span: SourceSpan,
    },
    BoolLit {
        val: bool,
        span: SourceSpan,
    },
    Var {
        name: String,
        span: SourceSpan,
    },
    Unary {
        op: UnaryOp,
        expr: Box<RustExpr>,
        span: SourceSpan,
    },
    Binary {
        op: BinOp,
        lhs: Box<RustExpr>,
        rhs: Box<RustExpr>,
        span: SourceSpan,
    },
    Cast {
        expr: Box<RustExpr>,
        ty: RustType,
        span: SourceSpan,
    },
    Index {
        buf: String,
        idx: Box<RustExpr>,
        span: SourceSpan,
    },
    HelperCall {
        name: String,
        args: Vec<RustExpr>,
        span: SourceSpan,
    },
    IfExpr {
        cond: Box<RustExpr>,
        then_expr: Box<RustExpr>,
        else_expr: Box<RustExpr>,
        span: SourceSpan,
    },
}

impl RustExpr {
    pub const fn span(&self) -> SourceSpan {
        match self {
            Self::IntLit {
                val: _,
                signed: _,
                ty: _,
                span,
            }
            | Self::BoolLit { val: _, span }
            | Self::Var { name: _, span }
            | Self::IfExpr {
                cond: _,
                then_expr: _,
                else_expr: _,
                span,
            }
            | Self::Unary {
                op: _,
                expr: _,
                span,
            }
            | Self::Binary {
                op: _,
                lhs: _,
                rhs: _,
                span,
            }
            | Self::Cast {
                expr: _,
                ty: _,
                span,
            }
            | Self::Index {
                buf: _,
                idx: _,
                span,
            }
            | Self::HelperCall {
                name: _,
                args: _,
                span,
            } => *span,
        }
    }

    pub const fn line(&self) -> usize {
        self.span().line
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RustStmt {
    Let {
        name: String,
        mutable: bool,
        ty: Option<RustType>,
        init: RustExpr,
        span: SourceSpan,
    },
    Assign {
        name: String,
        op: AssignOp,
        value: RustExpr,
        span: SourceSpan,
    },
    IndexAssign {
        buf: String,
        idx: RustExpr,
        value: RustExpr,
        span: SourceSpan,
    },
    HelperStmt {
        name: String,
        args: Vec<RustExpr>,
        span: SourceSpan,
    },
    If {
        cond: RustExpr,
        then_body: Vec<RustStmt>,
        else_body: Vec<RustStmt>,
        span: SourceSpan,
    },
    ForRange {
        iter: String,
        iter_ty: Option<RustType>,
        end: RustExpr,
        body: Vec<RustStmt>,
        span: SourceSpan,
    },
    Break {
        span: SourceSpan,
    },
    BreakIf {
        cond: RustExpr,
        span: SourceSpan,
    },
    Return {
        value: RustExpr,
        span: SourceSpan,
    },
}

impl RustStmt {
    pub const fn span(&self) -> SourceSpan {
        match self {
            Self::Let {
                name: _,
                mutable: _,
                ty: _,
                init: _,
                span,
            }
            | Self::Assign {
                name: _,
                op: _,
                value: _,
                span,
            }
            | Self::IndexAssign {
                buf: _,
                idx: _,
                value: _,
                span,
            }
            | Self::HelperStmt {
                name: _,
                args: _,
                span,
            }
            | Self::If {
                cond: _,
                then_body: _,
                else_body: _,
                span,
            }
            | Self::ForRange {
                iter: _,
                iter_ty: _,
                end: _,
                body: _,
                span,
            }
            | Self::Break { span }
            | Self::BreakIf { cond: _, span }
            | Self::Return { value: _, span } => *span,
        }
    }
}

/// Verified transpilation artifact checked through `noble-ssa-ast`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranspileOutput {
    pub fn_name: String,
    pub nssa_source: String,
    pub ssa_blake3: Blake3Hex,
    pub arity: usize,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub contracts: ContractAnnotations,
    pub precheck_vectors_run: usize,
}
