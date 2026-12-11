#![forbid(unsafe_code)]
//! Typed AST and error types for the strictly untrusted Rust-subset -> `.nssa` transpiler.

use std::fmt;

use noble_ssa_ast::Blake3Hex;

pub const MAX_SOURCE_BYTES: usize = 512 * 1024;
pub const MAX_NESTING_DEPTH: usize = 48;

/// Fail-closed structured error with explicit diagnostic code (`E_R2N_*`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranspileError {
    pub code: String,
    pub line: usize,
    pub message: String,
}

impl TranspileError {
    pub fn new(code: impl Into<String>, line: usize, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            line,
            message: message.into(),
        }
    }
}

impl fmt::Display for TranspileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.line > 0 {
            write!(f, "{} (line {}): {}", self.code, self.line, self.message)
        } else {
            write!(f, "{}: {}", self.code, self.message)
        }
    }
}

impl std::error::Error for TranspileError {}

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

    pub const fn is_buf(self) -> bool {
        matches!(self, Self::SliceU8 | Self::MutSliceU8)
    }
}

/// Precondition directive extracted from `/// @pre ...` doc comments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustPreDirective {
    pub line: usize,
    pub raw_directive: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustParam {
    pub name: String,
    pub ty: RustType,
    pub line: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustFn {
    pub pre_directives: Vec<RustPreDirective>,
    pub name: String,
    pub params: Vec<RustParam>,
    pub ret_ty: RustType,
    pub body: Vec<RustStmt>,
    pub line: usize,
}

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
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
        line: usize,
    },
    BoolLit {
        val: bool,
        line: usize,
    },
    Var {
        name: String,
        line: usize,
    },
    Unary {
        op: UnaryOp,
        expr: Box<RustExpr>,
        line: usize,
    },
    Binary {
        op: BinOp,
        lhs: Box<RustExpr>,
        rhs: Box<RustExpr>,
        line: usize,
    },
    Cast {
        expr: Box<RustExpr>,
        ty: RustType,
        line: usize,
    },
    Index {
        buf: String,
        idx: Box<RustExpr>,
        line: usize,
    },
    HelperCall {
        name: String,
        args: Vec<RustExpr>,
        line: usize,
    },
}

impl RustExpr {
    pub fn line(&self) -> usize {
        match self {
            Self::IntLit { line, .. }
            | Self::BoolLit { line, .. }
            | Self::Var { line, .. }
            | Self::Unary { line, .. }
            | Self::Binary { line, .. }
            | Self::Cast { line, .. }
            | Self::Index { line, .. }
            | Self::HelperCall { line, .. } => *line,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RustStmt {
    Let {
        name: String,
        mutable: bool,
        ty: Option<RustType>,
        init: RustExpr,
        line: usize,
    },
    Assign {
        name: String,
        op: AssignOp,
        value: RustExpr,
        line: usize,
    },
    IndexAssign {
        buf: String,
        idx: RustExpr,
        value: RustExpr,
        line: usize,
    },
    HelperStmt {
        name: String,
        args: Vec<RustExpr>,
        line: usize,
    },
    If {
        cond: RustExpr,
        then_body: Vec<RustStmt>,
        else_body: Vec<RustStmt>,
        line: usize,
    },
    ForRange {
        iter: String,
        end: RustExpr,
        body: Vec<RustStmt>,
        line: usize,
    },
    Break {
        line: usize,
    },
    BreakIf {
        cond: RustExpr,
        line: usize,
    },
    Return {
        value: RustExpr,
        line: usize,
    },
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
}
