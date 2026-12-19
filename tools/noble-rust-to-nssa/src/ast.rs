#![forbid(unsafe_code)]
//! Typed AST, inline contract annotations, source-span diagnostics, and error types
//! for the strictly untrusted Rust-subset -> `.nssa` transpiler.

use std::fmt;

use noble_ssa_ast::Blake3Hex;
use serde::Serialize;

pub const MAX_SOURCE_BYTES: usize = 512 * 1024;
pub const MAX_NESTING_DEPTH: usize = 48;
pub const MAX_HINT_EXPR_BYTES: usize = 4 * 1024;

/// Authority target locked to emitted canonical `.nssa` ONLY (Inv #1, #13, #15).
/// `noble-rust-to-nssa` NEVER claims the `.rs`/`.c` source is verified.
pub const AUTHORITY_TARGET_EMITTED_NSSA_ONLY: &str = "emitted_nssa_only";

/// Schema identifier for untrusted erased proof hints (`// @cut`, `// @model`).
pub const UNTRUSTED_HINT_SCHEMA: &str = "noble-r2n-untrusted-proof-hint/v1";

/// Schema identifier for untrusted proof-hint bundles consumed by `vcgen_synth` / `vc_cert_solver`.
pub const UNTRUSTED_HINT_BUNDLE_SCHEMA: &str = "noble-r2n-untrusted-proof-hint-bundle/v1";

/// Trust role recorded on every emitted `@cut` / `@model` solver hint (NEVER an axiom).
pub const UNTRUSTED_HINT_TRUST_ROLE: &str = "untrusted_solver_hint_never_axiom";

/// Domain separator for BLAKE3 digests over individual proof hints.
pub const UNTRUSTED_HINT_DOMAIN: &str = "noble-r2n-untrusted-proof-hint/v1";

/// Domain separator for BLAKE3 digests over proof-hint bundles.
pub const UNTRUSTED_HINT_BUNDLE_DOMAIN: &str = "noble-r2n-untrusted-proof-hint-bundle/v1";

/// Explicit fail-closed `.nssa` return code for checked arithmetic overflow/underflow
/// emitted in [`LoweringDialect::CheckedScaffolding`] mode (`-1001i64`).
pub const CHECKED_ERR_ARITH_OVERFLOW: i64 = -1001;

/// Explicit fail-closed `.nssa` return code for checked out-of-bounds buffer indexing
/// emitted in [`LoweringDialect::CheckedScaffolding`] mode (`-1002i64`).
pub const CHECKED_ERR_INDEX_OOB: i64 = -1002;

/// 1-based line and column source position for precise diagnostics.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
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

/// Closed lowering dialect governing strict lowering vs opt-in one-way checked `.nssa` scaffolding.
///
/// Neither dialect is a trusted `.ncore` frontend: `spec_id`, Dual-Spec Dossiers, and
/// `ReleaseReceipt`s bind ONLY to the emitted canonical `.nssa`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LoweringDialect {
    /// Default strict dialect (`--dialect=strict`): existing exact lowering & boundary pre-checks.
    #[default]
    Strict,
    /// Opt-in one-way `.nssa` scaffolding (`--dialect=checked`): desugars plain unchecked
    /// Rust/C arithmetic (`+`, `-`, `*`, `+=`, `-=`, unary `-`, shifts) and slice indexing
    /// (`a[i]`, `a[i] = v`, `read_u*`, `write_u*`) into explicit pre-wrap fail-closed checks
    /// returning explicit error codes ([`CHECKED_ERR_ARITH_OVERFLOW`], [`CHECKED_ERR_INDEX_OOB`]).
    CheckedScaffolding,
}

impl LoweringDialect {
    pub fn parse_cli_flag(raw: &str) -> Result<Self, TranspileError> {
        match raw.trim() {
            "strict" => Ok(Self::Strict),
            "checked" => Ok(Self::CheckedScaffolding),
            other => Err(TranspileError::new(
                "E_R2N_INVALID_DIALECT",
                0,
                format!("unsupported lowering dialect `{other}`; expected `strict` or `checked`"),
            )
            .with_hint("pass `--dialect=strict` (default) or `--dialect=checked`")),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Strict => "strict",
            Self::CheckedScaffolding => "checked_scaffolding",
        }
    }
}

/// Honest authoring metadata stamped on transpilation and CLI outputs.
///
/// Private fields enforce Inv #1/#13/#15/#16 by construction:
/// - `scaffolding_only` is ALWAYS `true`
/// - `authority_target` is ALWAYS `"emitted_nssa_only"`
/// - `source_verified` is ALWAYS `false`
/// - `execution_admitted` is ALWAYS `false`
/// - Zero `Deserialize` implementation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AuthoringMetadata {
    dialect: LoweringDialect,
    scaffolding_only: bool,
    authority_target: &'static str,
    source_verified: bool,
    execution_admitted: bool,
}

impl AuthoringMetadata {
    pub const fn for_dialect(dialect: LoweringDialect) -> Self {
        Self {
            dialect,
            scaffolding_only: true,
            authority_target: AUTHORITY_TARGET_EMITTED_NSSA_ONLY,
            source_verified: false,
            execution_admitted: false,
        }
    }

    pub const fn dialect(&self) -> LoweringDialect {
        self.dialect
    }

    pub const fn scaffolding_only(&self) -> bool {
        self.scaffolding_only
    }

    pub const fn authority_target(&self) -> &'static str {
        self.authority_target
    }

    pub const fn source_verified(&self) -> bool {
        self.source_verified
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
}

/// Closed kind of erased untrusted proof hint extracted from source comments.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ProofHintKind {
    /// Mid-body proof cut lemma (`// @cut <pred>`), analogous to Rattle's `prove!`.
    Cut,
    /// Mathematical model hint (`// @model <expr>`).
    Model,
}

impl ProofHintKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cut => "cut",
            Self::Model => "model",
        }
    }
}

/// Strictly untrusted, 100%-erased solver hint record extracted from `// @cut` or `// @model`.
///
/// **Hard Guarantees (Inv #1, #13, #15, #16):**
/// - Private constructor & zero `Deserialize` impl so callers cannot forge `is_axiom: true`
///   or `erased_from_nssa: false`.
/// - Emits ZERO tokens, comments, or instructions into generated `.nssa` (100% stripped before
///   `nssa_merkle` BLAKE3 hashing).
/// - Intended solely as an untrusted hint input for downstream `vcgen_synth` / `vc_cert_solver`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UntrustedProofHint {
    schema: &'static str,
    trust_role: &'static str,
    is_axiom: bool,
    erased_from_nssa: bool,
    kind: ProofHintKind,
    span: SourceSpan,
    expr: String,
    hint_blake3: String,
}

impl UntrustedProofHint {
    pub(crate) fn new(kind: ProofHintKind, span: SourceSpan, expr: String) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(UNTRUSTED_HINT_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(kind.as_str().as_bytes());
        hasher.update(&[0u8]);
        hasher.update(&(span.line as u64).to_le_bytes());
        hasher.update(&(span.column as u64).to_le_bytes());
        hasher.update(&[0u8]);
        hasher.update(expr.as_bytes());
        let hint_blake3 = hasher.finalize().to_hex().to_string();
        Self {
            schema: UNTRUSTED_HINT_SCHEMA,
            trust_role: UNTRUSTED_HINT_TRUST_ROLE,
            is_axiom: false,
            erased_from_nssa: true,
            kind,
            span,
            expr,
            hint_blake3,
        }
    }

    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn trust_role(&self) -> &'static str {
        self.trust_role
    }

    pub const fn is_axiom(&self) -> bool {
        self.is_axiom
    }

    pub const fn erased_from_nssa(&self) -> bool {
        self.erased_from_nssa
    }

    pub const fn kind(&self) -> ProofHintKind {
        self.kind
    }

    pub const fn span(&self) -> SourceSpan {
        self.span
    }

    pub fn expr(&self) -> &str {
        &self.expr
    }

    pub fn hint_blake3(&self) -> &str {
        &self.hint_blake3
    }
}

/// Separate JSON-exportable bundle of erased untrusted proof hints for `vcgen_synth` / `vc_cert_solver`.
///
/// Private fields & zero `Deserialize` enforce `admitted: false` and `authority_target: "emitted_nssa_only"`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UntrustedProofHintBundle {
    schema: &'static str,
    trust_role: &'static str,
    admitted: bool,
    scaffolding_only: bool,
    authority_target: &'static str,
    fn_name: String,
    ssa_blake3: String,
    hints: Vec<UntrustedProofHint>,
    bundle_blake3: String,
}

impl UntrustedProofHintBundle {
    pub(crate) fn from_output(
        fn_name: &str,
        ssa_blake3: &Blake3Hex,
        hints: &[UntrustedProofHint],
    ) -> Self {
        let mut hasher = blake3::Hasher::new();
        hasher.update(UNTRUSTED_HINT_BUNDLE_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(fn_name.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(ssa_blake3.as_str().as_bytes());
        hasher.update(&(hints.len() as u64).to_le_bytes());
        for hint in hints {
            hasher.update(&[0u8]);
            hasher.update(hint.hint_blake3().as_bytes());
        }
        let bundle_blake3 = hasher.finalize().to_hex().to_string();
        Self {
            schema: UNTRUSTED_HINT_BUNDLE_SCHEMA,
            trust_role: UNTRUSTED_HINT_TRUST_ROLE,
            admitted: false,
            scaffolding_only: true,
            authority_target: AUTHORITY_TARGET_EMITTED_NSSA_ONLY,
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_blake3.as_str().to_string(),
            hints: hints.to_vec(),
            bundle_blake3,
        }
    }

    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn trust_role(&self) -> &'static str {
        self.trust_role
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn scaffolding_only(&self) -> bool {
        self.scaffolding_only
    }

    pub const fn authority_target(&self) -> &'static str {
        self.authority_target
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn ssa_blake3(&self) -> &str {
        &self.ssa_blake3
    }

    pub fn hints(&self) -> &[UntrustedProofHint] {
        &self.hints
    }

    pub fn bundle_blake3(&self) -> &str {
        &self.bundle_blake3
    }
}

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

/// Variable type specification for `let` bindings (scalar/slice or POD struct).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VarType {
    Prim(RustType),
    Struct(String),
}

/// Single scalar POD field inside a [`RustStructDef`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructFieldDef {
    pub name: String,
    pub ty: RustType,
    pub span: SourceSpan,
}

/// Plain-old-data (`struct`) definition lowered strictly to scalar SSA values (zero raw pointers).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustStructDef {
    pub name: String,
    pub fields: Vec<StructFieldDef>,
    pub span: SourceSpan,
}

impl RustStructDef {
    pub fn field(&self, name: &str) -> Option<&StructFieldDef> {
        self.fields.iter().find(|f| f.name == name)
    }
}

/// Single integer constant atom inside a `match` arm pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MatchIntPattern {
    pub bits: u64,
    pub signed: bool,
    pub span: SourceSpan,
}

/// Pattern for a `match` arm over integer tags/constants.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MatchPattern {
    /// One or more integer constants joined by `|` (e.g. `0` or `1 | 2 | 3`).
    Ints(Vec<MatchIntPattern>),
    /// Catch-all wildcard `_`.
    Wildcard { span: SourceSpan },
}

impl MatchPattern {
    pub const fn is_wildcard(&self) -> bool {
        matches!(self, Self::Wildcard { span: _ })
    }

    pub fn span(&self) -> SourceSpan {
        match self {
            Self::Ints(atoms) => atoms.first().map(|a| a.span).unwrap_or_default(),
            Self::Wildcard { span } => *span,
        }
    }
}

/// Expression-level `match` arm (`pat => expr`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArmExpr {
    pub pattern: MatchPattern,
    pub body: RustExpr,
    pub span: SourceSpan,
}

/// Statement-level `match` arm (`pat => { stmts }` or `pat => stmt`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArmStmt {
    pub pattern: MatchPattern,
    pub body: Vec<RustStmt>,
    pub span: SourceSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustFn {
    pub source_lang: SourceLang,
    pub structs: Vec<RustStructDef>,
    pub pre_directives: Vec<RustPreDirective>,
    pub contracts: ContractAnnotations,
    /// Strictly erased untrusted solver hints (`// @cut`, `// @model`); NEVER emitted to `.nssa`.
    pub proof_hints: Vec<UntrustedProofHint>,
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
    StructLit {
        struct_name: String,
        fields: Vec<(String, RustExpr, SourceSpan)>,
        span: SourceSpan,
    },
    FieldAccess {
        base: Box<RustExpr>,
        field: String,
        span: SourceSpan,
    },
    MatchExpr {
        scrutinee: Box<RustExpr>,
        arms: Vec<MatchArmExpr>,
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
            }
            | Self::StructLit {
                struct_name: _,
                fields: _,
                span,
            }
            | Self::FieldAccess {
                base: _,
                field: _,
                span,
            }
            | Self::MatchExpr {
                scrutinee: _,
                arms: _,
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
        ty: Option<VarType>,
        init: RustExpr,
        span: SourceSpan,
    },
    LetUninit {
        name: String,
        mutable: bool,
        ty: VarType,
        span: SourceSpan,
    },
    Assign {
        name: String,
        op: AssignOp,
        value: RustExpr,
        span: SourceSpan,
    },
    FieldAssign {
        base: String,
        field: String,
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
    Match {
        scrutinee: RustExpr,
        arms: Vec<MatchArmStmt>,
        span: SourceSpan,
    },
    ForRange {
        iter: String,
        iter_ty: Option<RustType>,
        end: RustExpr,
        end_source: String,
        invariants: Vec<ContractClause>,
        body: Vec<RustStmt>,
        span: SourceSpan,
        end_line: usize,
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
            | Self::LetUninit {
                name: _,
                mutable: _,
                ty: _,
                span,
            }
            | Self::Assign {
                name: _,
                op: _,
                value: _,
                span,
            }
            | Self::FieldAssign {
                base: _,
                field: _,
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
            | Self::Match {
                scrutinee: _,
                arms: _,
                span,
            }
            | Self::ForRange {
                iter: _,
                iter_ty: _,
                end: _,
                end_source: _,
                invariants: _,
                body: _,
                span,
                end_line: _,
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
    /// Erased untrusted solver hints (`// @cut`, `// @model`) stripped 100% from `nssa_source`.
    pub proof_hints: Vec<UntrustedProofHint>,
    pub dialect: LoweringDialect,
    pub metadata: AuthoringMetadata,
    pub precheck_vectors_run: usize,
    /// Number of `for i in 0..len` checked slice bounds hoisted out of loops into pre-wrap checks.
    pub hoisted_bounds_count: usize,
}

impl TranspileOutput {
    /// Builds a separate untrusted proof-hint bundle for downstream `vcgen_synth` / `vc_cert_solver`.
    pub fn proof_hint_bundle(&self) -> UntrustedProofHintBundle {
        UntrustedProofHintBundle::from_output(&self.fn_name, &self.ssa_blake3, &self.proof_hints)
    }
}
