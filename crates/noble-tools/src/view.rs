#![forbid(unsafe_code)]
//! Strictly read-only, untrusted human syntax viewer (`noble view`) over canonical `.nssa`.
//!
//! Security & TCB Firewall (`r[NVIEW-RENDER-01]`, `r[NVIEW-TCB-01]`):
//! - Lives strictly outside all TCB crates (`noble-pcc*`, `noble-verify-core`, `noble-ssa-ast`).
//! - Strictly one-way projection: parses canonical `.nssa` and projects it deterministically into
//!   human-readable Rust-like (`--style rust`), C-like (`--style c`), or annotated `.nssa`
//!   (`--style nssa-annotated`) views for human code review.
//! - Intentionally provides ZERO parser from rendered Rust/C syntax back into `.nssa`.
//! - ALWAYS emits an explicit `NON_AUTHORITATIVE_VIEW_ONLY` header banner carrying `ssa_blake3`.
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards,
//!   ZERO `Deserialize` on proof witnesses.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::{compute_alpha_canonical_ssa_blake3, validate_blake3_hex64};
use serde_json::{json, Value};

/// Hard file size ceiling for `.nssa` viewer input (2 MiB).
pub const MAX_VIEW_NSSA_BYTES: u64 = 2 * 1024 * 1024;
/// Maximum structured block nesting depth accepted by the read-only viewer.
pub const MAX_VIEW_NESTING_DEPTH: usize = 64;
/// Canonical mandatory header banner prefix emitted on line 1 of EVERY rendered view.
pub const NON_AUTHORITATIVE_VIEW_BANNER_PREFIX: &str =
    "// NON_AUTHORITATIVE_VIEW_ONLY (read-only projection; canonical input is .nssa; ssa_blake3=";

/// Closed error code: invalid or unsupported `--style` selector.
pub const E_NVIEW_INVALID_STYLE: &str = "E_NVIEW_INVALID_STYLE";
/// Closed error code: non-canonical `.nssa` input rejected fail-closed (including rendered Rust/C views).
pub const E_NVIEW_INVALID_NSSA: &str = "E_NVIEW_INVALID_NSSA";
/// Closed error code: filesystem / symlink / bounded-read failure.
pub const E_NVIEW_IO: &str = "E_NVIEW_IO";
/// Closed error code: invalid CLI usage or identity hex digest.
pub const E_NVIEW_USAGE: &str = "E_NVIEW_USAGE";

/// Closed rendering style enum for `noble view`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewStyle {
    Rust,
    C,
    NssaAnnotated,
}

impl ViewStyle {
    /// Strict closed parser for `--style` values.
    pub fn parse(raw: &str) -> Result<Self, ViewError> {
        match raw {
            "rust" => Ok(Self::Rust),
            "c" => Ok(Self::C),
            "nssa-annotated" => Ok(Self::NssaAnnotated),
            other => Err(ViewError::new(
                E_NVIEW_INVALID_STYLE,
                format!(
                    "unsupported view style `{other}`; expected one of `rust`, `c`, `nssa-annotated`"
                ),
            )),
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::C => "c",
            Self::NssaAnnotated => "nssa-annotated",
        }
    }
}

/// Structured fail-closed error returned by `noble view`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewError {
    pub code: &'static str,
    pub message: String,
}

impl ViewError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ViewError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for ViewError {}

/// Optional 4-layer identity metadata attached to the non-authoritative view banner.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ViewIdentityContext {
    pub spec_id: Option<String>,
    pub contract_id: Option<String>,
}

/// Configuration for rendering a read-only human syntax view.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewOptions {
    pub style: ViewStyle,
    pub identity: ViewIdentityContext,
}

/// Closed buffer permission derived from `@pre` directives and store operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BufferPermission {
    /// Read-only buffer (`@pre readable_*` or load-only usage).
    ReadOnly { extent: Option<String> },
    /// Mutable writable buffer (`@pre writable_*` or targeted by `buf.store*`).
    ReadWrite { extent: Option<String> },
    /// Scalar parameter (`i64` / `u64`).
    Scalar,
}

impl BufferPermission {
    pub const fn tag(&self) -> &'static str {
        match self {
            Self::ReadOnly { extent: _ } => "ro",
            Self::ReadWrite { extent: _ } => "rw",
            Self::Scalar => "scalar",
        }
    }

    pub fn extent_str(&self) -> Option<&str> {
        match self {
            Self::ReadOnly { extent } | Self::ReadWrite { extent } => extent.as_deref(),
            Self::Scalar => None,
        }
    }
}

/// Parameter kind in a canonical `.nssa` function signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParamKind {
    BufU8,
    BufU32,
    BufGeneric,
    ScalarI64,
    ScalarU64,
}

impl ParamKind {
    pub const fn is_buffer(self) -> bool {
        match self {
            Self::BufU8 | Self::BufU32 | Self::BufGeneric => true,
            Self::ScalarI64 | Self::ScalarU64 => false,
        }
    }

    pub const fn nssa_label(self) -> &'static str {
        match self {
            Self::BufU8 => "buf.u8",
            Self::BufU32 => "buf.u32",
            Self::BufGeneric => "buf",
            Self::ScalarI64 => "i64",
            Self::ScalarU64 => "u64",
        }
    }
}

/// Parsed `.nssa` function parameter with derived permission metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ViewParam {
    pub index: usize,
    pub raw_name: String,
    pub clean_name: String,
    pub kind: ParamKind,
    pub permission: BufferPermission,
}

/// Parsed `@type` refinement annotation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAnnotation {
    pub name: String,
    pub definition: String,
}

/// Byte order of a memory access.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewByteOrder {
    LittleEndian,
    BigEndian,
}

/// Access volatility marker (`ram` vs `mmio_volatile`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewVolatility {
    Normal,
    Volatile,
}

/// Access width for `buf.load*` / `buf.store*`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewMemWidth {
    U8,
    U16,
    U32,
    U64,
}

impl ViewMemWidth {
    fn parse(raw: &str, line_no: usize) -> Result<Self, ViewError> {
        match raw {
            "u8" => Ok(Self::U8),
            "u16" => Ok(Self::U16),
            "u32" => Ok(Self::U32),
            "u64" => Ok(Self::U64),
            other => Err(nssa_err(line_no, format!("unsupported memory width `{other}`"))),
        }
    }

    const fn as_str(self) -> &'static str {
        match self {
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
        }
    }
}

/// Binary scalar operator in canonical `.nssa`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewBinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl ViewBinOp {
    fn parse(raw: &str, line_no: usize) -> Result<Self, ViewError> {
        match raw {
            "add" => Ok(Self::Add),
            "sub" => Ok(Self::Sub),
            "mul" => Ok(Self::Mul),
            "and" => Ok(Self::And),
            "or" => Ok(Self::Or),
            "xor" => Ok(Self::Xor),
            "shl" => Ok(Self::Shl),
            "shr" => Ok(Self::Shr),
            "eq" => Ok(Self::Eq),
            "ne" => Ok(Self::Ne),
            "ult" => Ok(Self::Ult),
            "ule" => Ok(Self::Ule),
            "ugt" => Ok(Self::Ugt),
            "uge" => Ok(Self::Uge),
            "slt" | "lt" => Ok(Self::Slt),
            "sle" | "le" => Ok(Self::Sle),
            "sgt" | "gt" => Ok(Self::Sgt),
            "sge" | "ge" => Ok(Self::Sge),
            other => Err(nssa_err(line_no, format!("unsupported scalar op `i64.{other}`"))),
        }
    }
}

/// Operand in a canonical `.nssa` expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ViewOperand {
    Var(String),
    Imm(String),
}

impl ViewOperand {
    fn render_clean(&self) -> String {
        match self {
            Self::Var(name) => strip_percent(name).to_string(),
            Self::Imm(lit) => lit.clone(),
        }
    }
}

/// Call flavor (`call` pure/builtin vs `call_sw` stateful StoreWorld).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewCallKind {
    PureOrBuiltin,
    StoreWorld,
}

/// Right-hand side of a canonical `.nssa` binding/assignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ViewRhs {
    Const(String),
    Copy(ViewOperand),
    BinOp {
        op: ViewBinOp,
        lhs: ViewOperand,
        rhs: ViewOperand,
    },
    Load {
        order: ViewByteOrder,
        vol: ViewVolatility,
        width: ViewMemWidth,
        base: ViewOperand,
        idx: ViewOperand,
    },
    Call {
        kind: ViewCallKind,
        callee_name: String,
        callee_hash: Option<String>,
        args: Vec<ViewOperand>,
    },
}

/// Assignment kind in canonical `.nssa`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewAssignKind {
    LetMut,
    Set,
    Bind,
}

/// Structured statement AST for read-only `.nssa` viewing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ViewStmt {
    Assign {
        kind: ViewAssignKind,
        dst: String,
        rhs: ViewRhs,
    },
    Store {
        order: ViewByteOrder,
        vol: ViewVolatility,
        width: ViewMemWidth,
        base: ViewOperand,
        idx: ViewOperand,
        val: ViewOperand,
    },
    If {
        cond: ViewOperand,
        then_body: Vec<ViewStmt>,
        else_body: Vec<ViewStmt>,
    },
    For {
        iter_var: String,
        lo: ViewOperand,
        hi: ViewOperand,
        invariants: Vec<String>,
        decreases: Vec<String>,
        body: Vec<ViewStmt>,
    },
    BreakIf {
        cond: ViewOperand,
    },
    Ret {
        val: ViewOperand,
    },
}

/// Complete read-only parsed model of a canonical `.nssa` function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedNssaViewModel {
    pub fn_name: String,
    pub ret_ty: String,
    pub params: Vec<ViewParam>,
    pub pre_directives: Vec<String>,
    pub post_annotations: Vec<String>,
    pub decreases_annotations: Vec<String>,
    pub type_annotations: Vec<TypeAnnotation>,
    pub world_annotations: Vec<String>,
    pub body: Vec<ViewStmt>,
    pub has_linear_world: bool,
    pub loop_invariants_total: usize,
    pub call_targets: Vec<String>,
    pub ssa_blake3: String,
    pub source_blake3: String,
}

/// Rendered read-only view output with structured metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RenderedView {
    pub style: ViewStyle,
    pub banner: String,
    pub text: String,
    pub model: ParsedNssaViewModel,
    pub identity: ViewIdentityContext,
}

impl RenderedView {
    /// Serializes the rendered view into deterministic JSON marked strictly non-authoritative.
    pub fn to_json_value(&self, source_path: Option<&Path>) -> Value {
        let params_json: Vec<Value> = self
            .model
            .params
            .iter()
            .map(|p| {
                let ViewParam {
                    index,
                    raw_name,
                    clean_name,
                    kind,
                    permission,
                } = p;
                json!({
                    "index": index,
                    "nssa_name": raw_name,
                    "view_name": clean_name,
                    "nssa_type": kind.nssa_label(),
                    "permission": permission.tag(),
                    "extent": permission.extent_str(),
                })
            })
            .collect();
        let types_json: Vec<Value> = self
            .model
            .type_annotations
            .iter()
            .map(|t| {
                let TypeAnnotation { name, definition } = t;
                json!({ "name": name, "definition": definition })
            })
            .collect();
        json!({
            "ok": true,
            "non_authoritative_view_only": true,
            "authoritative_input": false,
            "execution_admitted": false,
            "trust_role": "read_only_untrusted_view",
            "style": self.style.as_str(),
            "banner": self.banner,
            "source_path": source_path.map(|p| p.display().to_string()),
            "fn_name": self.model.fn_name,
            "ret_ty": self.model.ret_ty,
            "ssa_blake3": self.model.ssa_blake3,
            "source_blake3": self.model.source_blake3,
            "spec_id": self.identity.spec_id,
            "contract_id": self.identity.contract_id,
            "has_linear_world": self.model.has_linear_world,
            "params": params_json,
            "pre_directives": self.model.pre_directives,
            "post_annotations": self.model.post_annotations,
            "decreases_annotations": self.model.decreases_annotations,
            "type_annotations": types_json,
            "loop_invariants_total": self.model.loop_invariants_total,
            "call_targets": self.model.call_targets,
            "rendered": self.text,
        })
    }
}

fn nssa_err(line_no: usize, message: impl Into<String>) -> ViewError {
    ViewError::new(
        E_NVIEW_INVALID_NSSA,
        format!("line {line_no}: {}", message.into()),
    )
}

fn strip_percent(raw: &str) -> &str {
    raw.strip_prefix('%').unwrap_or(raw)
}

fn is_valid_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn validate_nssa_var(raw: &str, line_no: usize) -> Result<String, ViewError> {
    let trimmed = raw.trim();
    let Some(ident) = trimmed.strip_prefix('%') else {
        return Err(nssa_err(
            line_no,
            format!("expected `%`-prefixed canonical .nssa variable, got `{trimmed}`"),
        ));
    };
    if !is_valid_ident(ident) {
        return Err(nssa_err(
            line_no,
            format!("invalid .nssa variable identifier `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn is_valid_imm(raw: &str) -> bool {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return false;
    }
    let body = trimmed.strip_prefix('-').unwrap_or(trimmed);
    if let Some(hex) = body.strip_prefix("0x").or_else(|| body.strip_prefix("0X")) {
        !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit() || b == b'_')
    } else {
        !body.is_empty() && body.bytes().all(|b| b.is_ascii_digit() || b == b'_')
    }
}

fn parse_operand(raw: &str, line_no: usize) -> Result<ViewOperand, ViewError> {
    let trimmed = raw.trim();
    if trimmed.starts_with('%') {
        let var = validate_nssa_var(trimmed, line_no)?;
        Ok(ViewOperand::Var(var))
    } else if is_valid_imm(trimmed) {
        Ok(ViewOperand::Imm(trimmed.to_string()))
    } else {
        Err(nssa_err(
            line_no,
            format!("expected `%var` or integer immediate in canonical .nssa, got `{trimmed}`"),
        ))
    }
}

fn strip_line_comment(raw: &str) -> &str {
    match raw.find("//") {
        Some(idx) => &raw[..idx],
        None => raw,
    }
}

#[derive(Clone, Debug)]
struct SourceLine {
    line_no: usize,
    text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockMode {
    TopLevel,
    ClosedOnly,
    IfThen,
}

#[derive(Clone, Debug)]
enum BlockClose {
    Brace,
    ElseBrace,
    ElseIf { rest: String, line_no: usize },
}

struct NssaViewParser {
    lines: Vec<SourceLine>,
    pos: usize,
    nesting: usize,
    loop_depth: usize,
    written_buffers: BTreeSet<String>,
    call_targets: BTreeSet<String>,
    saw_call_sw: bool,
    loop_invariants_total: usize,
}

impl NssaViewParser {
    fn new(src: &str) -> Result<Self, ViewError> {
        if src.len() as u64 > MAX_VIEW_NSSA_BYTES {
            return Err(ViewError::new(
                E_NVIEW_INVALID_NSSA,
                format!(
                    ".nssa source exceeds {} byte cap ({} bytes)",
                    MAX_VIEW_NSSA_BYTES,
                    src.len()
                ),
            ));
        }
        let mut lines = Vec::new();
        for (idx, raw_line) in src.lines().enumerate() {
            let line_no = idx.saturating_add(1);
            let stripped = strip_line_comment(raw_line).trim();
            if stripped.is_empty() {
                continue;
            }
            // Fail closed immediately on non-.nssa C/Rust syntax markers such as semicolons or preprocessor lines.
            if stripped.ends_with(';') || stripped.starts_with('#') {
                return Err(nssa_err(
                    line_no,
                    format!(
                        "non-.nssa syntax token rejected (rendered Rust/C views are NOT valid .nssa input): `{stripped}`"
                    ),
                ));
            }
            lines.push(SourceLine {
                line_no,
                text: stripped.to_string(),
            });
        }
        if lines.is_empty() {
            return Err(nssa_err(1, "empty .nssa source"));
        }
        Ok(Self {
            lines,
            pos: 0,
            nesting: 0,
            loop_depth: 0,
            written_buffers: BTreeSet::new(),
            call_targets: BTreeSet::new(),
            saw_call_sw: false,
            loop_invariants_total: 0,
        })
    }

    fn parse_program(mut self, raw_src: &str) -> Result<ParsedNssaViewModel, ViewError> {
        let mut pre_directives: Vec<String> = Vec::new();
        let mut post_annotations: Vec<String> = Vec::new();
        let mut decreases_annotations: Vec<String> = Vec::new();
        let mut type_annotations: Vec<TypeAnnotation> = Vec::new();
        let mut world_annotations: Vec<String> = Vec::new();

        while self.pos < self.lines.len() {
            let line_no = self.lines[self.pos].line_no;
            let text = self.lines[self.pos].text.clone();
            if let Some(rest) = text.strip_prefix("@pre ") {
                pre_directives.push(rest.trim().to_string());
                self.pos += 1;
            } else if let Some(rest) = text.strip_prefix("@post ") {
                post_annotations.push(rest.trim().to_string());
                self.pos += 1;
            } else if let Some(rest) = text.strip_prefix("@decreases ") {
                decreases_annotations.push(rest.trim().to_string());
                self.pos += 1;
            } else if let Some(rest) = text.strip_prefix("@type ") {
                type_annotations.push(parse_type_annotation(rest.trim(), line_no)?);
                self.pos += 1;
            } else if let Some(rest) = text.strip_prefix("@world ") {
                world_annotations.push(rest.trim().to_string());
                self.pos += 1;
            } else if text.starts_with('@') {
                return Err(nssa_err(
                    line_no,
                    format!("unsupported top-level directive `{text}`"),
                ));
            } else {
                break;
            }
        }

        if self.pos >= self.lines.len() {
            return Err(nssa_err(1, "missing canonical `fn <name>(...) -> <ty> {` header"));
        }

        let header_line = self.lines[self.pos].clone();
        self.pos += 1;
        let (fn_name, raw_params, ret_ty) = parse_fn_header(&header_line.text, header_line.line_no)?;

        let (body, saw_ret, close) = self.parse_block(BlockMode::TopLevel)?;
        if !matches!(close, BlockClose::Brace) {
            return Err(nssa_err(
                header_line.line_no,
                "top-level function body must end with `}`",
            ));
        }
        if !saw_ret {
            return Err(nssa_err(
                header_line.line_no,
                "canonical .nssa function body must contain a terminal `ret` statement",
            ));
        }
        if self.pos < self.lines.len() {
            let extra = &self.lines[self.pos];
            return Err(nssa_err(
                extra.line_no,
                format!("unexpected trailing tokens after function `}}`: `{}`", extra.text),
            ));
        }

        let params = derive_param_permissions(raw_params, &pre_directives, &self.written_buffers);
        let has_writable_buf = params
            .iter()
            .any(|p| matches!(p.permission, BufferPermission::ReadWrite { extent: _ }));
        let has_linear_world =
            has_writable_buf || self.saw_call_sw || !world_annotations.is_empty();

        let ssa_blake3 = compute_alpha_canonical_ssa_blake3(raw_src);
        let source_blake3 = encode_hex(blake3::hash(raw_src.as_bytes()).as_bytes());

        Ok(ParsedNssaViewModel {
            fn_name,
            ret_ty,
            params,
            pre_directives,
            post_annotations,
            decreases_annotations,
            type_annotations,
            world_annotations,
            body,
            has_linear_world,
            loop_invariants_total: self.loop_invariants_total,
            call_targets: self.call_targets.into_iter().collect(),
            ssa_blake3,
            source_blake3,
        })
    }

    fn parse_block(
        &mut self,
        mode: BlockMode,
    ) -> Result<(Vec<ViewStmt>, bool, BlockClose), ViewError> {
        self.nesting = self.nesting.saturating_add(1);
        if self.nesting > MAX_VIEW_NESTING_DEPTH {
            return Err(nssa_err(
                self.lines.get(self.pos).map(|l| l.line_no).unwrap_or(1),
                format!("block nesting exceeds {MAX_VIEW_NESTING_DEPTH}"),
            ));
        }

        let is_top_level = mode == BlockMode::TopLevel;
        let mut stmts: Vec<ViewStmt> = Vec::new();
        let mut saw_ret = false;
        let mut pending_invariants: Vec<String> = Vec::new();
        let mut pending_decreases: Vec<String> = Vec::new();

        while self.pos < self.lines.len() {
            let line_no = self.lines[self.pos].line_no;
            let line = self.lines[self.pos].text.clone();
            self.pos += 1;

            if line == "}" {
                if !pending_invariants.is_empty() || !pending_decreases.is_empty() {
                    return Err(nssa_err(
                        line_no,
                        "dangling `@inv`/`@decreases` annotation without following `for` loop",
                    ));
                }
                self.nesting = self.nesting.saturating_sub(1);
                return Ok((stmts, saw_ret, BlockClose::Brace));
            }
            if let Some(after) = line.strip_prefix('}') {
                if !pending_invariants.is_empty() || !pending_decreases.is_empty() {
                    return Err(nssa_err(
                        line_no,
                        "dangling `@inv`/`@decreases` annotation before block close",
                    ));
                }
                let close = parse_close_brace(mode, &line, after.trim(), line_no)?;
                self.nesting = self.nesting.saturating_sub(1);
                return Ok((stmts, saw_ret, close));
            }

            if let Some(inv) = line.strip_prefix("@inv ") {
                pending_invariants.push(inv.trim().to_string());
                self.loop_invariants_total = self.loop_invariants_total.saturating_add(1);
                continue;
            }
            if let Some(dec) = line.strip_prefix("@decreases ") {
                pending_decreases.push(dec.trim().to_string());
                continue;
            }

            if is_top_level && saw_ret {
                return Err(nssa_err(
                    line_no,
                    format!("unreachable statement after terminal `ret`: `{line}`"),
                ));
            }

            if let Some(rest) = line.strip_prefix("for ") {
                let invariants = std::mem::take(&mut pending_invariants);
                let decreases = std::mem::take(&mut pending_decreases);
                let for_stmt = self.parse_for_stmt(rest, invariants, decreases, line_no)?;
                stmts.push(for_stmt);
            } else {
                if !pending_invariants.is_empty() || !pending_decreases.is_empty() {
                    return Err(nssa_err(
                        line_no,
                        "`@inv`/`@decreases` inside a block must immediately precede a `for` loop",
                    ));
                }
                if let Some(rest) = line.strip_prefix("if ") {
                    let if_stmt = self.parse_if_stmt(rest, line_no)?;
                    stmts.push(if_stmt);
                } else if let Some(arg) = line.strip_prefix("ret ") {
                    let val = parse_operand(arg, line_no)?;
                    stmts.push(ViewStmt::Ret { val });
                    saw_ret = true;
                } else if let Some(arg) = line.strip_prefix("break_if ") {
                    if self.loop_depth == 0 {
                        return Err(nssa_err(
                            line_no,
                            "`break_if` is only valid inside a `for` loop",
                        ));
                    }
                    let cond = parse_operand(arg, line_no)?;
                    stmts.push(ViewStmt::BreakIf { cond });
                } else if let Some(rest) = line.strip_prefix("buf.store_be.") {
                    stmts.push(self.parse_store_stmt(ViewByteOrder::BigEndian, rest, line_no)?);
                } else if let Some(rest) = line.strip_prefix("buf.store.") {
                    stmts.push(self.parse_store_stmt(
                        ViewByteOrder::LittleEndian,
                        rest,
                        line_no,
                    )?);
                } else {
                    let assign = self.parse_assign_stmt(&line, line_no)?;
                    stmts.push(assign);
                }
            }
        }

        Err(nssa_err(
            self.lines.last().map(|l| l.line_no).unwrap_or(1),
            "unexpected EOF before closing `}`",
        ))
    }

    fn parse_for_stmt(
        &mut self,
        rest: &str,
        invariants: Vec<String>,
        decreases: Vec<String>,
        line_no: usize,
    ) -> Result<ViewStmt, ViewError> {
        let header = rest.strip_suffix('{').map(str::trim).ok_or_else(|| {
            nssa_err(line_no, format!("`for` loop header must end with `{{`: `{rest}`"))
        })?;
        let (var_part, range_part) = header.split_once(" in ").ok_or_else(|| {
            nssa_err(line_no, format!("`for` loop expects `for %i in lo..hi {{`: `{header}`"))
        })?;
        let iter_var = validate_nssa_var(var_part, line_no)?;
        let (lo_raw, hi_raw) = range_part.split_once("..").ok_or_else(|| {
            nssa_err(line_no, format!("`for` loop range expects `lo..hi`, got `{range_part}`"))
        })?;
        let lo = parse_operand(lo_raw, line_no)?;
        let hi = parse_operand(hi_raw, line_no)?;

        self.loop_depth = self.loop_depth.saturating_add(1);
        let (body, _saw_ret, close) = self.parse_block(BlockMode::ClosedOnly)?;
        self.loop_depth = self.loop_depth.saturating_sub(1);
        if !matches!(close, BlockClose::Brace) {
            return Err(nssa_err(line_no, "`for` loop body must terminate with `}`"));
        }
        Ok(ViewStmt::For {
            iter_var,
            lo,
            hi,
            invariants,
            decreases,
            body,
        })
    }

    fn parse_if_stmt(&mut self, rest: &str, line_no: usize) -> Result<ViewStmt, ViewError> {
        let cond_raw = rest.strip_suffix('{').map(str::trim).ok_or_else(|| {
            nssa_err(line_no, format!("`if` header must end with `{{`: `{rest}`"))
        })?;
        let cond = parse_operand(cond_raw, line_no)?;
        let (then_body, _then_ret, close) = self.parse_block(BlockMode::IfThen)?;
        let else_body = match close {
            BlockClose::Brace => Vec::new(),
            BlockClose::ElseBrace => {
                let (eb, _er, eclose) = self.parse_block(BlockMode::ClosedOnly)?;
                if !matches!(eclose, BlockClose::Brace) {
                    return Err(nssa_err(line_no, "`else` block must terminate with `}`"));
                }
                eb
            }
            BlockClose::ElseIf {
                rest: nested_rest,
                line_no: nested_line,
            } => {
                let nested = self.parse_if_stmt(&nested_rest, nested_line)?;
                vec![nested]
            }
        };
        Ok(ViewStmt::If {
            cond,
            then_body,
            else_body,
        })
    }

    fn parse_store_stmt(
        &mut self,
        order: ViewByteOrder,
        rest: &str,
        line_no: usize,
    ) -> Result<ViewStmt, ViewError> {
        let (vol, after_vol) = match rest.strip_prefix("volatile.") {
            Some(tail) => (ViewVolatility::Volatile, tail),
            None => (ViewVolatility::Normal, rest),
        };
        let (width_tok, ops) = after_vol.split_once(char::is_whitespace).ok_or_else(|| {
            nssa_err(line_no, format!("invalid buf.store syntax `{rest}`"))
        })?;
        let width = ViewMemWidth::parse(width_tok.trim(), line_no)?;
        let parts: Vec<&str> = ops.split(',').collect();
        if parts.len() != 3 {
            return Err(nssa_err(
                line_no,
                format!("buf.store expects 3 operands `<base>, <idx>, <val>`, got `{ops}`"),
            ));
        }
        let base = parse_operand(parts[0], line_no)?;
        let idx = parse_operand(parts[1], line_no)?;
        let val = parse_operand(parts[2], line_no)?;
        if let ViewOperand::Var(ref name) = base {
            self.written_buffers.insert(name.clone());
        }
        Ok(ViewStmt::Store {
            order,
            vol,
            width,
            base,
            idx,
            val,
        })
    }

    fn parse_assign_stmt(&mut self, line: &str, line_no: usize) -> Result<ViewStmt, ViewError> {
        let (kind, body) = if let Some(after) = line.strip_prefix("let mut ") {
            (ViewAssignKind::LetMut, after)
        } else if let Some(after) = line.strip_prefix("set ") {
            (ViewAssignKind::Set, after)
        } else {
            (ViewAssignKind::Bind, line)
        };
        let (lhs_raw, rhs_raw) = body.split_once('=').ok_or_else(|| {
            nssa_err(line_no, format!("unrecognized canonical .nssa statement `{line}`"))
        })?;
        let dst = validate_nssa_var(lhs_raw.trim(), line_no)?;
        let rhs = self.parse_rhs(rhs_raw.trim(), line_no)?;
        Ok(ViewStmt::Assign { kind, dst, rhs })
    }

    fn parse_rhs(&mut self, rhs: &str, line_no: usize) -> Result<ViewRhs, ViewError> {
        if let Some(imm) = rhs.strip_prefix("const ") {
            let trimmed = imm.trim();
            if !is_valid_imm(trimmed) {
                return Err(nssa_err(
                    line_no,
                    format!("invalid `const` immediate `{trimmed}`"),
                ));
            }
            return Ok(ViewRhs::Const(trimmed.to_string()));
        }
        if let Some(op_raw) = rhs.strip_prefix("copy ") {
            return Ok(ViewRhs::Copy(parse_operand(op_raw, line_no)?));
        }
        if let Some(rest) = rhs.strip_prefix("buf.load_be.") {
            return parse_load_rhs(ViewByteOrder::BigEndian, rest, line_no);
        }
        if let Some(rest) = rhs.strip_prefix("buf.load.") {
            return parse_load_rhs(ViewByteOrder::LittleEndian, rest, line_no);
        }
        if let Some(rest) = rhs.strip_prefix("i64.") {
            let (op_tok, operands) = rest.split_once(char::is_whitespace).ok_or_else(|| {
                nssa_err(line_no, format!("invalid i64 op syntax `{rhs}`"))
            })?;
            let op = ViewBinOp::parse(op_tok.trim(), line_no)?;
            let parts: Vec<&str> = operands.split(',').collect();
            if parts.len() != 2 {
                return Err(nssa_err(
                    line_no,
                    format!("i64.{op_tok} expects 2 operands, got `{operands}`"),
                ));
            }
            let lhs = parse_operand(parts[0], line_no)?;
            let rhs_op = parse_operand(parts[1], line_no)?;
            return Ok(ViewRhs::BinOp {
                op,
                lhs,
                rhs: rhs_op,
            });
        }
        if let Some(rest) = rhs.strip_prefix("call_sw ") {
            self.saw_call_sw = true;
            return self.parse_call_rhs(ViewCallKind::StoreWorld, rest.trim(), line_no);
        }
        if let Some(rest) = rhs.strip_prefix("call ") {
            return self.parse_call_rhs(ViewCallKind::PureOrBuiltin, rest.trim(), line_no);
        }
        if rhs.starts_with('%') {
            return Ok(ViewRhs::Copy(parse_operand(rhs, line_no)?));
        }
        if is_valid_imm(rhs) {
            return Ok(ViewRhs::Const(rhs.to_string()));
        }
        Err(nssa_err(
            line_no,
            format!("unsupported canonical .nssa RHS expression `{rhs}`"),
        ))
    }

    fn parse_call_rhs(
        &mut self,
        kind: ViewCallKind,
        expr: &str,
        line_no: usize,
    ) -> Result<ViewRhs, ViewError> {
        let open = expr.find('(').ok_or_else(|| {
            nssa_err(line_no, format!("call expression missing `(`: `{expr}`"))
        })?;
        let close = expr.rfind(')').ok_or_else(|| {
            nssa_err(line_no, format!("call expression missing `)`: `{expr}`"))
        })?;
        if close <= open || !expr[close + 1..].trim().is_empty() {
            return Err(nssa_err(
                line_no,
                format!("malformed call argument list `{expr}`"),
            ));
        }
        let target = expr[..open].trim();
        let target_clean = target.strip_prefix('@').unwrap_or(target);
        let (callee_name, callee_hash) = match target_clean.split_once('#') {
            Some((name, hash)) => {
                if !is_valid_ident(name) || hash.is_empty() {
                    return Err(nssa_err(
                        line_no,
                        format!("invalid hashed call target `{target}`"),
                    ));
                }
                (name.to_string(), Some(hash.to_string()))
            }
            None => {
                if !is_valid_ident(target_clean) {
                    return Err(nssa_err(
                        line_no,
                        format!("invalid call target identifier `{target}`"),
                    ));
                }
                (target_clean.to_string(), None)
            }
        };

        let args_str = expr[open + 1..close].trim();
        let mut args = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                args.push(parse_operand(raw_arg, line_no)?);
            }
        }
        let recorded = match &callee_hash {
            Some(h) => format!("@{callee_name}#{h}"),
            None => format!("@{callee_name}"),
        };
        self.call_targets.insert(recorded);
        Ok(ViewRhs::Call {
            kind,
            callee_name,
            callee_hash,
            args,
        })
    }
}

fn parse_load_rhs(
    order: ViewByteOrder,
    rest: &str,
    line_no: usize,
) -> Result<ViewRhs, ViewError> {
    let (vol, after_vol) = match rest.strip_prefix("volatile.") {
        Some(tail) => (ViewVolatility::Volatile, tail),
        None => (ViewVolatility::Normal, rest),
    };
    let (width_tok, ops) = after_vol.split_once(char::is_whitespace).ok_or_else(|| {
        nssa_err(line_no, format!("invalid buf.load syntax `{rest}`"))
    })?;
    let width = ViewMemWidth::parse(width_tok.trim(), line_no)?;
    let parts: Vec<&str> = ops.split(',').collect();
    if parts.len() != 2 {
        return Err(nssa_err(
            line_no,
            format!("buf.load expects 2 operands `<base>, <idx>`, got `{ops}`"),
        ));
    }
    let base = parse_operand(parts[0], line_no)?;
    let idx = parse_operand(parts[1], line_no)?;
    Ok(ViewRhs::Load {
        order,
        vol,
        width,
        base,
        idx,
    })
}

fn parse_type_annotation(rest: &str, line_no: usize) -> Result<TypeAnnotation, ViewError> {
    if let Some((lhs, rhs)) = rest.split_once('=') {
        let name = lhs.trim();
        let def = rhs.trim();
        if name.is_empty() || def.is_empty() {
            return Err(nssa_err(line_no, format!("malformed `@type` annotation `{rest}`")));
        }
        return Ok(TypeAnnotation {
            name: name.to_string(),
            definition: def.to_string(),
        });
    }
    if let Some((lhs, rhs)) = rest.split_once(':') {
        let name = lhs.trim();
        let def = rhs.trim();
        if name.is_empty() || def.is_empty() {
            return Err(nssa_err(line_no, format!("malformed `@type` annotation `{rest}`")));
        }
        return Ok(TypeAnnotation {
            name: name.to_string(),
            definition: def.to_string(),
        });
    }
    Err(nssa_err(
        line_no,
        format!("`@type` annotation expects `Name = <refinement>` or `%param: <refinement>`, got `{rest}`"),
    ))
}

fn parse_fn_header(
    line: &str,
    line_no: usize,
) -> Result<(String, Vec<(String, ParamKind)>, String), ViewError> {
    let rest = line.strip_prefix("fn ").ok_or_else(|| {
        nssa_err(
            line_no,
            format!("expected canonical `fn <name>(...) -> <ty> {{` header, got `{line}`"),
        )
    })?;
    let header_no_brace = rest.strip_suffix('{').map(str::trim).ok_or_else(|| {
        nssa_err(line_no, format!("function header must end with `{{`: `{line}`"))
    })?;
    let open_paren = header_no_brace.find('(').ok_or_else(|| {
        nssa_err(line_no, format!("function header missing `(`: `{line}`"))
    })?;
    let close_paren = header_no_brace.rfind(')').ok_or_else(|| {
        nssa_err(line_no, format!("function header missing `)`: `{line}`"))
    })?;
    if close_paren <= open_paren {
        return Err(nssa_err(
            line_no,
            format!("malformed function parameter list: `{line}`"),
        ));
    }
    let fn_name = header_no_brace[..open_paren].trim();
    if !is_valid_ident(fn_name) {
        return Err(nssa_err(
            line_no,
            format!("invalid canonical .nssa function name `{fn_name}`"),
        ));
    }
    let ret_part = header_no_brace[close_paren + 1..].trim();
    let ret_ty = ret_part
        .strip_prefix("->")
        .map(str::trim)
        .ok_or_else(|| {
            nssa_err(line_no, format!("function header must specify `-> <ret_ty> {{`: `{line}`"))
        })?;
    if !matches!(ret_ty, "i64" | "u64") {
        return Err(nssa_err(
            line_no,
            format!("unsupported canonical .nssa return type `{ret_ty}` (expected `i64` or `u64`)"),
        ));
    }

    let params_str = header_no_brace[open_paren + 1..close_paren].trim();
    if params_str.is_empty() {
        return Err(nssa_err(
            line_no,
            "canonical .nssa function must declare at least 1 parameter",
        ));
    }
    let mut params = Vec::new();
    let mut seen = BTreeSet::new();
    for raw_param in params_str.split(',') {
        let p = raw_param.trim();
        let (raw_name, kind) = if let Some(v) = p.strip_prefix("buf.u8 ") {
            (validate_nssa_var(v, line_no)?, ParamKind::BufU8)
        } else if let Some(v) = p.strip_prefix("buf.u32 ") {
            (validate_nssa_var(v, line_no)?, ParamKind::BufU32)
        } else if let Some(v) = p.strip_prefix("buf ") {
            (validate_nssa_var(v, line_no)?, ParamKind::BufGeneric)
        } else if let Some((v, ty)) = p.split_once(':') {
            let var = validate_nssa_var(v, line_no)?;
            let kind = match ty.trim() {
                "i64" => ParamKind::ScalarI64,
                "u64" => ParamKind::ScalarU64,
                other => {
                    return Err(nssa_err(
                        line_no,
                        format!("unsupported canonical .nssa parameter type `{other}`"),
                    ));
                }
            };
            (var, kind)
        } else {
            return Err(nssa_err(
                line_no,
                format!("invalid canonical .nssa parameter `{p}` (expected `buf.u8 %x` or `%x: i64`)"),
            ));
        };
        if !seen.insert(raw_name.clone()) {
            return Err(nssa_err(
                line_no,
                format!("duplicate parameter `{raw_name}`"),
            ));
        }
        params.push((raw_name, kind));
    }

    Ok((fn_name.to_string(), params, ret_ty.to_string()))
}

fn parse_close_brace(
    mode: BlockMode,
    line: &str,
    after: &str,
    line_no: usize,
) -> Result<BlockClose, ViewError> {
    match mode {
        BlockMode::TopLevel | BlockMode::ClosedOnly => Err(nssa_err(
            line_no,
            format!("unexpected trailing tokens after `}}`: `{line}`"),
        )),
        BlockMode::IfThen => {
            if let Some(after_else) = after.strip_prefix("else") {
                if after_else.trim() == "{" {
                    return Ok(BlockClose::ElseBrace);
                }
                if let Some(else_if_rest) = after_else
                    .strip_prefix(char::is_whitespace)
                    .map(str::trim_start)
                    .and_then(|s| s.strip_prefix("if"))
                    .and_then(|s| s.strip_prefix(char::is_whitespace))
                {
                    return Ok(BlockClose::ElseIf {
                        rest: else_if_rest.trim_start().to_string(),
                        line_no,
                    });
                }
            }
            Err(nssa_err(
                line_no,
                format!("unexpected tokens after `}}`: `{line}`"),
            ))
        }
    }
}

fn derive_param_permissions(
    raw_params: Vec<(String, ParamKind)>,
    pre_directives: &[String],
    written_buffers: &BTreeSet<String>,
) -> Vec<ViewParam> {
    let mut writable_extents: BTreeMap<usize, String> = BTreeMap::new();
    let mut readable_extents: BTreeMap<usize, String> = BTreeMap::new();

    for pre in pre_directives {
        let tokens: Vec<&str> = pre.split_whitespace().collect();
        if tokens.len() >= 2 {
            if let Ok(arg_idx) = tokens[1].parse::<usize>() {
                match tokens[0] {
                    "writable_const" | "writable_bytes" | "writable_table" => {
                        writable_extents.insert(arg_idx, pre.clone());
                    }
                    "readable_const" | "readable_slice" | "readable_table" => {
                        readable_extents.insert(arg_idx, pre.clone());
                    }
                    _ => {}
                }
            }
        }
    }

    raw_params
        .into_iter()
        .enumerate()
        .map(|(index, (raw_name, kind))| {
            let clean_name = strip_percent(&raw_name).to_string();
            let permission = if !kind.is_buffer() {
                BufferPermission::Scalar
            } else if let Some(ext) = writable_extents.get(&index) {
                BufferPermission::ReadWrite {
                    extent: Some(ext.clone()),
                }
            } else if written_buffers.contains(&raw_name) {
                BufferPermission::ReadWrite {
                    extent: readable_extents.get(&index).cloned(),
                }
            } else {
                BufferPermission::ReadOnly {
                    extent: readable_extents.get(&index).cloned(),
                }
            };
            ViewParam {
                index,
                raw_name,
                clean_name,
                kind,
                permission,
            }
        })
        .collect()
}

/// Parses canonical `.nssa` source into a read-only viewer model (rejecting non-`.nssa` inputs fail-closed).
pub fn parse_nssa_for_view(src: &str) -> Result<ParsedNssaViewModel, ViewError> {
    let parser = NssaViewParser::new(src)?;
    parser.parse_program(src)
}

/// Formats the mandatory non-authoritative header banner for `ssa_blake3`.
pub fn format_non_authoritative_banner(ssa_blake3: &str) -> String {
    format!("{NON_AUTHORITATIVE_VIEW_BANNER_PREFIX}{ssa_blake3})")
}

/// Deterministically renders canonical `.nssa` source into the requested read-only human syntax view.
pub fn render_nssa_view(src: &str, options: &ViewOptions) -> Result<RenderedView, ViewError> {
    let ViewOptions { style, identity } = options;
    if let Some(ref spec_id) = identity.spec_id {
        validate_blake3_hex64(spec_id, "spec_id")
            .map_err(|e| ViewError::new(E_NVIEW_USAGE, e.message))?;
    }
    if let Some(ref contract_id) = identity.contract_id {
        validate_blake3_hex64(contract_id, "contract_id")
            .map_err(|e| ViewError::new(E_NVIEW_USAGE, e.message))?;
    }

    let model = parse_nssa_for_view(src)?;
    let banner = format_non_authoritative_banner(&model.ssa_blake3);
    let text = match style {
        ViewStyle::Rust => render_rust_view(&model, &banner, identity),
        ViewStyle::C => render_c_view(&model, &banner, identity),
        ViewStyle::NssaAnnotated => render_annotated_nssa_view(src, &model, &banner, identity),
    };

    Ok(RenderedView {
        style: *style,
        banner,
        text,
        model,
        identity: identity.clone(),
    })
}

/// Reads a bounded regular `.nssa` file (rejecting symlinks via `O_NOFOLLOW`) and renders a view.
pub fn render_nssa_file(path: &Path, options: &ViewOptions) -> Result<RenderedView, ViewError> {
    let bytes = read_regular_file_nofollow(path, MAX_VIEW_NSSA_BYTES)?;
    let src = String::from_utf8(bytes).map_err(|e| {
        ViewError::new(
            E_NVIEW_INVALID_NSSA,
            format!("`.nssa` file `{}` is not valid UTF-8: {e}", path.display()),
        )
    })?;
    render_nssa_view(&src, options)
}

fn push_identity_header(
    out: &mut String,
    banner: &str,
    style: ViewStyle,
    model: &ParsedNssaViewModel,
    identity: &ViewIdentityContext,
) {
    out.push_str(banner);
    out.push('\n');
    out.push_str(&format!(
        "// READ-ONLY PROJECTION (NOT AUTHORITATIVE INPUT) | style={} | fn={} | source_blake3={}\n",
        style.as_str(),
        model.fn_name,
        model.source_blake3
    ));
    if identity.spec_id.is_some() || identity.contract_id.is_some() {
        let sid = identity.spec_id.as_deref().unwrap_or("unpinned");
        let cid = identity.contract_id.as_deref().unwrap_or("unpinned");
        out.push_str(&format!("// identity: spec_id={sid} contract_id={cid}\n"));
    }
    out.push('\n');
}

fn render_rust_view(
    model: &ParsedNssaViewModel,
    banner: &str,
    identity: &ViewIdentityContext,
) -> String {
    let mut out = String::new();
    push_identity_header(&mut out, banner, ViewStyle::Rust, model, identity);

    for ta in &model.type_annotations {
        out.push_str(&format!(
            "// @type {} = {}\ntype {} = i64;\n",
            ta.name,
            ta.definition,
            strip_percent(&ta.name)
        ));
    }
    if !model.type_annotations.is_empty() {
        out.push('\n');
    }

    if model.has_linear_world {
        out.push_str("/// @world linear `World` token threaded explicitly across mutable buffer/StoreWorld effects\n");
    }
    for w in &model.world_annotations {
        out.push_str(&format!("/// @world {w}\n"));
    }
    for p in &model.params {
        if p.kind.is_buffer() {
            let ext = p.permission.extent_str().unwrap_or("inferred");
            out.push_str(&format!(
                "/// @param {} : {} [perm={}, extent={ext}]\n",
                p.clean_name,
                p.kind.nssa_label(),
                p.permission.tag()
            ));
        }
    }
    for pre in &model.pre_directives {
        out.push_str(&format!("/// @pre {pre}\n"));
    }
    for post in &model.post_annotations {
        out.push_str(&format!("/// @post {post}\n"));
    }
    for dec in &model.decreases_annotations {
        out.push_str(&format!("/// @decreases {dec}\n"));
    }

    let mut sig_params: Vec<String> = Vec::new();
    if model.has_linear_world {
        sig_params.push("world: &mut LinearWorld".to_string());
    }
    for p in &model.params {
        let param_str = match (p.kind, &p.permission) {
            (ParamKind::BufU8, BufferPermission::ReadWrite { extent: _ }) => {
                format!("{}: &mut [u8] /* rw */", p.clean_name)
            }
            (ParamKind::BufU8, BufferPermission::ReadOnly { extent: _ }) => {
                format!("{}: &[u8] /* ro */", p.clean_name)
            }
            (ParamKind::BufU32, BufferPermission::ReadWrite { extent: _ }) => {
                format!("{}: &mut [u32] /* rw */", p.clean_name)
            }
            (ParamKind::BufU32, BufferPermission::ReadOnly { extent: _ }) => {
                format!("{}: &[u32] /* ro */", p.clean_name)
            }
            (ParamKind::BufGeneric, BufferPermission::ReadWrite { extent: _ }) => {
                format!("{}: &mut [u8] /* rw */", p.clean_name)
            }
            (ParamKind::BufGeneric, BufferPermission::ReadOnly { extent: _ }) => {
                format!("{}: &[u8] /* ro */", p.clean_name)
            }
            (ParamKind::ScalarI64, _) => format!("{}: i64", p.clean_name),
            (ParamKind::ScalarU64, _) => format!("{}: u64", p.clean_name),
            (ParamKind::BufU8 | ParamKind::BufU32 | ParamKind::BufGeneric, BufferPermission::Scalar) => {
                format!("{}: &[u8] /* ro */", p.clean_name)
            }
        };
        sig_params.push(param_str);
    }

    out.push_str(&format!(
        "pub fn {}({}) -> {} {{\n",
        model.fn_name,
        sig_params.join(", "),
        model.ret_ty
    ));
    let mut declared: BTreeSet<String> = model.params.iter().map(|p| p.raw_name.clone()).collect();
    render_rust_block(&mut out, &model.body, 1, &mut declared);
    out.push_str("}\n");
    out
}

fn push_indent(out: &mut String, depth: usize) {
    for _ in 0..depth {
        out.push_str("    ");
    }
}

fn render_rust_binop(op: ViewBinOp, lhs: &ViewOperand, rhs: &ViewOperand) -> String {
    let l = lhs.render_clean();
    let r = rhs.render_clean();
    match op {
        ViewBinOp::Add => format!("{l}.wrapping_add({r})"),
        ViewBinOp::Sub => format!("{l}.wrapping_sub({r})"),
        ViewBinOp::Mul => format!("{l}.wrapping_mul({r})"),
        ViewBinOp::And => format!("({l} & {r})"),
        ViewBinOp::Or => format!("({l} | {r})"),
        ViewBinOp::Xor => format!("({l} ^ {r})"),
        ViewBinOp::Shl => format!("{l}.wrapping_shl(({r}) as u32)"),
        ViewBinOp::Shr => format!("(({l} as u64).wrapping_shr(({r}) as u32)) as i64"),
        ViewBinOp::Eq => format!("({l} == {r}) as i64"),
        ViewBinOp::Ne => format!("({l} != {r}) as i64"),
        ViewBinOp::Ult => format!("(({l} as u64) < ({r} as u64)) as i64"),
        ViewBinOp::Ule => format!("(({l} as u64) <= ({r} as u64)) as i64"),
        ViewBinOp::Ugt => format!("(({l} as u64) > ({r} as u64)) as i64"),
        ViewBinOp::Uge => format!("(({l} as u64) >= ({r} as u64)) as i64"),
        ViewBinOp::Slt => format!("({l} < {r}) as i64"),
        ViewBinOp::Sle => format!("({l} <= {r}) as i64"),
        ViewBinOp::Sgt => format!("({l} > {r}) as i64"),
        ViewBinOp::Sge => format!("({l} >= {r}) as i64"),
    }
}

fn render_rust_rhs(rhs: &ViewRhs) -> String {
    match rhs {
        ViewRhs::Const(lit) => lit.clone(),
        ViewRhs::Copy(op) => op.render_clean(),
        ViewRhs::BinOp { op, lhs, rhs } => render_rust_binop(*op, lhs, rhs),
        ViewRhs::Load {
            order,
            vol,
            width,
            base,
            idx,
        } => {
            let b = base.render_clean();
            let i = idx.render_clean();
            let vol_pfx = match vol {
                ViewVolatility::Normal => "",
                ViewVolatility::Volatile => "volatile_",
            };
            match (order, vol, width) {
                (ViewByteOrder::LittleEndian, ViewVolatility::Normal, ViewMemWidth::U8) => {
                    format!("{b}[{i} as usize] as i64")
                }
                (ViewByteOrder::LittleEndian, _, w) => {
                    format!("noble_{vol_pfx}load_le_{}({b}, {i})", w.as_str())
                }
                (ViewByteOrder::BigEndian, _, w) => {
                    format!("noble_{vol_pfx}load_be_{}({b}, {i})", w.as_str())
                }
            }
        }
        ViewRhs::Call {
            kind,
            callee_name,
            callee_hash,
            args,
        } => {
            let mut rendered_args: Vec<String> = Vec::new();
            if matches!(kind, ViewCallKind::StoreWorld) {
                rendered_args.push("world".to_string());
            }
            for a in args {
                rendered_args.push(a.render_clean());
            }
            let suffix = match (kind, callee_hash) {
                (ViewCallKind::StoreWorld, Some(h)) => format!(" /* call_sw #{h} */"),
                (ViewCallKind::PureOrBuiltin, Some(h)) => format!(" /* call #{h} */"),
                (ViewCallKind::StoreWorld, None) => " /* call_sw */".to_string(),
                (ViewCallKind::PureOrBuiltin, None) => String::new(),
            };
            format!("{callee_name}({}){suffix}", rendered_args.join(", "))
        }
    }
}

fn render_rust_block(
    out: &mut String,
    stmts: &[ViewStmt],
    depth: usize,
    declared: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            ViewStmt::Assign { kind, dst, rhs } => {
                push_indent(out, depth);
                let name = strip_percent(dst);
                let expr = render_rust_rhs(rhs);
                match kind {
                    ViewAssignKind::LetMut => {
                        declared.insert(dst.clone());
                        out.push_str(&format!("let mut {name}: i64 = {expr};\n"));
                    }
                    ViewAssignKind::Set => {
                        out.push_str(&format!("{name} = {expr};\n"));
                    }
                    ViewAssignKind::Bind => {
                        if declared.contains(dst) {
                            out.push_str(&format!("{name} = {expr};\n"));
                        } else {
                            declared.insert(dst.clone());
                            out.push_str(&format!("let {name}: i64 = {expr};\n"));
                        }
                    }
                }
            }
            ViewStmt::Store {
                order,
                vol,
                width,
                base,
                idx,
                val,
            } => {
                push_indent(out, depth);
                let b = base.render_clean();
                let i = idx.render_clean();
                let v = val.render_clean();
                let vol_pfx = match vol {
                    ViewVolatility::Normal => "",
                    ViewVolatility::Volatile => "volatile_",
                };
                match (order, vol, width) {
                    (ViewByteOrder::LittleEndian, ViewVolatility::Normal, ViewMemWidth::U8) => {
                        out.push_str(&format!("{b}[{i} as usize] = ({v}) as u8;\n"));
                    }
                    (ViewByteOrder::LittleEndian, _, w) => {
                        out.push_str(&format!(
                            "noble_{vol_pfx}store_le_{}(world, {b}, {i}, {v});\n",
                            w.as_str()
                        ));
                    }
                    (ViewByteOrder::BigEndian, _, w) => {
                        out.push_str(&format!(
                            "noble_{vol_pfx}store_be_{}(world, {b}, {i}, {v});\n",
                            w.as_str()
                        ));
                    }
                }
            }
            ViewStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                push_indent(out, depth);
                out.push_str(&format!("if {} != 0 {{\n", cond.render_clean()));
                let mut then_scope = declared.clone();
                render_rust_block(out, then_body, depth + 1, &mut then_scope);
                push_indent(out, depth);
                if else_body.is_empty() {
                    out.push_str("}\n");
                } else {
                    out.push_str("} else {\n");
                    let mut else_scope = declared.clone();
                    render_rust_block(out, else_body, depth + 1, &mut else_scope);
                    push_indent(out, depth);
                    out.push_str("}\n");
                }
            }
            ViewStmt::For {
                iter_var,
                lo,
                hi,
                invariants,
                decreases,
                body,
            } => {
                for inv in invariants {
                    push_indent(out, depth);
                    out.push_str(&format!("// @inv {inv}\n"));
                }
                for dec in decreases {
                    push_indent(out, depth);
                    out.push_str(&format!("// @decreases {dec}\n"));
                }
                push_indent(out, depth);
                out.push_str(&format!(
                    "for {} in {}..{} {{\n",
                    strip_percent(iter_var),
                    lo.render_clean(),
                    hi.render_clean()
                ));
                let mut loop_scope = declared.clone();
                loop_scope.insert(iter_var.clone());
                render_rust_block(out, body, depth + 1, &mut loop_scope);
                push_indent(out, depth);
                out.push_str("}\n");
            }
            ViewStmt::BreakIf { cond } => {
                push_indent(out, depth);
                out.push_str(&format!("if {} != 0 {{ break; }}\n", cond.render_clean()));
            }
            ViewStmt::Ret { val } => {
                push_indent(out, depth);
                out.push_str(&format!("return {};\n", val.render_clean()));
            }
        }
    }
}

fn render_c_view(
    model: &ParsedNssaViewModel,
    banner: &str,
    identity: &ViewIdentityContext,
) -> String {
    let mut out = String::new();
    push_identity_header(&mut out, banner, ViewStyle::C, model, identity);

    for ta in &model.type_annotations {
        out.push_str(&format!(
            "/* @type {} = {} */\ntypedef int64_t {};\n",
            ta.name,
            ta.definition,
            strip_percent(&ta.name)
        ));
    }
    if !model.type_annotations.is_empty() {
        out.push('\n');
    }

    out.push_str("/*\n");
    if model.has_linear_world {
        out.push_str(" * @world linear World token threaded explicitly via `noble_world_t *world`\n");
    }
    for w in &model.world_annotations {
        out.push_str(&format!(" * @world {w}\n"));
    }
    for p in &model.params {
        if p.kind.is_buffer() {
            let ext = p.permission.extent_str().unwrap_or("inferred");
            out.push_str(&format!(
                " * @param {} : {} [perm={}, extent={ext}]\n",
                p.clean_name,
                p.kind.nssa_label(),
                p.permission.tag()
            ));
        }
    }
    for pre in &model.pre_directives {
        out.push_str(&format!(" * @pre {pre}\n"));
    }
    for post in &model.post_annotations {
        out.push_str(&format!(" * @post {post}\n"));
    }
    for dec in &model.decreases_annotations {
        out.push_str(&format!(" * @decreases {dec}\n"));
    }
    out.push_str(" */\n");

    let c_ret = match model.ret_ty.as_str() {
        "u64" => "uint64_t",
        _ => "int64_t",
    };
    let mut sig_params: Vec<String> = Vec::new();
    if model.has_linear_world {
        sig_params.push("noble_world_t *world".to_string());
    }
    for p in &model.params {
        let param_str = match (p.kind, &p.permission) {
            (ParamKind::BufU8 | ParamKind::BufGeneric, BufferPermission::ReadWrite { extent: _ }) => {
                format!("uint8_t *{} /* rw */", p.clean_name)
            }
            (ParamKind::BufU8 | ParamKind::BufGeneric, BufferPermission::ReadOnly { extent: _ }) => {
                format!("const uint8_t *{} /* ro */", p.clean_name)
            }
            (ParamKind::BufU32, BufferPermission::ReadWrite { extent: _ }) => {
                format!("uint32_t *{} /* rw */", p.clean_name)
            }
            (ParamKind::BufU32, BufferPermission::ReadOnly { extent: _ }) => {
                format!("const uint32_t *{} /* ro */", p.clean_name)
            }
            (ParamKind::ScalarI64, _) => format!("int64_t {}", p.clean_name),
            (ParamKind::ScalarU64, _) => format!("uint64_t {}", p.clean_name),
            (ParamKind::BufU8 | ParamKind::BufU32 | ParamKind::BufGeneric, BufferPermission::Scalar) => {
                format!("const uint8_t *{} /* ro */", p.clean_name)
            }
        };
        sig_params.push(param_str);
    }

    out.push_str(&format!(
        "{c_ret} {}({}) {{\n",
        model.fn_name,
        sig_params.join(", ")
    ));
    let mut declared: BTreeSet<String> = model.params.iter().map(|p| p.raw_name.clone()).collect();
    render_c_block(&mut out, &model.body, 1, &mut declared);
    out.push_str("}\n");
    out
}

fn render_c_binop(op: ViewBinOp, lhs: &ViewOperand, rhs: &ViewOperand) -> String {
    let l = lhs.render_clean();
    let r = rhs.render_clean();
    match op {
        ViewBinOp::Add => format!("(int64_t)((uint64_t){l} + (uint64_t){r})"),
        ViewBinOp::Sub => format!("(int64_t)((uint64_t){l} - (uint64_t){r})"),
        ViewBinOp::Mul => format!("(int64_t)((uint64_t){l} * (uint64_t){r})"),
        ViewBinOp::And => format!("({l} & {r})"),
        ViewBinOp::Or => format!("({l} | {r})"),
        ViewBinOp::Xor => format!("({l} ^ {r})"),
        ViewBinOp::Shl => format!("(int64_t)((uint64_t){l} << ((uint64_t){r} & 63U))"),
        ViewBinOp::Shr => format!("(int64_t)((uint64_t){l} >> ((uint64_t){r} & 63U))"),
        ViewBinOp::Eq => format!("(int64_t)({l} == {r})"),
        ViewBinOp::Ne => format!("(int64_t)({l} != {r})"),
        ViewBinOp::Ult => format!("(int64_t)((uint64_t){l} < (uint64_t){r})"),
        ViewBinOp::Ule => format!("(int64_t)((uint64_t){l} <= (uint64_t){r})"),
        ViewBinOp::Ugt => format!("(int64_t)((uint64_t){l} > (uint64_t){r})"),
        ViewBinOp::Uge => format!("(int64_t)((uint64_t){l} >= (uint64_t){r})"),
        ViewBinOp::Slt => format!("(int64_t)({l} < {r})"),
        ViewBinOp::Sle => format!("(int64_t)({l} <= {r})"),
        ViewBinOp::Sgt => format!("(int64_t)({l} > {r})"),
        ViewBinOp::Sge => format!("(int64_t)({l} >= {r})"),
    }
}

fn render_c_rhs(rhs: &ViewRhs) -> String {
    match rhs {
        ViewRhs::Const(lit) => lit.clone(),
        ViewRhs::Copy(op) => op.render_clean(),
        ViewRhs::BinOp { op, lhs, rhs } => render_c_binop(*op, lhs, rhs),
        ViewRhs::Load {
            order,
            vol,
            width,
            base,
            idx,
        } => {
            let b = base.render_clean();
            let i = idx.render_clean();
            let vol_pfx = match vol {
                ViewVolatility::Normal => "",
                ViewVolatility::Volatile => "volatile_",
            };
            match (order, vol, width) {
                (ViewByteOrder::LittleEndian, ViewVolatility::Normal, ViewMemWidth::U8) => {
                    format!("(int64_t){b}[(size_t){i}]")
                }
                (ViewByteOrder::LittleEndian, _, w) => {
                    format!("noble_{vol_pfx}load_le_{}({b}, {i})", w.as_str())
                }
                (ViewByteOrder::BigEndian, _, w) => {
                    format!("noble_{vol_pfx}load_be_{}({b}, {i})", w.as_str())
                }
            }
        }
        ViewRhs::Call {
            kind,
            callee_name,
            callee_hash,
            args,
        } => {
            let mut rendered_args: Vec<String> = Vec::new();
            if matches!(kind, ViewCallKind::StoreWorld) {
                rendered_args.push("world".to_string());
            }
            for a in args {
                rendered_args.push(a.render_clean());
            }
            let suffix = match (kind, callee_hash) {
                (ViewCallKind::StoreWorld, Some(h)) => format!(" /* call_sw #{h} */"),
                (ViewCallKind::PureOrBuiltin, Some(h)) => format!(" /* call #{h} */"),
                (ViewCallKind::StoreWorld, None) => " /* call_sw */".to_string(),
                (ViewCallKind::PureOrBuiltin, None) => String::new(),
            };
            format!("{callee_name}({}){suffix}", rendered_args.join(", "))
        }
    }
}

fn render_c_block(
    out: &mut String,
    stmts: &[ViewStmt],
    depth: usize,
    declared: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            ViewStmt::Assign { kind, dst, rhs } => {
                push_indent(out, depth);
                let name = strip_percent(dst);
                let expr = render_c_rhs(rhs);
                match kind {
                    ViewAssignKind::LetMut => {
                        declared.insert(dst.clone());
                        out.push_str(&format!("int64_t {name} = {expr};\n"));
                    }
                    ViewAssignKind::Set => {
                        out.push_str(&format!("{name} = {expr};\n"));
                    }
                    ViewAssignKind::Bind => {
                        if declared.contains(dst) {
                            out.push_str(&format!("{name} = {expr};\n"));
                        } else {
                            declared.insert(dst.clone());
                            out.push_str(&format!("int64_t {name} = {expr};\n"));
                        }
                    }
                }
            }
            ViewStmt::Store {
                order,
                vol,
                width,
                base,
                idx,
                val,
            } => {
                push_indent(out, depth);
                let b = base.render_clean();
                let i = idx.render_clean();
                let v = val.render_clean();
                let vol_pfx = match vol {
                    ViewVolatility::Normal => "",
                    ViewVolatility::Volatile => "volatile_",
                };
                match (order, vol, width) {
                    (ViewByteOrder::LittleEndian, ViewVolatility::Normal, ViewMemWidth::U8) => {
                        out.push_str(&format!("{b}[(size_t){i}] = (uint8_t)({v});\n"));
                    }
                    (ViewByteOrder::LittleEndian, _, w) => {
                        out.push_str(&format!(
                            "noble_{vol_pfx}store_le_{}(world, {b}, {i}, {v});\n",
                            w.as_str()
                        ));
                    }
                    (ViewByteOrder::BigEndian, _, w) => {
                        out.push_str(&format!(
                            "noble_{vol_pfx}store_be_{}(world, {b}, {i}, {v});\n",
                            w.as_str()
                        ));
                    }
                }
            }
            ViewStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                push_indent(out, depth);
                out.push_str(&format!("if ({} != 0) {{\n", cond.render_clean()));
                let mut then_scope = declared.clone();
                render_c_block(out, then_body, depth + 1, &mut then_scope);
                push_indent(out, depth);
                if else_body.is_empty() {
                    out.push_str("}\n");
                } else {
                    out.push_str("} else {\n");
                    let mut else_scope = declared.clone();
                    render_c_block(out, else_body, depth + 1, &mut else_scope);
                    push_indent(out, depth);
                    out.push_str("}\n");
                }
            }
            ViewStmt::For {
                iter_var,
                lo,
                hi,
                invariants,
                decreases,
                body,
            } => {
                for inv in invariants {
                    push_indent(out, depth);
                    out.push_str(&format!("/* @inv {inv} */\n"));
                }
                for dec in decreases {
                    push_indent(out, depth);
                    out.push_str(&format!("/* @decreases {dec} */\n"));
                }
                let iter = strip_percent(iter_var);
                push_indent(out, depth);
                out.push_str(&format!(
                    "for (int64_t {iter} = {}; {iter} < {}; ++{iter}) {{\n",
                    lo.render_clean(),
                    hi.render_clean()
                ));
                let mut loop_scope = declared.clone();
                loop_scope.insert(iter_var.clone());
                render_c_block(out, body, depth + 1, &mut loop_scope);
                push_indent(out, depth);
                out.push_str("}\n");
            }
            ViewStmt::BreakIf { cond } => {
                push_indent(out, depth);
                out.push_str(&format!("if ({} != 0) {{ break; }}\n", cond.render_clean()));
            }
            ViewStmt::Ret { val } => {
                push_indent(out, depth);
                out.push_str(&format!("return {};\n", val.render_clean()));
            }
        }
    }
}

fn render_annotated_nssa_view(
    raw_src: &str,
    model: &ParsedNssaViewModel,
    banner: &str,
    identity: &ViewIdentityContext,
) -> String {
    let mut out = String::new();
    push_identity_header(&mut out, banner, ViewStyle::NssaAnnotated, model, identity);
    out.push_str(&format!(
        "// summary: fn={} ret={} linear_world={} pre={} post={} inv={} decreases={} types={}\n",
        model.fn_name,
        model.ret_ty,
        model.has_linear_world,
        model.pre_directives.len(),
        model.post_annotations.len(),
        model.loop_invariants_total,
        model.decreases_annotations.len(),
        model.type_annotations.len()
    ));
    for p in &model.params {
        let ext = p.permission.extent_str().unwrap_or("-");
        out.push_str(&format!(
            "// param[{}]: {} ({}) perm={} extent={ext}\n",
            p.index,
            p.raw_name,
            p.kind.nssa_label(),
            p.permission.tag()
        ));
    }
    for callee in &model.call_targets {
        out.push_str(&format!("// callee: {callee}\n"));
    }
    out.push_str("// --- canonical .nssa listing (annotated) ---\n");
    for (idx, line) in raw_src.lines().enumerate() {
        out.push_str(&format!("/* {:>4} */ {line}\n", idx + 1));
    }
    out
}

/// Bounded, symlink-rejecting (`O_NOFOLLOW`) regular-file reader for viewer input.
fn read_regular_file_nofollow(path: &Path, max_bytes: u64) -> Result<Vec<u8>, ViewError> {
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(0x20000); // O_NOFOLLOW on Linux
    }
    let file = opts.open(path).map_err(|e| {
        ViewError::new(
            E_NVIEW_IO,
            format!("failed to open `{}` (symlinks forbidden): {e}", path.display()),
        )
    })?;
    let meta = file.metadata().map_err(|e| {
        ViewError::new(
            E_NVIEW_IO,
            format!("failed to stat `{}`: {e}", path.display()),
        )
    })?;
    if !meta.is_file() {
        return Err(ViewError::new(
            E_NVIEW_IO,
            format!("`{}` is not a regular file", path.display()),
        ));
    }
    if meta.len() > max_bytes {
        return Err(ViewError::new(
            E_NVIEW_IO,
            format!(
                "`{}` exceeds {} byte limit ({} bytes)",
                path.display(),
                max_bytes,
                meta.len()
            ),
        ));
    }
    let mut buf = Vec::with_capacity(usize::try_from(meta.len()).unwrap_or(0));
    let mut limited = file.take(max_bytes.saturating_add(1));
    limited.read_to_end(&mut buf).map_err(|e| {
        ViewError::new(
            E_NVIEW_IO,
            format!("failed to read `{}`: {e}", path.display()),
        )
    })?;
    if buf.len() as u64 > max_bytes {
        return Err(ViewError::new(
            E_NVIEW_IO,
            format!("`{}` grew past {} byte limit during read", path.display(), max_bytes),
        ));
    }
    Ok(buf)
}

/// CLI entrypoint for `noble view <FILE.nssa> [--style rust|c|nssa-annotated] [--spec-id <HEX>] [--contract-id <HEX>] [--json]`.
pub fn run_view_cli(args: &[String]) -> Result<(), ViewError> {
    let mut nssa_path: Option<PathBuf> = None;
    let mut style = ViewStyle::Rust;
    let mut json_mode = false;
    let mut spec_id: Option<String> = None;
    let mut contract_id: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                println!(
                    "usage: noble view <FILE.nssa> [--style rust|c|nssa-annotated] [--spec-id <HEX>] [--contract-id <HEX>] [--json]\n\
                     Strictly read-only, untrusted human syntax projection over canonical .nssa."
                );
                return Ok(());
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            "--style" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| ViewError::new(E_NVIEW_USAGE, "--style requires an argument"))?;
                style = ViewStyle::parse(val)?;
                i += 2;
            }
            "--spec-id" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| ViewError::new(E_NVIEW_USAGE, "--spec-id requires a 64-hex digest"))?;
                spec_id = Some(val.clone());
                i += 2;
            }
            "--contract-id" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    ViewError::new(E_NVIEW_USAGE, "--contract-id requires a 64-hex digest")
                })?;
                contract_id = Some(val.clone());
                i += 2;
            }
            "--nssa" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| ViewError::new(E_NVIEW_USAGE, "--nssa requires a file path"))?;
                if nssa_path.is_some() {
                    return Err(ViewError::new(E_NVIEW_USAGE, "duplicate .nssa input path"));
                }
                nssa_path = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                if let Some(val) = other.strip_prefix("--style=") {
                    style = ViewStyle::parse(val)?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--spec-id=") {
                    spec_id = Some(val.to_string());
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--contract-id=") {
                    contract_id = Some(val.to_string());
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--nssa=") {
                    if nssa_path.is_some() {
                        return Err(ViewError::new(E_NVIEW_USAGE, "duplicate .nssa input path"));
                    }
                    nssa_path = Some(PathBuf::from(val));
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(ViewError::new(
                        E_NVIEW_USAGE,
                        format!("unknown argument `{other}` for `noble view`"),
                    ));
                } else {
                    if nssa_path.is_some() {
                        return Err(ViewError::new(
                            E_NVIEW_USAGE,
                            "unexpected extra positional argument for `noble view`",
                        ));
                    }
                    nssa_path = Some(PathBuf::from(other));
                    i += 1;
                }
            }
        }
    }

    let path = nssa_path.ok_or_else(|| {
        ViewError::new(
            E_NVIEW_USAGE,
            "usage: noble view <FILE.nssa> [--style rust|c|nssa-annotated] [--json]",
        )
    })?;
    let options = ViewOptions {
        style,
        identity: ViewIdentityContext {
            spec_id,
            contract_id,
        },
    };
    let rendered = render_nssa_file(&path, &options)?;
    if json_mode {
        let out = serde_json::to_string_pretty(&rendered.to_json_value(Some(&path)))
            .map_err(|e| ViewError::new(E_NVIEW_IO, e.to_string()))?;
        println!("{out}");
    } else {
        print!("{}", rendered.text);
    }
    Ok(())
}
