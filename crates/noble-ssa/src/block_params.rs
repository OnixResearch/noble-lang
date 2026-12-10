#![forbid(unsafe_code)]
//! Canonical Block-Parameter SSA IR (`noble-block-param-ssa/v1`), Structural & Dominance
//! Validator, Alpha-Normalized BLAKE3 Content Identity, Deterministic Reference Evaluator,
//! and Critical-Edge-Safe Parallel-Copy Lowering.
//!
//! Replaces traditional SSA `phi` nodes with explicit block parameters (`bb(%p0: i64, %p1: i64):`)
//! and parameterized branch terminators (`br target(%a, %b)`, `cbr %c, t(%a), f(%b)`).
//!
//! **Design Invariants:**
//! - Zero `phi` nodes: unrepresentable in `BpInstKind` AND rejected fail-closed (`E_BP_PHI_FORBIDDEN`)
//!   by the parser.
//! - Zero `..` struct wildcards in validation, canonicalization, hashing, lowering, or evaluation.
//! - Alpha-normalized BLAKE3 identity: renaming any SSA variable, any block label, or the function
//!   name (or even reordering non-entry blocks in source text) produces the exact same 64-hex digest,
//!   while mutating any opcode, immediate constant, type, or edge argument changes the digest.
//! - Critical-edge-safe parallel-copy sequentialization handles cyclic swaps (`br loop(%b, %a)`
//!   and arbitrary k-cycles) via fresh non-colliding temporary moves without lost-copy bugs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};

/// Canonical domain separation tag for alpha-normalized Block-Parameter SSA BLAKE3 identity.
pub const BLOCK_PARAM_SSA_DOMAIN: &str = "noble-block-param-ssa/v1";

/// Maximum permitted Block-Parameter SSA source length (1 MiB).
pub const MAX_BLOCK_PARAM_SSA_BYTES: usize = 1024 * 1024;

/// Default evaluation step budget for bounded reference execution.
pub const DEFAULT_EVAL_STEP_BUDGET: usize = 100_000;

// ---------------------------------------------------------------------------
// Fail-Closed Error Codes
// ---------------------------------------------------------------------------

pub const E_BP_INPUT_TOO_LARGE: &str = "E_BP_INPUT_TOO_LARGE";
pub const E_BP_PARSE_ERROR: &str = "E_BP_PARSE_ERROR";
pub const E_BP_PHI_FORBIDDEN: &str = "E_BP_PHI_FORBIDDEN";
pub const E_BP_EMPTY_FN: &str = "E_BP_EMPTY_FN";
pub const E_BP_DUP_BLOCK: &str = "E_BP_DUP_BLOCK";
pub const E_BP_DUP_PARAM: &str = "E_BP_DUP_PARAM";
pub const E_BP_DUP_DEF: &str = "E_BP_DUP_DEF";
pub const E_BP_ENTRY_BLOCK_PARAMS: &str = "E_BP_ENTRY_BLOCK_PARAMS";
pub const E_BP_UNKNOWN_BLOCK: &str = "E_BP_UNKNOWN_BLOCK";
pub const E_BP_UNREACHABLE_BLOCK: &str = "E_BP_UNREACHABLE_BLOCK";
pub const E_BP_ARITY_MISMATCH: &str = "E_BP_ARITY_MISMATCH";
pub const E_BP_TYPE_MISMATCH: &str = "E_BP_TYPE_MISMATCH";
pub const E_BP_UNDEF_VAR: &str = "E_BP_UNDEF_VAR";
pub const E_BP_ARG_ARITY: &str = "E_BP_ARG_ARITY";
pub const E_BP_DIV_BY_ZERO: &str = "E_BP_DIV_BY_ZERO";
pub const E_BP_STEP_BUDGET: &str = "E_BP_STEP_BUDGET";

// Canonical binary encoding tags for `noble-block-param-ssa/v1`.
const MAGIC_HEADER: &[u8] = b"noble-block-param-ssa/v1\0";

const TAG_TY_I64: u8 = 0x01;
const TAG_TY_BOOL: u8 = 0x02;

const TAG_OP_VAR: u8 = 0x10;
const TAG_OP_IMM: u8 = 0x11;

const TAG_INST_CONST: u8 = 0x20;
const TAG_INST_MOV: u8 = 0x21;
const TAG_INST_BINOP: u8 = 0x22;
const TAG_INST_SELECT: u8 = 0x23;

const TAG_BINOP_ADD: u8 = 0x30;
const TAG_BINOP_SUB: u8 = 0x31;
const TAG_BINOP_MUL: u8 = 0x32;
const TAG_BINOP_DIV: u8 = 0x33;
const TAG_BINOP_REM: u8 = 0x34;
const TAG_BINOP_AND: u8 = 0x35;
const TAG_BINOP_OR: u8 = 0x36;
const TAG_BINOP_XOR: u8 = 0x37;
const TAG_BINOP_SHL: u8 = 0x38;
const TAG_BINOP_SHR: u8 = 0x39;
const TAG_BINOP_EQ: u8 = 0x3A;
const TAG_BINOP_NE: u8 = 0x3B;
const TAG_BINOP_LT: u8 = 0x3C;
const TAG_BINOP_LE: u8 = 0x3D;
const TAG_BINOP_GT: u8 = 0x3E;
const TAG_BINOP_GE: u8 = 0x3F;

const TAG_BLOCK: u8 = 0x50;
const TAG_TERM_BR: u8 = 0x60;
const TAG_TERM_CBR: u8 = 0x61;
const TAG_TERM_RET: u8 = 0x62;

// ---------------------------------------------------------------------------
// Error Type
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlockParamError {
    pub code: String,
    pub message: String,
}

impl BlockParamError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            message: message.into(),
        }
    }
}

impl fmt::Display for BlockParamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for BlockParamError {}

// ---------------------------------------------------------------------------
// Canonical Block-Parameter SSA AST (Zero `Phi` Nodes by Construction)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BpType {
    I64,
    Bool,
}

impl BpType {
    fn tag(self) -> u8 {
        match self {
            Self::I64 => TAG_TY_I64,
            Self::Bool => TAG_TY_BOOL,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::I64 => "i64",
            Self::Bool => "bool",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BpParam {
    pub name: String,
    pub ty: BpType,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BpOperand {
    Var(String),
    Imm(i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BpBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BpBinOp {
    fn tag(self) -> u8 {
        match self {
            Self::Add => TAG_BINOP_ADD,
            Self::Sub => TAG_BINOP_SUB,
            Self::Mul => TAG_BINOP_MUL,
            Self::Div => TAG_BINOP_DIV,
            Self::Rem => TAG_BINOP_REM,
            Self::And => TAG_BINOP_AND,
            Self::Or => TAG_BINOP_OR,
            Self::Xor => TAG_BINOP_XOR,
            Self::Shl => TAG_BINOP_SHL,
            Self::Shr => TAG_BINOP_SHR,
            Self::Eq => TAG_BINOP_EQ,
            Self::Ne => TAG_BINOP_NE,
            Self::Lt => TAG_BINOP_LT,
            Self::Le => TAG_BINOP_LE,
            Self::Gt => TAG_BINOP_GT,
            Self::Ge => TAG_BINOP_GE,
        }
    }

    fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Div => "div",
            Self::Rem => "rem",
            Self::And => "and",
            Self::Or => "or",
            Self::Xor => "xor",
            Self::Shl => "shl",
            Self::Shr => "shr",
            Self::Eq => "eq",
            Self::Ne => "ne",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Gt => "gt",
            Self::Ge => "ge",
        }
    }

    fn from_mnemonic(s: &str) -> Option<Self> {
        match s {
            "add" => Some(Self::Add),
            "sub" => Some(Self::Sub),
            "mul" => Some(Self::Mul),
            "div" => Some(Self::Div),
            "rem" => Some(Self::Rem),
            "and" => Some(Self::And),
            "or" => Some(Self::Or),
            "xor" => Some(Self::Xor),
            "shl" => Some(Self::Shl),
            "shr" => Some(Self::Shr),
            "eq" => Some(Self::Eq),
            "ne" => Some(Self::Ne),
            "lt" => Some(Self::Lt),
            "le" => Some(Self::Le),
            "gt" => Some(Self::Gt),
            "ge" => Some(Self::Ge),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BpInstKind {
    Const {
        value: i64,
    },
    Mov {
        src: BpOperand,
    },
    BinOp {
        op: BpBinOp,
        lhs: BpOperand,
        rhs: BpOperand,
    },
    Select {
        cond: BpOperand,
        then_val: BpOperand,
        else_val: BpOperand,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BpInst {
    pub dst: String,
    pub kind: BpInstKind,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BpBranchTarget {
    pub label: String,
    pub args: Vec<BpOperand>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum BpTerminator {
    Br {
        target: BpBranchTarget,
    },
    Cbr {
        cond: BpOperand,
        then_target: BpBranchTarget,
        else_target: BpBranchTarget,
    },
    Ret {
        value: BpOperand,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BpBlock {
    pub label: String,
    pub params: Vec<BpParam>,
    pub insts: Vec<BpInst>,
    pub term: BpTerminator,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlockParamFn {
    pub name: String,
    pub params: Vec<BpParam>,
    pub ret_ty: BpType,
    pub blocks: Vec<BpBlock>,
}

/// Validated Block-Parameter SSA function witness (private fields — constructible ONLY via
/// `validate_block_param_fn`). Intentionally does NOT derive `Deserialize` so an unvalidated
/// AST can never be forged via JSON/deserialization.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ValidatedBlockParamFn {
    inner: BlockParamFn,
    reachable_order: Vec<usize>,
}

impl ValidatedBlockParamFn {
    pub fn func(&self) -> &BlockParamFn {
        &self.inner
    }

    pub fn reachable_order(&self) -> &[usize] {
        &self.reachable_order
    }
}

/// Report returned by `block_param_hash_report`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlockParamHashReport {
    pub domain: String,
    pub blake3_hex: String,
    pub canonical_bytes_len: usize,
    pub block_count: usize,
    pub alpha_normalized_ir: String,
}

/// Result returned by `eval_block_param_fn` and `eval_flat_lowered_fn`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BpEvalResult {
    pub return_value: i64,
    pub steps_executed: usize,
    pub blocks_visited: usize,
}

// ---------------------------------------------------------------------------
// Lowered Flat SSA / Parallel-Copy Resolution IR
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlatCopy {
    pub dst: String,
    pub src: BpOperand,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum FlatTerminator {
    Br {
        target: String,
    },
    Cbr {
        cond: BpOperand,
        then_target: String,
        else_target: String,
    },
    Ret {
        value: BpOperand,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlatBlock {
    pub label: String,
    pub is_edge_trampoline: bool,
    pub insts: Vec<BpInst>,
    pub edge_copies: Vec<FlatCopy>,
    pub term: FlatTerminator,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FlatLoweredFn {
    pub name: String,
    pub params: Vec<BpParam>,
    pub ret_ty: BpType,
    pub blocks: Vec<FlatBlock>,
    pub split_edge_count: usize,
    pub cycle_temp_count: usize,
    pub total_copy_count: usize,
}

// ---------------------------------------------------------------------------
// Strict Parser (`parse_block_param_fn`)
// ---------------------------------------------------------------------------

fn strip_comment(line: &str) -> &str {
    let mut end = line.len();
    if let Some(idx) = line.find("//") {
        end = end.min(idx);
    }
    if let Some(idx) = line.find('#') {
        end = end.min(idx);
    }
    line[..end].trim()
}

fn is_valid_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_reserved_keyword(s: &str) -> bool {
    matches!(s, "fn" | "br" | "cbr" | "ret" | "phi" | "i64" | "bool")
}

fn parse_var_name(tok: &str, line_no: usize) -> Result<String, BlockParamError> {
    let Some(rest) = tok.strip_prefix('%') else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: expected SSA variable starting with '%', got `{tok}`"),
        ));
    };
    if !is_valid_ident(rest) {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: invalid SSA variable identifier `{tok}`"),
        ));
    }
    Ok(tok.to_string())
}

fn parse_label_name(tok: &str, line_no: usize) -> Result<String, BlockParamError> {
    if !is_valid_ident(tok) || is_reserved_keyword(tok) {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: invalid block label `{tok}`"),
        ));
    }
    Ok(tok.to_string())
}

fn parse_type(tok: &str, line_no: usize) -> Result<BpType, BlockParamError> {
    match tok.trim() {
        "i64" => Ok(BpType::I64),
        "bool" => Ok(BpType::Bool),
        other => Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: unknown type `{other}` (expected `i64` or `bool`)"),
        )),
    }
}

fn parse_param_list(raw: &str, line_no: usize) -> Result<Vec<BpParam>, BlockParamError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(8);
    for part in trimmed.split(',') {
        let part = part.trim();
        let Some((name_raw, ty_raw)) = part.split_once(':') else {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!("line {line_no}: expected `%name: type` in parameter list, got `{part}`"),
            ));
        };
        let name = parse_var_name(name_raw.trim(), line_no)?;
        let ty = parse_type(ty_raw.trim(), line_no)?;
        out.push(BpParam { name, ty });
    }
    Ok(out)
}

fn parse_operand(raw: &str, line_no: usize) -> Result<BpOperand, BlockParamError> {
    let tok = raw.trim();
    if tok.is_empty() {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: empty operand"),
        ));
    }
    if tok.starts_with('%') {
        Ok(BpOperand::Var(parse_var_name(tok, line_no)?))
    } else if let Ok(val) = tok.parse::<i64>() {
        Ok(BpOperand::Imm(val))
    } else {
        Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: invalid operand `{tok}` (expected `%var` or signed i64)"),
        ))
    }
}

fn parse_operand_list(raw: &str, line_no: usize) -> Result<Vec<BpOperand>, BlockParamError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::with_capacity(8);
    for part in trimmed.split(',') {
        out.push(parse_operand(part.trim(), line_no)?);
    }
    Ok(out)
}

fn parse_branch_target(raw: &str, line_no: usize) -> Result<BpBranchTarget, BlockParamError> {
    let s = raw.trim();
    if let Some(open) = s.find('(') {
        if !s.ends_with(')') {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!("line {line_no}: missing closing `)` in branch target `{s}`"),
            ));
        }
        let label = parse_label_name(s[..open].trim(), line_no)?;
        let args = parse_operand_list(&s[open.saturating_add(1)..(s.len()).saturating_sub(1)], line_no)?;
        Ok(BpBranchTarget { label, args })
    } else {
        let label = parse_label_name(s, line_no)?;
        Ok(BpBranchTarget {
            label,
            args: Vec::new(),
        })
    }
}

/// Splits top-level comma-separated segments while respecting parentheses nesting.
fn split_top_level_commas(s: &str, line_no: usize) -> Result<Vec<String>, BlockParamError> {
    let mut parts = Vec::with_capacity(8);
    let mut depth: i32 = 0;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth < 0 {
                    return Err(BlockParamError::new(
                        E_BP_PARSE_ERROR,
                        format!("line {line_no}: unmatched `)` in `{s}`"),
                    ));
                }
            }
            ',' if depth == 0 => {
                parts.push(s[start..i].trim().to_string());
                start = i.saturating_add(1);
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: unclosed `(` in `{s}`"),
        ));
    }
    parts.push(s[start..].trim().to_string());
    Ok(parts)
}

fn parse_fn_header(
    line: &str,
    line_no: usize,
) -> Result<(String, Vec<BpParam>, BpType), BlockParamError> {
    let Some(rest) = line.strip_prefix("fn ") else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: expected `fn <name>(...) -> <type> {{`"),
        ));
    };
    let rest = rest.trim();
    let Some(rest) = rest.strip_suffix('{') else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: function header must end with `{{`"),
        ));
    };
    let rest = rest.trim();
    let Some((sig_part, ret_part)) = rest.split_once("->") else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: function header missing `-> <ret_type>`"),
        ));
    };
    let ret_ty = parse_type(ret_part.trim(), line_no)?;
    let sig_part = sig_part.trim();
    let Some(open) = sig_part.find('(') else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: function header missing `(`"),
        ));
    };
    if !sig_part.ends_with(')') {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: function header missing `)`"),
        ));
    }
    let fn_name = sig_part[..open].trim();
    if !is_valid_ident(fn_name) || is_reserved_keyword(fn_name) {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: invalid function name `{fn_name}`"),
        ));
    }
    let params = parse_param_list(&sig_part[open.saturating_add(1)..(sig_part.len()).saturating_sub(1)], line_no)?;
    Ok((fn_name.to_string(), params, ret_ty))
}

fn parse_block_header(line: &str, line_no: usize) -> Result<(String, Vec<BpParam>), BlockParamError> {
    let Some(head) = line.strip_suffix(':') else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: expected block header ending with `:`"),
        ));
    };
    let head = head.trim();
    if let Some(open) = head.find('(') {
        if !head.ends_with(')') {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!("line {line_no}: block parameter list missing `)`"),
            ));
        }
        let label = parse_label_name(head[..open].trim(), line_no)?;
        let params = parse_param_list(&head[open.saturating_add(1)..(head.len()).saturating_sub(1)], line_no)?;
        Ok((label, params))
    } else {
        let label = parse_label_name(head, line_no)?;
        Ok((label, Vec::new()))
    }
}

fn parse_terminator(line: &str, line_no: usize) -> Result<Option<BpTerminator>, BlockParamError> {
    if let Some(rest) = line.strip_prefix("br ") {
        let target = parse_branch_target(rest.trim(), line_no)?;
        return Ok(Some(BpTerminator::Br { target }));
    }
    if let Some(rest) = line.strip_prefix("cbr ") {
        let parts = split_top_level_commas(rest.trim(), line_no)?;
        if parts.len() != 3 {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!(
                    "line {line_no}: `cbr` expects 3 comma-separated parts (cond, then_bb(...), else_bb(...)), got {}",
                    parts.len()
                ),
            ));
        }
        let cond = parse_operand(&parts[0], line_no)?;
        let then_target = parse_branch_target(&parts[1], line_no)?;
        let else_target = parse_branch_target(&parts[2], line_no)?;
        return Ok(Some(BpTerminator::Cbr {
            cond,
            then_target,
            else_target,
        }));
    }
    if let Some(rest) = line.strip_prefix("ret ") {
        let value = parse_operand(rest.trim(), line_no)?;
        return Ok(Some(BpTerminator::Ret { value }));
    }
    Ok(None)
}

fn parse_inst(line: &str, line_no: usize) -> Result<BpInst, BlockParamError> {
    if line.starts_with("phi ") || line == "phi" {
        return Err(BlockParamError::new(
            E_BP_PHI_FORBIDDEN,
            format!("line {line_no}: `phi` nodes are forbidden in Block-Parameter SSA; use block parameters"),
        ));
    }
    let Some((lhs_raw, rhs_raw)) = line.split_once('=') else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: expected `%dst = <op> ...`, got `{line}`"),
        ));
    };
    let dst = parse_var_name(lhs_raw.trim(), line_no)?;
    let rhs = rhs_raw.trim();
    let mut split = rhs.splitn(2, char::is_whitespace);
    let opcode = split.next().unwrap_or("").trim();
    let args_str = split.next().unwrap_or("").trim();

    if opcode.eq_ignore_ascii_case("phi") {
        return Err(BlockParamError::new(
            E_BP_PHI_FORBIDDEN,
            format!(
                "line {line_no}: `phi` instruction for `{dst}` is forbidden; use explicit block parameters"
            ),
        ));
    }

    let kind = if opcode == "const" {
        let value = args_str.parse::<i64>().map_err(|_| {
            BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!("line {line_no}: invalid `const` immediate `{args_str}`"),
            )
        })?;
        BpInstKind::Const { value }
    } else if opcode == "mov" {
        let src = parse_operand(args_str, line_no)?;
        BpInstKind::Mov { src }
    } else if opcode == "select" {
        let ops = parse_operand_list(args_str, line_no)?;
        if ops.len() != 3 {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!(
                    "line {line_no}: `select` expects 3 operands (cond, then_val, else_val), got {}",
                    ops.len()
                ),
            ));
        }
        BpInstKind::Select {
            cond: ops[0].clone(),
            then_val: ops[1].clone(),
            else_val: ops[2].clone(),
        }
    } else if let Some(binop) = BpBinOp::from_mnemonic(opcode) {
        let ops = parse_operand_list(args_str, line_no)?;
        if ops.len() != 2 {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!(
                    "line {line_no}: `{opcode}` expects 2 operands, got {}",
                    ops.len()
                ),
            ));
        }
        BpInstKind::BinOp {
            op: binop,
            lhs: ops[0].clone(),
            rhs: ops[1].clone(),
        }
    } else {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            format!("line {line_no}: unknown opcode `{opcode}`"),
        ));
    };

    Ok(BpInst { dst, kind })
}

struct BlockBuilder {
    label: String,
    params: Vec<BpParam>,
    insts: Vec<BpInst>,
    term: Option<BpTerminator>,
}

/// Parses a single canonical Block-Parameter SSA function from source text.
pub fn parse_block_param_fn(src: &str) -> Result<BlockParamFn, BlockParamError> {
    if src.len() > MAX_BLOCK_PARAM_SSA_BYTES {
        return Err(BlockParamError::new(
            E_BP_INPUT_TOO_LARGE,
            format!(
                "source length {} exceeds maximum {MAX_BLOCK_PARAM_SSA_BYTES}",
                src.len()
            ),
        ));
    }

    let mut lines: Vec<(usize, &str)> = Vec::with_capacity(16);
    for (idx, raw) in src.lines().enumerate() {
        let cleaned = strip_comment(raw);
        if !cleaned.is_empty() {
            lines.push((idx.saturating_add(1), cleaned));
        }
    }

    if lines.is_empty() {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            "empty Block-Parameter SSA input",
        ));
    }

    let (header_line_no, header_line) = lines[0];
    let (name, params, ret_ty) = parse_fn_header(header_line, header_line_no)?;

    let mut blocks: Vec<BpBlock> = Vec::with_capacity(lines.len());
    let mut cur_block: Option<BlockBuilder> = None;
    let mut closed = false;

    for &(line_no, line) in &lines[1..] {
        if closed {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!("line {line_no}: unexpected trailing token `{line}` after closing `}}`"),
            ));
        }

        if line == "}" {
            if let Some(BlockBuilder {
                label,
                params: bparams,
                insts,
                term: term_opt,
            }) = cur_block.take()
            {
                let term = term_opt.ok_or_else(|| {
                    BlockParamError::new(
                        E_BP_PARSE_ERROR,
                        format!("block `{label}` is missing a terminator before `}}`"),
                    )
                })?;
                blocks.push(BpBlock {
                    label,
                    params: bparams,
                    insts,
                    term,
                });
            }
            closed = true;
            continue;
        }

        if line.ends_with(':') {
            if let Some(BlockBuilder {
                label,
                params: bparams,
                insts,
                term: term_opt,
            }) = cur_block.take()
            {
                let term = term_opt.ok_or_else(|| {
                    BlockParamError::new(
                        E_BP_PARSE_ERROR,
                        format!("line {line_no}: previous block `{label}` is missing a terminator"),
                    )
                })?;
                blocks.push(BpBlock {
                    label,
                    params: bparams,
                    insts,
                    term,
                });
            }
            let (label, bparams) = parse_block_header(line, line_no)?;
            cur_block = Some(BlockBuilder {
                label,
                params: bparams,
                insts: Vec::new(),
                term: None,
            });
            continue;
        }

        let Some(BlockBuilder {
            label: cur_label,
            params: _,
            insts: cur_insts,
            term: cur_term,
        }) = cur_block.as_mut()
        else {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!("line {line_no}: statement `{line}` appears outside of any basic block"),
            ));
        };

        if cur_term.is_some() {
            return Err(BlockParamError::new(
                E_BP_PARSE_ERROR,
                format!(
                    "line {line_no}: statement `{line}` appears after terminator in block `{cur_label}`"
                ),
            ));
        }

        if let Some(term) = parse_terminator(line, line_no)? {
            *cur_term = Some(term);
        } else {
            let inst = parse_inst(line, line_no)?;
            cur_insts.push(inst);
        }
    }

    if !closed {
        return Err(BlockParamError::new(
            E_BP_PARSE_ERROR,
            "missing closing `}` for function body",
        ));
    }

    Ok(BlockParamFn {
        name,
        params,
        ret_ty,
        blocks,
    })
}

// ---------------------------------------------------------------------------
// Structural & Dominance Validator (`validate_block_param_fn`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DefSite {
    FnParam,
    BlockParam { block_idx: usize },
    Inst { block_idx: usize, inst_idx: usize },
}

fn check_operand_defined(
    op: &BpOperand,
    cur_block: usize,
    cur_inst_idx: usize,
    def_sites: &BTreeMap<String, DefSite>,
    dom: &[BTreeSet<usize>],
    cur_label: &str,
) -> Result<(), BlockParamError> {
    match op {
        BpOperand::Imm(_) => Ok(()),
        BpOperand::Var(name) => {
            let Some(&site) = def_sites.get(name) else {
                return Err(BlockParamError::new(
                    E_BP_UNDEF_VAR,
                    format!("block `{cur_label}`: use of undefined SSA variable `{name}`"),
                ));
            };
            let dominated = match site {
                DefSite::FnParam => true,
                DefSite::BlockParam { block_idx } => {
                    block_idx == cur_block || dom[cur_block].contains(&block_idx)
                }
                DefSite::Inst {
                    block_idx,
                    inst_idx,
                } => {
                    (block_idx == cur_block && inst_idx < cur_inst_idx)
                        || (block_idx != cur_block && dom[cur_block].contains(&block_idx))
                }
            };
            if !dominated {
                return Err(BlockParamError::new(
                    E_BP_UNDEF_VAR,
                    format!(
                        "block `{cur_label}`: SSA variable `{name}` does not dominate its use (use-before-def or non-dominating block)"
                    ),
                ));
            }
            Ok(())
        }
    }
}

fn infer_operand_type(
    op: &BpOperand,
    var_types: &BTreeMap<String, BpType>,
) -> Result<BpType, BlockParamError> {
    match op {
        BpOperand::Imm(_) => Ok(BpType::I64),
        BpOperand::Var(name) => var_types.get(name).copied().ok_or_else(|| {
            BlockParamError::new(
                E_BP_UNDEF_VAR,
                format!("type lookup for undefined SSA variable `{name}`"),
            )
        }),
    }
}

fn check_branch_target(
    from_label: &str,
    target: &BpBranchTarget,
    label_to_idx: &BTreeMap<String, usize>,
    blocks: &[BpBlock],
) -> Result<usize, BlockParamError> {
    let BpBranchTarget { label, args } = target;
    let Some(&target_idx) = label_to_idx.get(label) else {
        return Err(BlockParamError::new(
            E_BP_UNKNOWN_BLOCK,
            format!("block `{from_label}`: branch to unknown block `{label}`"),
        ));
    };
    let expected = blocks[target_idx].params.len();
    if args.len() != expected {
        return Err(BlockParamError::new(
            E_BP_ARITY_MISMATCH,
            format!(
                "block `{from_label}` -> `{label}`: expected {expected} block argument(s), got {}",
                args.len()
            ),
        ));
    }
    Ok(target_idx)
}

/// Validates a `BlockParamFn` for structural well-formedness, unique labels/params/SSA defs,
/// branch arity matching, full reachability, strict dominance (use-before-def), and type soundness.
pub fn validate_block_param_fn(
    func: &BlockParamFn,
) -> Result<ValidatedBlockParamFn, BlockParamError> {
    let BlockParamFn {
        name: _,
        params,
        ret_ty,
        blocks,
    } = func;

    if blocks.is_empty() {
        return Err(BlockParamError::new(
            E_BP_EMPTY_FN,
            "function must contain at least one basic block",
        ));
    }

    if !blocks[0].params.is_empty() {
        return Err(BlockParamError::new(
            E_BP_ENTRY_BLOCK_PARAMS,
            format!(
                "entry block `{}` must declare 0 block parameters (function parameters are already in scope)",
                blocks[0].label
            ),
        ));
    }

    // 1. Collect function parameters and check duplicates.
    let max_defs = params
        .len()
        .saturating_add(blocks.iter().map(|b| b.params.len().saturating_add(b.insts.len())).sum());
    let mut def_sites: BTreeMap<String, DefSite> = BTreeMap::new();
    let mut var_types: BTreeMap<String, BpType> = BTreeMap::new();
    for BpParam { name, ty } in params {
        if def_sites.contains_key(name) || def_sites.len() >= max_defs {
            return Err(BlockParamError::new(
                E_BP_DUP_PARAM,
                format!("duplicate function parameter `{name}`"),
            ));
        }
        def_sites.insert(name.clone(), DefSite::FnParam);
        if var_types.len() < max_defs {
            var_types.insert(name.clone(), *ty);
        }
    }

    // 2. Collect block labels and check duplicates.
    let mut label_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, block) in blocks.iter().enumerate() {
        let BpBlock {
            label,
            params: _,
            insts: _,
            term: _,
        } = block;
        if label_to_idx.contains_key(label) || label_to_idx.len() >= blocks.len() {
            return Err(BlockParamError::new(
                E_BP_DUP_BLOCK,
                format!("duplicate basic block label `{label}`"),
            ));
        }
        label_to_idx.insert(label.clone(), idx);
    }

    // 3. Collect block parameter defs and instruction defs (strict SSA single assignment).
    for (block_idx, block) in blocks.iter().enumerate() {
        let BpBlock {
            label,
            params: bparams,
            insts,
            term: _,
        } = block;
        let mut seen_in_block: BTreeSet<&str> = BTreeSet::new();
        for BpParam { name, ty } in bparams {
            if !seen_in_block.insert(name.as_str())
                || def_sites.contains_key(name)
                || def_sites.len() >= max_defs
            {
                return Err(BlockParamError::new(
                    E_BP_DUP_PARAM,
                    format!("block `{label}`: duplicate parameter or SSA name `{name}`"),
                ));
            }
            def_sites.insert(name.clone(), DefSite::BlockParam { block_idx });
            if var_types.len() < max_defs {
                var_types.insert(name.clone(), *ty);
            }
        }
        for (inst_idx, BpInst { dst, kind }) in insts.iter().enumerate() {
            if def_sites.contains_key(dst) || def_sites.len() >= max_defs {
                return Err(BlockParamError::new(
                    E_BP_DUP_DEF,
                    format!("block `{label}`: duplicate SSA definition `{dst}`"),
                ));
            }
            def_sites.insert(dst.clone(), DefSite::Inst { block_idx, inst_idx });
            let dst_ty = match kind {
                BpInstKind::Const { value: _ } => BpType::I64,
                BpInstKind::Mov { src } => match src {
                    BpOperand::Imm(_) => BpType::I64,
                    BpOperand::Var(v) => var_types.get(v).copied().unwrap_or(BpType::I64),
                },
                BpInstKind::BinOp {
                    op: _,
                    lhs: _,
                    rhs: _,
                } => BpType::I64,
                BpInstKind::Select {
                    cond: _,
                    then_val,
                    else_val: _,
                } => match then_val {
                    BpOperand::Imm(_) => BpType::I64,
                    BpOperand::Var(v) => var_types.get(v).copied().unwrap_or(BpType::I64),
                },
            };
            if var_types.len() < max_defs {
                var_types.insert(dst.clone(), dst_ty);
            }
        }
    }

    // 4. Validate terminator targets, arity, and build CFG adjacency.
    let n = blocks.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (block_idx, block) in blocks.iter().enumerate() {
        let BpBlock {
            label,
            params: _,
            insts: _,
            term,
        } = block;
        match term {
            BpTerminator::Br { target } => {
                let t_idx = check_branch_target(label, target, &label_to_idx, blocks)?;
                succs[block_idx].push(t_idx);
                preds[t_idx].push(block_idx);
            }
            BpTerminator::Cbr {
                cond: _,
                then_target,
                else_target,
            } => {
                let t_idx = check_branch_target(label, then_target, &label_to_idx, blocks)?;
                let e_idx = check_branch_target(label, else_target, &label_to_idx, blocks)?;
                succs[block_idx].push(t_idx);
                preds[t_idx].push(block_idx);
                if e_idx != t_idx {
                    succs[block_idx].push(e_idx);
                    preds[e_idx].push(block_idx);
                }
            }
            BpTerminator::Ret { value: _ } => {}
        }
    }

    // 5. Compute canonical DFS preorder from entry (block 0) and verify full reachability.
    let mut visited = vec![false; n];
    let mut reachable_order = Vec::with_capacity(n);
    let mut stack = vec![0usize];
    while let Some(u) = stack.pop() {
        if visited[u] {
            continue;
        }
        visited[u] = true;
        reachable_order.push(u);
        // Push successors in reverse order so DFS visits `then` before `else`.
        for &v in succs[u].iter().rev() {
            if !visited[v] {
                stack.push(v);
            }
        }
    }

    if reachable_order.len() != n {
        let first_unreach = (0..n).find(|&i| !visited[i]).unwrap_or(0);
        return Err(BlockParamError::new(
            E_BP_UNREACHABLE_BLOCK,
            format!(
                "block `{}` is unreachable from entry block `{}`",
                blocks[first_unreach].label, blocks[0].label
            ),
        ));
    }

    // 6. Compute exact dominator sets via fixed-point iteration.
    let all_blocks: BTreeSet<usize> = (0..n).collect();
    let mut dom: Vec<BTreeSet<usize>> = vec![all_blocks; n];
    dom[0] = BTreeSet::from([0usize]);

    let mut changed = true;
    while changed {
        changed = false;
        for &b in &reachable_order {
            if b == 0 {
                continue;
            }
            let mut pred_iter = preds[b].iter().copied();
            let mut inter = if let Some(first_p) = pred_iter.next() {
                dom[first_p].clone()
            } else {
                BTreeSet::new()
            };
            for p in pred_iter {
                inter.retain(|x| dom[p].contains(x));
            }
            inter.insert(b);
            if inter != dom[b] {
                dom[b] = inter;
                changed = true;
            }
        }
    }

    // 7. Re-infer exact instruction types in dominance-respecting DFS preorder and verify
    //    strict dominance + type soundness for every instruction and terminator.
    for &block_idx in &reachable_order {
        let BpBlock {
            label,
            params: _,
            insts,
            term,
        } = &blocks[block_idx];

        for (inst_idx, BpInst { dst, kind }) in insts.iter().enumerate() {
            match kind {
                BpInstKind::Const { value: _ } => {
                    if let Some(slot) = var_types.get_mut(dst) {
                        *slot = BpType::I64;
                    }
                }
                BpInstKind::Mov { src } => {
                    check_operand_defined(src, block_idx, inst_idx, &def_sites, &dom, label)?;
                    let ty = infer_operand_type(src, &var_types)?;
                    if let Some(slot) = var_types.get_mut(dst) {
                        *slot = ty;
                    }
                }
                BpInstKind::BinOp { op: _, lhs, rhs } => {
                    check_operand_defined(lhs, block_idx, inst_idx, &def_sites, &dom, label)?;
                    check_operand_defined(rhs, block_idx, inst_idx, &def_sites, &dom, label)?;
                    let lhs_ty = infer_operand_type(lhs, &var_types)?;
                    let rhs_ty = infer_operand_type(rhs, &var_types)?;
                    if lhs_ty != BpType::I64 || rhs_ty != BpType::I64 {
                        return Err(BlockParamError::new(
                            E_BP_TYPE_MISMATCH,
                            format!(
                                "block `{label}`: binary op for `{dst}` requires `i64` operands, got `{}` and `{}`",
                                lhs_ty.as_str(),
                                rhs_ty.as_str()
                            ),
                        ));
                    }
                    if let Some(slot) = var_types.get_mut(dst) {
                        *slot = BpType::I64;
                    }
                }
                BpInstKind::Select {
                    cond,
                    then_val,
                    else_val,
                } => {
                    check_operand_defined(cond, block_idx, inst_idx, &def_sites, &dom, label)?;
                    check_operand_defined(then_val, block_idx, inst_idx, &def_sites, &dom, label)?;
                    check_operand_defined(else_val, block_idx, inst_idx, &def_sites, &dom, label)?;
                    let then_ty = infer_operand_type(then_val, &var_types)?;
                    let else_ty = infer_operand_type(else_val, &var_types)?;
                    if then_ty != else_ty {
                        return Err(BlockParamError::new(
                            E_BP_TYPE_MISMATCH,
                            format!(
                                "block `{label}`: `select` branches for `{dst}` have mismatched types `{}` vs `{}`",
                                then_ty.as_str(),
                                else_ty.as_str()
                            ),
                        ));
                    }
                    if let Some(slot) = var_types.get_mut(dst) {
                        *slot = then_ty;
                    }
                }
            }
        }

        // Terminator uses occur after all instructions in the block (`usize::MAX`).
        match term {
            BpTerminator::Br { target } => {
                let t_idx = label_to_idx[&target.label];
                for (arg_i, arg) in target.args.iter().enumerate() {
                    check_operand_defined(arg, block_idx, usize::MAX, &def_sites, &dom, label)?;
                    let arg_ty = infer_operand_type(arg, &var_types)?;
                    let expected_ty = blocks[t_idx].params[arg_i].ty;
                    if arg_ty != expected_ty {
                        return Err(BlockParamError::new(
                            E_BP_TYPE_MISMATCH,
                            format!(
                                "block `{label}` -> `{}` arg {arg_i}: expected `{}`, got `{}`",
                                target.label,
                                expected_ty.as_str(),
                                arg_ty.as_str()
                            ),
                        ));
                    }
                }
            }
            BpTerminator::Cbr {
                cond,
                then_target,
                else_target,
            } => {
                check_operand_defined(cond, block_idx, usize::MAX, &def_sites, &dom, label)?;
                for target in [then_target, else_target] {
                    let t_idx = label_to_idx[&target.label];
                    for (arg_i, arg) in target.args.iter().enumerate() {
                        check_operand_defined(arg, block_idx, usize::MAX, &def_sites, &dom, label)?;
                        let arg_ty = infer_operand_type(arg, &var_types)?;
                        let expected_ty = blocks[t_idx].params[arg_i].ty;
                        if arg_ty != expected_ty {
                            return Err(BlockParamError::new(
                                E_BP_TYPE_MISMATCH,
                                format!(
                                    "block `{label}` -> `{}` arg {arg_i}: expected `{}`, got `{}`",
                                    target.label,
                                    expected_ty.as_str(),
                                    arg_ty.as_str()
                                ),
                            ));
                        }
                    }
                }
            }
            BpTerminator::Ret { value } => {
                check_operand_defined(value, block_idx, usize::MAX, &def_sites, &dom, label)?;
                let val_ty = infer_operand_type(value, &var_types)?;
                if val_ty != *ret_ty {
                    return Err(BlockParamError::new(
                        E_BP_TYPE_MISMATCH,
                        format!(
                            "block `{label}`: `ret` value has type `{}`, expected `{}`",
                            val_ty.as_str(),
                            ret_ty.as_str()
                        ),
                    ));
                }
            }
        }
    }

    Ok(ValidatedBlockParamFn {
        inner: func.clone(),
        reachable_order,
    })
}

// ---------------------------------------------------------------------------
// Alpha-Normalized BLAKE3 Content Identity (`block_param_blake3`)
// ---------------------------------------------------------------------------

fn encode_u32(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn encode_operand(
    buf: &mut Vec<u8>,
    op: &BpOperand,
    canon_vars: &BTreeMap<String, u32>,
) -> Result<String, BlockParamError> {
    match op {
        BpOperand::Var(name) => {
            let Some(&id) = canon_vars.get(name) else {
                return Err(BlockParamError::new(
                    E_BP_UNDEF_VAR,
                    format!("canonicalization encountered unassigned variable `{name}`"),
                ));
            };
            buf.push(TAG_OP_VAR);
            encode_u32(buf, id);
            Ok(format!("%v{id}"))
        }
        BpOperand::Imm(val) => {
            buf.push(TAG_OP_IMM);
            buf.extend_from_slice(&val.to_le_bytes());
            Ok(val.to_string())
        }
    }
}

fn encode_branch_target(
    buf: &mut Vec<u8>,
    target: &BpBranchTarget,
    label_to_canon_block: &BTreeMap<String, u32>,
    canon_vars: &BTreeMap<String, u32>,
) -> Result<String, BlockParamError> {
    let BpBranchTarget { label, args } = target;
    let Some(&bb_id) = label_to_canon_block.get(label) else {
        return Err(BlockParamError::new(
            E_BP_UNKNOWN_BLOCK,
            format!("canonicalization encountered unknown block `{label}`"),
        ));
    };
    encode_u32(buf, bb_id);
    let args_len = u32::try_from(args.len()).map_err(|_| {
        BlockParamError::new(E_BP_PARSE_ERROR, "branch argument count exceeds u32")
    })?;
    encode_u32(buf, args_len);
    let mut rendered_args = Vec::with_capacity(args.len());
    for arg in args {
        rendered_args.push(encode_operand(buf, arg, canon_vars)?);
    }
    Ok(format!("bb{bb_id}({})", rendered_args.join(", ")))
}

/// Computes the full alpha-normalized BLAKE3 content identity report for a Block-Parameter SSA
/// function.
pub fn block_param_hash_report(
    func: &BlockParamFn,
) -> Result<BlockParamHashReport, BlockParamError> {
    let validated = validate_block_param_fn(func)?;
    let BlockParamFn {
        name: _,
        params,
        ret_ty,
        blocks,
    } = validated.func();
    let reachable_order = validated.reachable_order();

    // Assign canonical block IDs `0..n` purely from CFG DFS preorder from entry.
    let label_to_canon_block: BTreeMap<String, u32> = reachable_order
        .iter()
        .enumerate()
        .map(|(canon_idx, &orig_idx)| {
            let id = u32::try_from(canon_idx).map_err(|_| {
                BlockParamError::new(E_BP_PARSE_ERROR, "block count exceeds u32")
            })?;
            Ok((blocks[orig_idx].label.clone(), id))
        })
        .collect::<Result<_, BlockParamError>>()?;

    let mut bytes: Vec<u8> = Vec::with_capacity(256);
    bytes.extend_from_slice(MAGIC_HEADER);
    bytes.push(ret_ty.tag());
    let params_len = u32::try_from(params.len()).map_err(|_| {
        BlockParamError::new(E_BP_PARSE_ERROR, "parameter count exceeds u32")
    })?;
    encode_u32(&mut bytes, params_len);

    let max_canon_vars = params
        .len()
        .saturating_add(blocks.iter().map(|b| b.params.len().saturating_add(b.insts.len())).sum());
    let mut canon_vars: BTreeMap<String, u32> = BTreeMap::new();
    let mut next_var: u32 = 0;

    let mut rendered_fn_params = Vec::with_capacity(params.len());
    for BpParam { name, ty } in params {
        let id = next_var;
        next_var = next_var.saturating_add(1);
        if canon_vars.len() < max_canon_vars {
            canon_vars.insert(name.clone(), id);
        }
        bytes.push(ty.tag());
        rendered_fn_params.push(format!("%v{id}: {}", ty.as_str()));
    }

    let mut ir_lines: Vec<String> =
        Vec::with_capacity(reachable_order.len().saturating_mul(4).saturating_add(4));
    ir_lines.push(format!(
        "fn @canon({}) -> {} {{",
        rendered_fn_params.join(", "),
        ret_ty.as_str()
    ));

    let reachable_len = u32::try_from(reachable_order.len()).map_err(|_| {
        BlockParamError::new(E_BP_PARSE_ERROR, "reachable block count exceeds u32")
    })?;
    encode_u32(&mut bytes, reachable_len);

    for (canon_bb_id, &orig_idx) in reachable_order.iter().enumerate() {
        let BpBlock {
            label: _,
            params: bparams,
            insts,
            term,
        } = &blocks[orig_idx];

        bytes.push(TAG_BLOCK);
        let bparams_len = u32::try_from(bparams.len()).map_err(|_| {
            BlockParamError::new(E_BP_PARSE_ERROR, "block parameter count exceeds u32")
        })?;
        encode_u32(&mut bytes, bparams_len);

        let mut rendered_bparams = Vec::with_capacity(bparams.len());
        for BpParam { name, ty } in bparams {
            let id = next_var;
            next_var = next_var.saturating_add(1);
            if canon_vars.len() < max_canon_vars {
                canon_vars.insert(name.clone(), id);
            }
            bytes.push(ty.tag());
            rendered_bparams.push(format!("%v{id}: {}", ty.as_str()));
        }

        if rendered_bparams.is_empty() {
            ir_lines.push(format!("bb{canon_bb_id}:"));
        } else {
            ir_lines.push(format!(
                "bb{canon_bb_id}({}):",
                rendered_bparams.join(", ")
            ));
        }

        let insts_len = u32::try_from(insts.len()).map_err(|_| {
            BlockParamError::new(E_BP_PARSE_ERROR, "block instruction count exceeds u32")
        })?;
        encode_u32(&mut bytes, insts_len);
        for BpInst { dst, kind } in insts {
            let rendered_rhs = match kind {
                BpInstKind::Const { value } => {
                    bytes.push(TAG_INST_CONST);
                    bytes.extend_from_slice(&value.to_le_bytes());
                    format!("const {value}")
                }
                BpInstKind::Mov { src } => {
                    bytes.push(TAG_INST_MOV);
                    let r = encode_operand(&mut bytes, src, &canon_vars)?;
                    format!("mov {r}")
                }
                BpInstKind::BinOp { op, lhs, rhs } => {
                    bytes.push(TAG_INST_BINOP);
                    bytes.push(op.tag());
                    let rl = encode_operand(&mut bytes, lhs, &canon_vars)?;
                    let rr = encode_operand(&mut bytes, rhs, &canon_vars)?;
                    format!("{} {rl}, {rr}", op.as_str())
                }
                BpInstKind::Select {
                    cond,
                    then_val,
                    else_val,
                } => {
                    bytes.push(TAG_INST_SELECT);
                    let rc = encode_operand(&mut bytes, cond, &canon_vars)?;
                    let rt = encode_operand(&mut bytes, then_val, &canon_vars)?;
                    let re = encode_operand(&mut bytes, else_val, &canon_vars)?;
                    format!("select {rc}, {rt}, {re}")
                }
            };
            let dst_id = next_var;
            next_var = next_var.saturating_add(1);
            if canon_vars.len() < max_canon_vars {
                canon_vars.insert(dst.clone(), dst_id);
            }
            encode_u32(&mut bytes, dst_id);
            ir_lines.push(format!("  %v{dst_id} = {rendered_rhs}"));
        }

        match term {
            BpTerminator::Br { target } => {
                bytes.push(TAG_TERM_BR);
                let rt = encode_branch_target(
                    &mut bytes,
                    target,
                    &label_to_canon_block,
                    &canon_vars,
                )?;
                ir_lines.push(format!("  br {rt}"));
            }
            BpTerminator::Cbr {
                cond,
                then_target,
                else_target,
            } => {
                bytes.push(TAG_TERM_CBR);
                let rc = encode_operand(&mut bytes, cond, &canon_vars)?;
                let rt = encode_branch_target(
                    &mut bytes,
                    then_target,
                    &label_to_canon_block,
                    &canon_vars,
                )?;
                let re = encode_branch_target(
                    &mut bytes,
                    else_target,
                    &label_to_canon_block,
                    &canon_vars,
                )?;
                ir_lines.push(format!("  cbr {rc}, {rt}, {re}"));
            }
            BpTerminator::Ret { value } => {
                bytes.push(TAG_TERM_RET);
                let rv = encode_operand(&mut bytes, value, &canon_vars)?;
                ir_lines.push(format!("  ret {rv}"));
            }
        }
    }

    ir_lines.push("}".to_string());

    let digest = blake3::hash(&bytes).to_hex().to_string();
    Ok(BlockParamHashReport {
        domain: BLOCK_PARAM_SSA_DOMAIN.to_string(),
        blake3_hex: digest,
        canonical_bytes_len: bytes.len(),
        block_count: reachable_order.len(),
        alpha_normalized_ir: ir_lines.join("\n"),
    })
}

/// Computes the canonical 64-hex alpha-normalized BLAKE3 digest of a Block-Parameter SSA function.
pub fn block_param_blake3(func: &BlockParamFn) -> Result<String, BlockParamError> {
    Ok(block_param_hash_report(func)?.blake3_hex)
}

// ---------------------------------------------------------------------------
// Deterministic Reference Evaluator (`eval_block_param_fn`)
// ---------------------------------------------------------------------------

fn eval_operand(op: &BpOperand, env: &BTreeMap<String, i64>) -> Result<i64, BlockParamError> {
    match op {
        BpOperand::Imm(v) => Ok(*v),
        BpOperand::Var(name) => env.get(name).copied().ok_or_else(|| {
            BlockParamError::new(
                E_BP_UNDEF_VAR,
                format!("runtime lookup of undefined variable `{name}`"),
            )
        }),
    }
}

fn eval_inst(inst: &BpInst, env: &mut BTreeMap<String, i64>) -> Result<(), BlockParamError> {
    let BpInst { dst, kind } = inst;
    let val = match kind {
        BpInstKind::Const { value } => *value,
        BpInstKind::Mov { src } => eval_operand(src, env)?,
        BpInstKind::BinOp { op, lhs, rhs } => {
            let a = eval_operand(lhs, env)?;
            let b = eval_operand(rhs, env)?;
            match op {
                BpBinOp::Add => a.wrapping_add(b),
                BpBinOp::Sub => a.wrapping_sub(b),
                BpBinOp::Mul => a.wrapping_mul(b),
                BpBinOp::Div => {
                    if b == 0 {
                        0
                    } else {
                        a.wrapping_div(b)
                    }
                }
                BpBinOp::Rem => {
                    if b == 0 {
                        0
                    } else {
                        a.wrapping_rem(b)
                    }
                }
                BpBinOp::And => a & b,
                BpBinOp::Or => a | b,
                BpBinOp::Xor => a ^ b,
                BpBinOp::Shl => ((a as u64).wrapping_shl(u32::from(b.to_le_bytes()[0]))) as i64,
                BpBinOp::Shr => ((a as u64).wrapping_shr(u32::from(b.to_le_bytes()[0]))) as i64,
                BpBinOp::Eq => i64::from(a == b),
                BpBinOp::Ne => i64::from(a != b),
                BpBinOp::Lt => i64::from(a < b),
                BpBinOp::Le => i64::from(a <= b),
                BpBinOp::Gt => i64::from(a > b),
                BpBinOp::Ge => i64::from(a >= b),
            }
        }
        BpInstKind::Select {
            cond,
            then_val,
            else_val,
        } => {
            let c = eval_operand(cond, env)?;
            if c != 0 {
                eval_operand(then_val, env)?
            } else {
                eval_operand(else_val, env)?
            }
        }
    };
    env.insert(dst.clone(), val);
    Ok(())
}

/// Evaluates a Block-Parameter SSA function with exact simultaneous edge-argument semantics
/// and an explicit step budget.
pub fn eval_block_param_fn(
    func: &BlockParamFn,
    args: &[i64],
    step_budget: usize,
) -> Result<BpEvalResult, BlockParamError> {
    let validated = validate_block_param_fn(func)?;
    let BlockParamFn {
        name: _,
        params,
        ret_ty: _,
        blocks,
    } = validated.func();

    if args.len() != params.len() {
        return Err(BlockParamError::new(
            E_BP_ARG_ARITY,
            format!(
                "expected {} function argument(s), got {}",
                params.len(),
                args.len()
            ),
        ));
    }

    let label_to_idx: BTreeMap<&str, usize> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.label.as_str(), i))
        .collect();

    let mut env: BTreeMap<String, i64> = params
        .iter()
        .zip(args.iter())
        .map(|(p, &v)| (p.name.clone(), v))
        .collect();

    let mut cur_block: usize = 0;
    let mut steps_executed: usize = 0;
    let mut blocks_visited: usize = 0;

    loop {
        blocks_visited = blocks_visited.saturating_add(1);
        let BpBlock {
            label: _,
            params: _,
            insts,
            term,
        } = &blocks[cur_block];

        for inst in insts {
            steps_executed = steps_executed.saturating_add(1);
            if steps_executed > step_budget {
                return Err(BlockParamError::new(
                    E_BP_STEP_BUDGET,
                    format!("evaluation exceeded step budget of {step_budget}"),
                ));
            }
            eval_inst(inst, &mut env)?;
        }

        steps_executed = steps_executed.saturating_add(1);
        if steps_executed > step_budget {
            return Err(BlockParamError::new(
                E_BP_STEP_BUDGET,
                format!("evaluation exceeded step budget of {step_budget}"),
            ));
        }

        match term {
            BpTerminator::Ret { value } => {
                let return_value = eval_operand(value, &env)?;
                return Ok(BpEvalResult {
                    return_value,
                    steps_executed,
                    blocks_visited,
                });
            }
            BpTerminator::Br { target } => {
                let next_idx = label_to_idx[target.label.as_str()];
                // Simultaneous evaluation of all edge arguments BEFORE updating target block params.
                let mut evaluated = Vec::with_capacity(target.args.len());
                for arg in &target.args {
                    evaluated.push(eval_operand(arg, &env)?);
                }
                env.extend(
                    blocks[next_idx]
                        .params
                        .iter()
                        .zip(evaluated)
                        .map(|(p, val)| (p.name.clone(), val)),
                );
                cur_block = next_idx;
            }
            BpTerminator::Cbr {
                cond,
                then_target,
                else_target,
            } => {
                let c = eval_operand(cond, &env)?;
                let chosen = if c != 0 { then_target } else { else_target };
                let next_idx = label_to_idx[chosen.label.as_str()];
                let mut evaluated = Vec::with_capacity(chosen.args.len());
                for arg in &chosen.args {
                    evaluated.push(eval_operand(arg, &env)?);
                }
                env.extend(
                    blocks[next_idx]
                        .params
                        .iter()
                        .zip(evaluated)
                        .map(|(p, val)| (p.name.clone(), val)),
                );
                cur_block = next_idx;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Critical-Edge-Safe Lowering & Parallel-Copy Resolution
// ---------------------------------------------------------------------------

fn alloc_fresh_var(used_vars: &mut BTreeSet<String>, temp_counter: &mut usize) -> String {
    loop {
        let candidate = format!("%__pcopy_tmp_{}", *temp_counter);
        *temp_counter = (*temp_counter).saturating_add(1);
        if used_vars.insert(candidate.clone()) {
            return candidate;
        }
    }
}

fn alloc_fresh_label(
    used_labels: &mut BTreeSet<String>,
    base: &str,
    edge_counter: &mut usize,
) -> String {
    loop {
        let candidate = format!("__edge_{base}_{}", *edge_counter);
        *edge_counter = (*edge_counter).saturating_add(1);
        if used_labels.insert(candidate.clone()) {
            return candidate;
        }
    }
}

/// Sequentializes a simultaneous parallel copy `[(dst_i, src_i), ...]` (with distinct `dst_i`)
/// into an equivalent ordered list of `FlatCopy` moves, breaking any dependency cycles
/// (such as `%a <- %b, %b <- %a` or arbitrary k-cycles) with fresh non-colliding temporary moves.
///
/// Returns `(sequential_copies, cycle_temps_emitted)`.
pub fn resolve_parallel_copies(
    copies: &[(String, BpOperand)],
    used_vars: &mut BTreeSet<String>,
    temp_counter: &mut usize,
) -> (Vec<FlatCopy>, usize) {
    // Drop trivial self-copies `%x <- %x`.
    let mut pending: Vec<(String, BpOperand)> = copies
        .iter()
        .filter(|(dst, src)| !matches!(src, BpOperand::Var(v) if v == dst))
        .cloned()
        .collect();

    let mut emitted: Vec<FlatCopy> = Vec::with_capacity((pending.len()).saturating_add(1));
    let mut cycle_temps: usize = 0;

    while !pending.is_empty() {
        // Find a copy whose `dst` is NOT read as a source `Var` by any other pending copy.
        let ready_idx = pending.iter().position(|(dst, _)| {
            !pending
                .iter()
                .any(|(_, src)| matches!(src, BpOperand::Var(v) if v == dst))
        });

        if let Some(idx) = ready_idx {
            let (dst, src) = pending.remove(idx);
            emitted.push(FlatCopy { dst, src });
        } else {
            // Every remaining pending copy participates in a cycle (all sources are `Var`s).
            // Break the cycle by saving the first cycle's source into a fresh temporary.
            let src_var = match &pending[0].1 {
                BpOperand::Var(v) => v.clone(),
                BpOperand::Imm(_) => {
                    // Unreachable because an Imm-only entry wouldn't block any dst unless
                    // another entry reads pending[0].0; still handle safely.
                    let (dst, src) = pending.remove(0);
                    emitted.push(FlatCopy { dst, src });
                    continue;
                }
            };
            let tmp = alloc_fresh_var(used_vars, temp_counter);
            cycle_temps = cycle_temps.saturating_add(1);
            emitted.push(FlatCopy {
                dst: tmp.clone(),
                src: BpOperand::Var(src_var.clone()),
            });
            for (_, src) in &mut pending {
                if matches!(src, BpOperand::Var(v) if v == &src_var) {
                    *src = BpOperand::Var(tmp.clone());
                }
            }
        }
    }

    (emitted, cycle_temps)
}

/// Lowers a validated Block-Parameter SSA function into a flat, zero-block-parameter CFG
/// by splitting conditional branch edges with trampoline blocks and sequentializing all
/// parallel edge copies (including cyclic swaps).
pub fn lower_block_params_to_parallel_copies(
    func: &BlockParamFn,
) -> Result<FlatLoweredFn, BlockParamError> {
    let validated = validate_block_param_fn(func)?;
    let BlockParamFn {
        name,
        params,
        ret_ty,
        blocks,
    } = validated.func();

    let label_to_idx: BTreeMap<&str, usize> = blocks
        .iter()
        .enumerate()
        .map(|(idx, block)| (block.label.as_str(), idx))
        .collect();
    let mut used_labels: BTreeSet<String> =
        blocks.iter().map(|block| block.label.clone()).collect();
    let mut used_vars: BTreeSet<String> = params
        .iter()
        .map(|p| p.name.clone())
        .chain(blocks.iter().flat_map(|block| {
            block
                .params
                .iter()
                .map(|p| p.name.clone())
                .chain(block.insts.iter().map(|i| i.dst.clone()))
        }))
        .collect();

    let mut flat_blocks: Vec<FlatBlock> = Vec::with_capacity(blocks.len());
    let mut trampolines: Vec<FlatBlock> = Vec::with_capacity(blocks.len().saturating_mul(2));
    let mut temp_counter: usize = 0;
    let mut edge_counter: usize = 0;
    let mut split_edge_count: usize = 0;
    let mut cycle_temp_count: usize = 0;
    let mut total_copy_count: usize = 0;

    for block in blocks {
        let BpBlock {
            label,
            params: _,
            insts,
            term,
        } = block;

        match term {
            BpTerminator::Ret { value } => {
                flat_blocks.push(FlatBlock {
                    label: label.clone(),
                    is_edge_trampoline: false,
                    insts: insts.clone(),
                    edge_copies: Vec::new(),
                    term: FlatTerminator::Ret {
                        value: value.clone(),
                    },
                });
            }
            BpTerminator::Br { target } => {
                let t_idx = label_to_idx[target.label.as_str()];
                let pairs: Vec<(String, BpOperand)> = blocks[t_idx]
                    .params
                    .iter()
                    .zip(target.args.iter())
                    .map(|(p, a)| (p.name.clone(), a.clone()))
                    .collect();
                let (copies, c_temps) =
                    resolve_parallel_copies(&pairs, &mut used_vars, &mut temp_counter);
                cycle_temp_count = cycle_temp_count.saturating_add(c_temps);
                total_copy_count = total_copy_count.saturating_add(copies.len());
                flat_blocks.push(FlatBlock {
                    label: label.clone(),
                    is_edge_trampoline: false,
                    insts: insts.clone(),
                    edge_copies: copies,
                    term: FlatTerminator::Br {
                        target: target.label.clone(),
                    },
                });
            }
            BpTerminator::Cbr {
                cond,
                then_target,
                else_target,
            } => {
                let then_idx = label_to_idx[then_target.label.as_str()];
                let then_pairs: Vec<(String, BpOperand)> = blocks[then_idx]
                    .params
                    .iter()
                    .zip(then_target.args.iter())
                    .map(|(p, a)| (p.name.clone(), a.clone()))
                    .collect();
                let (then_copies, then_temps) =
                    resolve_parallel_copies(&then_pairs, &mut used_vars, &mut temp_counter);
                cycle_temp_count = cycle_temp_count.saturating_add(then_temps);
                total_copy_count = total_copy_count.saturating_add(then_copies.len());

                let resolved_then_label = if then_copies.is_empty() {
                    then_target.label.clone()
                } else {
                    let tramp_label = alloc_fresh_label(
                        &mut used_labels,
                        &format!("{label}_then"),
                        &mut edge_counter,
                    );
                    split_edge_count = split_edge_count.saturating_add(1);
                    trampolines.push(FlatBlock {
                        label: tramp_label.clone(),
                        is_edge_trampoline: true,
                        insts: Vec::new(),
                        edge_copies: then_copies,
                        term: FlatTerminator::Br {
                            target: then_target.label.clone(),
                        },
                    });
                    tramp_label
                };

                let else_idx = label_to_idx[else_target.label.as_str()];
                let else_pairs: Vec<(String, BpOperand)> = blocks[else_idx]
                    .params
                    .iter()
                    .zip(else_target.args.iter())
                    .map(|(p, a)| (p.name.clone(), a.clone()))
                    .collect();
                let (else_copies, else_temps) =
                    resolve_parallel_copies(&else_pairs, &mut used_vars, &mut temp_counter);
                cycle_temp_count = cycle_temp_count.saturating_add(else_temps);
                total_copy_count = total_copy_count.saturating_add(else_copies.len());

                let resolved_else_label = if else_copies.is_empty() {
                    else_target.label.clone()
                } else {
                    let tramp_label = alloc_fresh_label(
                        &mut used_labels,
                        &format!("{label}_else"),
                        &mut edge_counter,
                    );
                    split_edge_count = split_edge_count.saturating_add(1);
                    trampolines.push(FlatBlock {
                        label: tramp_label.clone(),
                        is_edge_trampoline: true,
                        insts: Vec::new(),
                        edge_copies: else_copies,
                        term: FlatTerminator::Br {
                            target: else_target.label.clone(),
                        },
                    });
                    tramp_label
                };

                flat_blocks.push(FlatBlock {
                    label: label.clone(),
                    is_edge_trampoline: false,
                    insts: insts.clone(),
                    edge_copies: Vec::new(),
                    term: FlatTerminator::Cbr {
                        cond: cond.clone(),
                        then_target: resolved_then_label,
                        else_target: resolved_else_label,
                    },
                });
            }
        }
    }

    flat_blocks.extend(trampolines);

    Ok(FlatLoweredFn {
        name: name.clone(),
        params: params.clone(),
        ret_ty: *ret_ty,
        blocks: flat_blocks,
        split_edge_count,
        cycle_temp_count,
        total_copy_count,
    })
}

/// Evaluates a `FlatLoweredFn` sequentially (executing `edge_copies` strictly one-by-one)
/// to verify exact semantic equivalence with `eval_block_param_fn`.
pub fn eval_flat_lowered_fn(
    flat: &FlatLoweredFn,
    args: &[i64],
    step_budget: usize,
) -> Result<BpEvalResult, BlockParamError> {
    let FlatLoweredFn {
        name: _,
        params,
        ret_ty: _,
        blocks,
        split_edge_count: _,
        cycle_temp_count: _,
        total_copy_count: _,
    } = flat;

    if blocks.is_empty() {
        return Err(BlockParamError::new(
            E_BP_EMPTY_FN,
            "flat lowered function has zero blocks",
        ));
    }
    if args.len() != params.len() {
        return Err(BlockParamError::new(
            E_BP_ARG_ARITY,
            format!(
                "expected {} function argument(s), got {}",
                params.len(),
                args.len()
            ),
        ));
    }

    let label_to_idx: BTreeMap<&str, usize> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.label.as_str(), i))
        .collect();

    let mut env: BTreeMap<String, i64> = params
        .iter()
        .zip(args.iter())
        .map(|(p, &v)| (p.name.clone(), v))
        .collect();

    let mut cur_block: usize = 0;
    let mut steps_executed: usize = 0;
    let mut blocks_visited: usize = 0;

    loop {
        blocks_visited = blocks_visited.saturating_add(1);
        let FlatBlock {
            label: _,
            is_edge_trampoline: _,
            insts,
            edge_copies,
            term,
        } = &blocks[cur_block];

        for inst in insts {
            steps_executed = steps_executed.saturating_add(1);
            if steps_executed > step_budget {
                return Err(BlockParamError::new(
                    E_BP_STEP_BUDGET,
                    format!("flat evaluation exceeded step budget of {step_budget}"),
                ));
            }
            eval_inst(inst, &mut env)?;
        }

        // Sequential copy execution (NOT simultaneous — tests that parallel copies were
        // sequentialized without any lost-copy bugs).
        let max_env = params.len().saturating_add(
            blocks
                .iter()
                .map(|b| b.insts.len().saturating_add(b.edge_copies.len()))
                .sum::<usize>(),
        );
        for FlatCopy { dst, src } in edge_copies {
            steps_executed = steps_executed.saturating_add(1);
            if steps_executed > step_budget {
                return Err(BlockParamError::new(
                    E_BP_STEP_BUDGET,
                    format!("flat evaluation exceeded step budget of {step_budget}"),
                ));
            }
            let v = eval_operand(src, &env)?;
            if !env.contains_key(dst) && env.len() >= max_env {
                return Err(BlockParamError::new(
                    E_BP_STEP_BUDGET,
                    "flat evaluation exceeded environment capacity".to_string(),
                ));
            }
            env.insert(dst.clone(), v);
        }

        steps_executed = steps_executed.saturating_add(1);
        if steps_executed > step_budget {
            return Err(BlockParamError::new(
                E_BP_STEP_BUDGET,
                format!("flat evaluation exceeded step budget of {step_budget}"),
            ));
        }

        match term {
            FlatTerminator::Ret { value } => {
                let return_value = eval_operand(value, &env)?;
                return Ok(BpEvalResult {
                    return_value,
                    steps_executed,
                    blocks_visited,
                });
            }
            FlatTerminator::Br { target } => {
                cur_block = *label_to_idx.get(target.as_str()).ok_or_else(|| {
                    BlockParamError::new(
                        E_BP_UNKNOWN_BLOCK,
                        format!("flat branch to unknown block `{target}`"),
                    )
                })?;
            }
            FlatTerminator::Cbr {
                cond,
                then_target,
                else_target,
            } => {
                let c = eval_operand(cond, &env)?;
                let target = if c != 0 { then_target } else { else_target };
                cur_block = *label_to_idx.get(target.as_str()).ok_or_else(|| {
                    BlockParamError::new(
                        E_BP_UNKNOWN_BLOCK,
                        format!("flat conditional branch to unknown block `{target}`"),
                    )
                })?;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Comprehensive Unit Tests (`>= 12` tests)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    const FIB_SWAP_SRC: &str = r#"
fn fib_loop(%n: i64) -> i64 {
entry:
  br loop(0, 1, %n)
loop(%a: i64, %b: i64, %rem: i64):
  %done = le %rem, 0
  cbr %done, exit(%a), step()
step:
  %next = add %a, %b
  %rem1 = sub %rem, 1
  br loop(%b, %next, %rem1)
exit(%res: i64):
  ret %res
}
"#;

    const CYCLIC_SWAP_SRC: &str = r#"
fn swap_n_times(%x: i64, %y: i64, %n: i64) -> i64 {
entry:
  br loop(%x, %y, %n)
loop(%a: i64, %b: i64, %k: i64):
  %done = le %k, 0
  cbr %done, done_bb(%a, %b), body()
body:
  %k1 = sub %k, 1
  br loop(%b, %a, %k1)
done_bb(%final_a: i64, %final_b: i64):
  %hi = mul %final_a, 1000
  %out = add %hi, %final_b
  ret %out
}
"#;

    const THREE_CYCLE_SRC: &str = r#"
fn rotate3(%x: i64, %y: i64, %z: i64, %n: i64) -> i64 {
entry:
  br rot(%x, %y, %z, %n)
rot(%a: i64, %b: i64, %c: i64, %k: i64):
  %done = le %k, 0
  cbr %done, exit(%a, %b, %c), step()
step:
  %k1 = sub %k, 1
  br rot(%b, %c, %a, %k1)
exit(%ra: i64, %rb: i64, %rc: i64):
  %t0 = mul %ra, 100
  %t1 = mul %rb, 10
  %t2 = add %t0, %t1
  %out = add %t2, %rc
  ret %out
}
"#;

    #[test]
    fn test_01_parse_validate_and_eval_fib_loop() {
        let func = parse_block_param_fn(FIB_SWAP_SRC).expect("valid fib_loop");
        validate_block_param_fn(&func).expect("validates");
        let lowered = lower_block_params_to_parallel_copies(&func).expect("lowers");

        let expected = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
        for (n, &want) in expected.iter().enumerate() {
            let bp_res = eval_block_param_fn(&func, &[n as i64], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval bp");
            let flat_res = eval_flat_lowered_fn(&lowered, &[n as i64], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval flat");
            assert_eq!(bp_res.return_value, want, "fib({n}) bp mismatch");
            assert_eq!(flat_res.return_value, want, "fib({n}) flat mismatch");
        }
    }

    #[test]
    fn test_02_cyclic_swap_no_lost_copy_in_lowering() {
        let func = parse_block_param_fn(CYCLIC_SWAP_SRC).expect("valid swap_n_times");
        let lowered = lower_block_params_to_parallel_copies(&func).expect("lowers");
        assert!(
            lowered.cycle_temp_count >= 1,
            "cyclic swap %a <-> %b must allocate at least one cycle-breaking temp"
        );

        for k in 0..=6 {
            let bp_res = eval_block_param_fn(&func, &[11, 29, k], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval bp");
            let flat_res = eval_flat_lowered_fn(&lowered, &[11, 29, k], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval flat");
            let want = if k % 2 == 0 { 11_029 } else { 29_011 };
            assert_eq!(bp_res.return_value, want, "k={k} bp");
            assert_eq!(flat_res.return_value, want, "k={k} flat");
        }
    }

    #[test]
    fn test_03_three_cycle_rotation_lowering_equivalence() {
        let func = parse_block_param_fn(THREE_CYCLE_SRC).expect("valid rotate3");
        let lowered = lower_block_params_to_parallel_copies(&func).expect("lowers");
        assert!(
            lowered.cycle_temp_count >= 1,
            "3-cycle (%b, %c, %a) must emit cycle-breaking temp"
        );

        let expected = [123, 231, 312, 123, 231, 312];
        for (k, &want) in expected.iter().enumerate() {
            let bp_res = eval_block_param_fn(&func, &[1, 2, 3, k as i64], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval bp");
            let flat_res =
                eval_flat_lowered_fn(&lowered, &[1, 2, 3, k as i64], DEFAULT_EVAL_STEP_BUDGET)
                    .expect("eval flat");
            assert_eq!(bp_res.return_value, want, "rotate3 k={k} bp");
            assert_eq!(flat_res.return_value, want, "rotate3 k={k} flat");
        }
    }

    #[test]
    fn test_04_critical_edge_diamond_with_conditional_args() {
        let src = r#"
fn clamp_branch(%x: i64, %flag: i64) -> i64 {
entry:
  %p = add %x, 10
  %q = sub %x, 10
  cbr %flag, join(%p, 1), join(%q, 2)
join(%val: i64, %tag: i64):
  %r = mul %val, %tag
  ret %r
}
"#;
        let func = parse_block_param_fn(src).expect("valid diamond");
        let lowered = lower_block_params_to_parallel_copies(&func).expect("lowers");
        assert_eq!(
            lowered.split_edge_count, 2,
            "both cbr edges carrying args to `join` must be split into trampolines"
        );

        for (x, flag, want) in [(25, 1, 35), (25, 0, 30), (-5, 1, 5), (-5, 0, -30)] {
            let bp = eval_block_param_fn(&func, &[x, flag], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval bp");
            let flat = eval_flat_lowered_fn(&lowered, &[x, flag], DEFAULT_EVAL_STEP_BUDGET)
                .expect("eval flat");
            assert_eq!(bp.return_value, want);
            assert_eq!(flat.return_value, want);
        }
    }

    #[test]
    fn test_05_alpha_rename_vars_and_block_labels_invariance() {
        let orig = r#"
fn compute_orig(%x: i64, %y: i64) -> i64 {
entry:
  %cond = lt %x, %y
  cbr %cond, then_bb(%x, %y), else_bb(%y, %x)
then_bb(%lo: i64, %hi: i64):
  %d1 = sub %hi, %lo
  br join_bb(%d1, %hi)
else_bb(%a: i64, %b: i64):
  %d2 = sub %b, %a
  br join_bb(%d2, %b)
join_bb(%diff: i64, %maxv: i64):
  %res = add %diff, %maxv
  ret %res
}
"#;
        // Rename function, every SSA variable, every block label, AND reorder non-entry blocks.
        let renamed = r#"
fn totally_different_name(%foo: i64, %bar: i64) -> i64 {
start_here:
  %cmp_flag = lt %foo, %bar
  cbr %cmp_flag, left_branch(%foo, %bar), right_branch(%bar, %foo)
merge_lbl(%delta: i64, %top: i64):
  %final_out = add %delta, %top
  ret %final_out
right_branch(%u: i64, %v: i64):
  %s2 = sub %v, %u
  br merge_lbl(%s2, %v)
left_branch(%small: i64, %big: i64):
  %s1 = sub %big, %small
  br merge_lbl(%s1, %big)
}
"#;
        let f1 = parse_block_param_fn(orig).expect("orig");
        let f2 = parse_block_param_fn(renamed).expect("renamed");
        let h1 = block_param_blake3(&f1).expect("hash orig");
        let h2 = block_param_blake3(&f2).expect("hash renamed");
        assert_eq!(h1.len(), 64);
        assert_eq!(
            h1, h2,
            "renaming vars, block labels, fn name, and block order must preserve BLAKE3 digest"
        );
    }

    #[test]
    fn test_06_opcode_constant_and_edge_arg_tamper_sensitivity() {
        let base = r#"
fn f(%x: i64, %y: i64) -> i64 {
entry:
  br join(%x, %y)
join(%a: i64, %b: i64):
  %t = add %a, 7
  %r = sub %t, %b
  ret %r
}
"#;
        let mut_opcode = base.replace("sub %t, %b", "mul %t, %b");
        let mut_const = base.replace("add %a, 7", "add %a, 8");
        let mut_edge_pos = base.replace("br join(%x, %y)", "br join(%y, %x)");

        let h_base = block_param_blake3(&parse_block_param_fn(base).unwrap()).unwrap();
        let h_op = block_param_blake3(&parse_block_param_fn(&mut_opcode).unwrap()).unwrap();
        let h_const = block_param_blake3(&parse_block_param_fn(&mut_const).unwrap()).unwrap();
        let h_edge = block_param_blake3(&parse_block_param_fn(&mut_edge_pos).unwrap()).unwrap();

        assert_ne!(h_base, h_op, "opcode mutation must change BLAKE3 digest");
        assert_ne!(h_base, h_const, "constant mutation must change BLAKE3 digest");
        assert_ne!(h_base, h_edge, "edge-arg swap must change BLAKE3 digest");
    }

    #[test]
    fn test_07_reject_phi_nodes_fail_closed() {
        let src = r#"
fn bad_phi(%x: i64) -> i64 {
entry:
  %v = phi %x, 0
  ret %v
}
"#;
        let err = parse_block_param_fn(src).expect_err("phi must be rejected");
        assert_eq!(err.code, E_BP_PHI_FORBIDDEN);
    }

    #[test]
    fn test_08_reject_arity_mismatch_fail_closed() {
        let src = r#"
fn bad_arity(%x: i64) -> i64 {
entry:
  br join(%x)
join(%a: i64, %b: i64):
  %r = add %a, %b
  ret %r
}
"#;
        let func = parse_block_param_fn(src).expect("parses");
        let err = validate_block_param_fn(&func).expect_err("arity mismatch must fail");
        assert_eq!(err.code, E_BP_ARITY_MISMATCH);
    }

    #[test]
    fn test_09_reject_unknown_block_fail_closed() {
        let src = r#"
fn bad_target(%x: i64) -> i64 {
entry:
  br ghost_bb(%x)
}
"#;
        let func = parse_block_param_fn(src).expect("parses");
        let err = validate_block_param_fn(&func).expect_err("unknown block must fail");
        assert_eq!(err.code, E_BP_UNKNOWN_BLOCK);
    }

    #[test]
    fn test_10_reject_duplicate_block_and_duplicate_param() {
        let dup_block = r#"
fn bad_dup_bb(%x: i64) -> i64 {
entry:
  br done(%x)
done(%a: i64):
  ret %a
done(%b: i64):
  ret %b
}
"#;
        let err = validate_block_param_fn(&parse_block_param_fn(dup_block).unwrap())
            .expect_err("dup block must fail");
        assert_eq!(err.code, E_BP_DUP_BLOCK);

        let dup_param = r#"
fn bad_dup_param(%x: i64) -> i64 {
entry:
  br done(%x, %x)
done(%a: i64, %a: i64):
  ret %a
}
"#;
        let err = validate_block_param_fn(&parse_block_param_fn(dup_param).unwrap())
            .expect_err("dup param must fail");
        assert_eq!(err.code, E_BP_DUP_PARAM);
    }

    #[test]
    fn test_11_reject_non_dominating_use_and_use_before_def() {
        // Non-dominating sibling branch use: `%t` is defined only in `left`, used in `join`.
        let non_dom = r#"
fn bad_dom(%c: i64, %x: i64) -> i64 {
entry:
  cbr %c, left(), right()
left:
  %t = add %x, 1
  br join()
right:
  br join()
join:
  ret %t
}
"#;
        let err = validate_block_param_fn(&parse_block_param_fn(non_dom).unwrap())
            .expect_err("non-dominating use must fail");
        assert_eq!(err.code, E_BP_UNDEF_VAR);

        // Same-block use-before-def.
        let ubd = r#"
fn bad_ubd(%x: i64) -> i64 {
entry:
  %a = add %b, %x
  %b = const 5
  ret %a
}
"#;
        let err = validate_block_param_fn(&parse_block_param_fn(ubd).unwrap())
            .expect_err("use-before-def must fail");
        assert_eq!(err.code, E_BP_UNDEF_VAR);
    }

    #[test]
    fn test_12_euclidean_gcd_loop_and_budget_enforcement() {
        let gcd_src = r#"
fn gcd(%a0: i64, %b0: i64) -> i64 {
entry:
  br loop(%a0, %b0)
loop(%a: i64, %b: i64):
  %is_zero = eq %b, 0
  cbr %is_zero, done(%a), step()
step:
  %r = rem %a, %b
  br loop(%b, %r)
done(%res: i64):
  ret %res
}
"#;
        let func = parse_block_param_fn(gcd_src).expect("valid gcd");
        let lowered = lower_block_params_to_parallel_copies(&func).expect("lowers");
        for (a, b, want) in [(48, 18, 6), (1071, 462, 21), (17, 13, 1), (0, 9, 9)] {
            let bp = eval_block_param_fn(&func, &[a, b], DEFAULT_EVAL_STEP_BUDGET).unwrap();
            let flat = eval_flat_lowered_fn(&lowered, &[a, b], DEFAULT_EVAL_STEP_BUDGET).unwrap();
            assert_eq!(bp.return_value, want);
            assert_eq!(flat.return_value, want);
        }

        // Tight step budget must fail closed with E_BP_STEP_BUDGET.
        let err = eval_block_param_fn(&func, &[1071, 462], 3).expect_err("tight budget fails");
        assert_eq!(err.code, E_BP_STEP_BUDGET);
    }

    #[test]
    fn test_13_reject_unreachable_block_and_entry_params() {
        let unreach = r#"
fn bad_unreach(%x: i64) -> i64 {
entry:
  ret %x
dead(%y: i64):
  ret %y
}
"#;
        let err = validate_block_param_fn(&parse_block_param_fn(unreach).unwrap())
            .expect_err("unreachable block must fail");
        assert_eq!(err.code, E_BP_UNREACHABLE_BLOCK);

        let entry_params = r#"
fn bad_entry(%x: i64) -> i64 {
entry(%p: i64):
  ret %p
}
"#;
        let err = validate_block_param_fn(&parse_block_param_fn(entry_params).unwrap())
            .expect_err("entry block with params must fail");
        assert_eq!(err.code, E_BP_ENTRY_BLOCK_PARAMS);
    }

    #[test]
    fn test_14_parallel_copy_self_move_and_fanout_with_cycle() {
        // `%a <- %b, %b <- %a, %c <- %b, %d <- %d`
        // Expect `%d <- %d` dropped, `%c <- %b` emitted BEFORE `%b` is overwritten,
        // and `%a <-> %b` broken with 1 fresh temp.
        let pairs = vec![
            ("%a".to_string(), BpOperand::Var("%b".to_string())),
            ("%b".to_string(), BpOperand::Var("%a".to_string())),
            ("%c".to_string(), BpOperand::Var("%b".to_string())),
            ("%d".to_string(), BpOperand::Var("%d".to_string())),
        ];
        let mut used = BTreeSet::from([
            "%a".to_string(),
            "%b".to_string(),
            "%c".to_string(),
            "%d".to_string(),
            "%__pcopy_tmp_0".to_string(), // pre-occupied to test collision avoidance!
        ]);
        let mut ctr = 0usize;
        let (copies, temps) = resolve_parallel_copies(&pairs, &mut used, &mut ctr);
        assert_eq!(temps, 1);
        assert!(
            copies
                .iter()
                .all(|c| c.dst != "%__pcopy_tmp_0"),
            "fresh temp must not collide with pre-existing `%__pcopy_tmp_0`"
        );

        // Execute sequential copies on (a=10, b=20, c=30, d=40) and verify exact parallel semantics.
        let mut env = BTreeMap::from([
            ("%a".to_string(), 10i64),
            ("%b".to_string(), 20i64),
            ("%c".to_string(), 30i64),
            ("%d".to_string(), 40i64),
        ]);
        for FlatCopy { dst, src } in &copies {
            let v = eval_operand(src, &env).unwrap();
            env.insert(dst.clone(), v);
        }
        assert_eq!(env["%a"], 20);
        assert_eq!(env["%b"], 10);
        assert_eq!(env["%c"], 20);
        assert_eq!(env["%d"], 40);
    }
}
