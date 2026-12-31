#![forbid(unsafe_code)]
//! Static monomorphized first-order effect handlers (`uses { ... }` / `with { ... }` -> static `call_sw`).
//!
//! Compiles direct-style first-order capability effects into zero-cost static `StoreWorld`
//! `.nssa` programs with:
//! - Pure-by-default semantics (empty `uses` forbids ANY `eff` statement).
//! - Exhaustive, acyclic handler binding validation (zero runtime continuations, closures,
//!   heap allocation, dynamic dispatch, or subprocess execution).
//! - Alpha-normalized BLAKE3 source AST identity (`EFFECT_SOURCE_AST_DOMAIN`) decoupled from
//!   handler-bound monomorphized identity (`EFFECT_MONOMORPH_DOMAIN`), enabling deterministic
//!   simulation testing (DST) by swapping `Real*` <-> `Mock*` handlers at zero runtime cost.
//! - Honest boundary: monomorphization NEVER admits execution (`execution_admitted() == false`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::Serialize;

use crate::pcc_ssa::bytes_to_hex;

/// Canonical BLAKE3 domain tag for monomorphized effectful programs.
pub const EFFECT_MONOMORPH_DOMAIN: &str = "noble-effect-monomorph/v1";

/// Canonical BLAKE3 domain tag for alpha-normalized effectful source ASTs.
pub const EFFECT_SOURCE_AST_DOMAIN: &str = "noble-effect-source-ast/v1";

/// Canonical BLAKE3 domain tag for lowered `StoreWorld` `.nssa` text.
pub const EFFECT_LOWERED_NSSA_DOMAIN: &str = "noble-effect-lowered-nssa/v1";

/// Maximum length of a validated ASCII effect or operation identifier.
pub const MAX_EFFECT_IDENT_LEN: usize = 64;

/// Maximum first-order scalar parameter count per effect operation.
///
/// Aligned with StoreWorld `call_sw` System V scalar ABI ceiling (`1..=4` args in
/// `nssa_store_world_ir.rs`).
pub const MAX_EFFECT_OP_ARITY: u8 = 4;

/// Reserved compiler prefix for synthetic effect-lowering SSA identifiers (e.g., `%__eff_unit`).
pub const RESERVED_EFFECT_VAR_PREFIX: &str = "__eff_";

/// Maximum total statements permitted in an effectful function or lowered output.
pub const MAX_EFFECT_STMTS: usize = 4096;

/// Maximum control-flow nesting depth for `if_nz` and `for` blocks.
pub const MAX_EFFECT_NESTING_DEPTH: usize = 32;

/// Maximum source input size accepted by the effect surface parser (256 KiB).
pub const MAX_EFFECT_SOURCE_BYTES: usize = 256 * 1024;

/// Maximum registered effect declarations in a single `EffectRegistry`.
pub const MAX_EFFECT_DECLS: usize = 128;

/// Maximum operations permitted in a single `EffectDecl`.
pub const MAX_EFFECT_OPS_PER_DECL: usize = 64;

/// Maximum iterations per loop in the bounded deterministic simulation evaluator.
pub const MAX_EVAL_LOOP_ITERS: u64 = 1 << 16;

/// Maximum total evaluation steps in the bounded deterministic simulation evaluator.
pub const MAX_EVAL_STEPS: usize = 65_536;

/// Maximum entries recorded in `MockWorldState::call_log`.
pub const MAX_MOCK_LOG_ENTRIES: usize = 4096;

pub const E_EFF_INVALID_IDENT: &str = "E_EFF_INVALID_IDENT";
pub const E_EFF_INVALID_HASH: &str = "E_EFF_INVALID_HASH";
pub const E_EFF_PARSE: &str = "E_EFF_PARSE";
pub const E_EFF_TRAILING_SOURCE: &str = "E_EFF_TRAILING_SOURCE";
pub const E_EFF_DEAD_AFTER_RET: &str = "E_EFF_DEAD_AFTER_RET";
pub const E_EFF_PURE_BY_DEFAULT: &str = "E_EFF_PURE_BY_DEFAULT";
pub const E_EFF_UNDECLARED_EFFECT: &str = "E_EFF_UNDECLARED_EFFECT";
pub const E_EFF_UNKNOWN_EFFECT: &str = "E_EFF_UNKNOWN_EFFECT";
pub const E_EFF_UNKNOWN_OP: &str = "E_EFF_UNKNOWN_OP";
pub const E_EFF_ARITY_MISMATCH: &str = "E_EFF_ARITY_MISMATCH";
pub const E_EFF_UNHANDLED_EFFECT: &str = "E_EFF_UNHANDLED_EFFECT";
pub const E_EFF_HANDLER_INCOMPLETE: &str = "E_EFF_HANDLER_INCOMPLETE";
pub const E_EFF_HANDLER_DUPLICATE: &str = "E_EFF_HANDLER_DUPLICATE";
pub const E_EFF_HANDLER_EXTRA_OP: &str = "E_EFF_HANDLER_EXTRA_OP";
pub const E_EFF_HANDLER_CYCLE: &str = "E_EFF_HANDLER_CYCLE";
pub const E_EFF_MONOMORPH_OVERFLOW: &str = "E_EFF_MONOMORPH_OVERFLOW";
pub const E_EFF_UNINIT_VAR: &str = "E_EFF_UNINIT_VAR";
pub const E_EFF_EVAL_FAULT: &str = "E_EFF_EVAL_FAULT";

// ============================================================================
// Core Validated Types & Closed Enums
// ============================================================================

/// Fail-closed error returned by effect parsing, checking, monomorphization, and simulation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EffectError {
    code: &'static str,
    message: String,
}

impl EffectError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    pub const fn code(&self) -> &'static str {
        self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for EffectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for EffectError {}

/// Validated ASCII identifier (`^[A-Za-z][A-Za-z0-9_]{0,63}$`) for effect names.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct EffectIdent(String);

impl EffectIdent {
    /// Parse and validate an ASCII effect identifier (`1..=64` bytes).
    pub fn parse(raw: &str) -> Result<Self, EffectError> {
        validate_ascii_ident(raw, "effect identifier")?;
        Ok(Self(raw.to_string()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for EffectIdent {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Closed capability classification for first-order Noble effects.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum EffectCapKind {
    Clock,
    Kv,
    Net,
    Blk,
    Crypto,
    Sip,
    Custom(EffectIdent),
}

impl EffectCapKind {
    pub fn from_ident(ident: EffectIdent) -> Self {
        match ident.as_str() {
            "Clock" => Self::Clock,
            "Kv" => Self::Kv,
            "Net" => Self::Net,
            "Blk" => Self::Blk,
            "Crypto" => Self::Crypto,
            "Sip" => Self::Sip,
            _ => Self::Custom(ident),
        }
    }

    pub fn parse(raw: &str) -> Result<Self, EffectError> {
        let ident = EffectIdent::parse(raw)?;
        Ok(Self::from_ident(ident))
    }

    pub fn as_str(&self) -> &str {
        match self {
            Self::Clock => "Clock",
            Self::Kv => "Kv",
            Self::Net => "Net",
            Self::Blk => "Blk",
            Self::Crypto => "Crypto",
            Self::Sip => "Sip",
            Self::Custom(ident) => ident.as_str(),
        }
    }

    pub fn to_ident(&self) -> EffectIdent {
        match self {
            Self::Clock => EffectIdent("Clock".to_string()),
            Self::Kv => EffectIdent("Kv".to_string()),
            Self::Net => EffectIdent("Net".to_string()),
            Self::Blk => EffectIdent("Blk".to_string()),
            Self::Crypto => EffectIdent("Crypto".to_string()),
            Self::Sip => EffectIdent("Sip".to_string()),
            Self::Custom(ident) => ident.clone(),
        }
    }
}

/// Validated 32-byte content-addressed BLAKE3 callee digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct CalleeHash([u8; 32]);

impl CalleeHash {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Parse a strict 64-character lowercase hexadecimal BLAKE3 digest.
    pub fn parse_hex(raw: &str) -> Result<Self, EffectError> {
        let bytes = raw.as_bytes();
        if bytes.len() != 64 {
            return Err(EffectError::new(
                E_EFF_INVALID_HASH,
                format!("expected 64 lowercase hex characters, got {}", bytes.len()),
            ));
        }
        let mut out = [0u8; 32];
        for (i, slot) in out.iter_mut().enumerate() {
            let hi = decode_lower_hex_nibble(bytes[i.saturating_mul(2)])?;
            let lo = decode_lower_hex_nibble(bytes[i.saturating_mul(2).saturating_add(1)])?;
            *slot = (hi << 4) | lo;
        }
        Ok(Self(out))
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    pub fn to_hex(&self) -> String {
        bytes_to_hex(&self.0)
    }
}

impl fmt::Display for CalleeHash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// First-order scalar operation signature (`param_count <= 6`, returns scalar `i64`/`u64`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EffectOpSig {
    name: String,
    param_count: u8,
}

impl EffectOpSig {
    pub fn new(name: &str, param_count: u8) -> Result<Self, EffectError> {
        validate_ascii_ident(name, "effect operation name")?;
        if param_count > MAX_EFFECT_OP_ARITY {
            return Err(EffectError::new(
                E_EFF_ARITY_MISMATCH,
                format!(
                    "effect op `{name}` arity {param_count} exceeds maximum {MAX_EFFECT_OP_ARITY}"
                ),
            ));
        }
        Ok(Self {
            name: name.to_string(),
            param_count,
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub const fn param_count(&self) -> u8 {
        self.param_count
    }
}

/// Closed first-order effect interface declaration.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EffectDecl {
    name: EffectIdent,
    cap_kind: EffectCapKind,
    ops: Vec<EffectOpSig>,
}

impl EffectDecl {
    pub fn new(name: EffectIdent, ops: Vec<EffectOpSig>) -> Result<Self, EffectError> {
        if ops.is_empty() {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("effect `{name}` must declare at least one operation"),
            ));
        }
        if ops.len() > MAX_EFFECT_OPS_PER_DECL {
            return Err(EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                format!(
                    "effect `{name}` declares {} ops, exceeding limit {MAX_EFFECT_OPS_PER_DECL}",
                    ops.len()
                ),
            ));
        }
        let mut seen = BTreeSet::new();
        for op in &ops {
            if !seen.insert(op.name.clone()) {
                return Err(EffectError::new(
                    E_EFF_HANDLER_DUPLICATE,
                    format!("duplicate operation `{}` in effect `{name}`", op.name),
                ));
            }
        }
        let cap_kind = EffectCapKind::from_ident(name.clone());
        Ok(Self {
            name,
            cap_kind,
            ops,
        })
    }

    pub fn name(&self) -> &EffectIdent {
        &self.name
    }

    pub fn cap_kind(&self) -> &EffectCapKind {
        &self.cap_kind
    }

    pub fn ops(&self) -> &[EffectOpSig] {
        &self.ops
    }

    pub fn op_sig(&self, op_name: &str) -> Option<&EffectOpSig> {
        self.ops.iter().find(|op| op.name == op_name)
    }
}

/// Registry of declared first-order effect interfaces.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct EffectRegistry {
    decls: BTreeMap<EffectIdent, EffectDecl>,
}

impl EffectRegistry {
    pub fn new() -> Self {
        Self {
            decls: BTreeMap::new(),
        }
    }

    pub fn register(&mut self, decl: EffectDecl) -> Result<(), EffectError> {
        if self.decls.len() >= MAX_EFFECT_DECLS {
            return Err(EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                format!("effect registry exceeds maximum {MAX_EFFECT_DECLS} declarations"),
            ));
        }
        let key = decl.name.clone();
        if self.decls.contains_key(&key) {
            return Err(EffectError::new(
                E_EFF_HANDLER_DUPLICATE,
                format!("duplicate effect declaration `{key}`"),
            ));
        }
        let _ = self.decls.insert(key, decl);
        Ok(())
    }

    pub fn get(&self, ident: &EffectIdent) -> Option<&EffectDecl> {
        self.decls.get(ident)
    }

    pub fn decls(&self) -> &BTreeMap<EffectIdent, EffectDecl> {
        &self.decls
    }
}

/// Purity discipline of a handler's implementing callee (acyclic DAG only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum CalleeEffectPurity {
    Pure,
    UsesEffects(BTreeSet<EffectIdent>),
}

/// Optional pure inline expression used for zero-call deterministic simulation mocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum InlineMockExpr {
    Const(u64),
    Arg(u8),
    AddConst { arg: u8, imm: u64 },
    XorConst { arg: u8, imm: u64 },
}

/// Static handler callee target bound to an effect operation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CalleeTarget {
    callee_name: String,
    callee_hash: CalleeHash,
    purity: CalleeEffectPurity,
    inline_mock: Option<InlineMockExpr>,
}

impl CalleeTarget {
    pub fn new(
        callee_name: &str,
        callee_hash: CalleeHash,
        purity: CalleeEffectPurity,
    ) -> Result<Self, EffectError> {
        validate_ascii_ident(callee_name, "callee name")?;
        Ok(Self {
            callee_name: callee_name.to_string(),
            callee_hash,
            purity,
            inline_mock: None,
        })
    }

    /// Construct a pure inline mock callee target (eliminates even the static `call_sw`).
    pub fn with_inline_mock(
        callee_name: &str,
        callee_hash: CalleeHash,
        inline_mock: InlineMockExpr,
    ) -> Result<Self, EffectError> {
        validate_ascii_ident(callee_name, "callee name")?;
        Ok(Self {
            callee_name: callee_name.to_string(),
            callee_hash,
            purity: CalleeEffectPurity::Pure,
            inline_mock: Some(inline_mock),
        })
    }

    pub fn callee_name(&self) -> &str {
        &self.callee_name
    }

    pub const fn callee_hash(&self) -> CalleeHash {
        self.callee_hash
    }

    pub fn purity(&self) -> &CalleeEffectPurity {
        &self.purity
    }

    pub const fn inline_mock(&self) -> Option<InlineMockExpr> {
        self.inline_mock
    }
}

/// Static handler mapping every operation of one effect to a content-addressed callee.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HandlerBinding {
    effect: EffectIdent,
    op_impls: BTreeMap<String, CalleeTarget>,
}

impl HandlerBinding {
    pub fn new(
        effect: EffectIdent,
        op_impls: BTreeMap<String, CalleeTarget>,
    ) -> Result<Self, EffectError> {
        if op_impls.is_empty() {
            return Err(EffectError::new(
                E_EFF_HANDLER_INCOMPLETE,
                format!("handler for effect `{effect}` must bind at least one operation"),
            ));
        }
        if op_impls.len() > MAX_EFFECT_OPS_PER_DECL {
            return Err(EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                format!("handler for effect `{effect}` exceeds op limit {MAX_EFFECT_OPS_PER_DECL}"),
            ));
        }
        for op_name in op_impls.keys() {
            validate_ascii_ident(op_name, "handler op name")?;
        }
        Ok(Self { effect, op_impls })
    }

    pub fn effect(&self) -> &EffectIdent {
        &self.effect
    }

    pub fn op_impls(&self) -> &BTreeMap<String, CalleeTarget> {
        &self.op_impls
    }
}

/// Collection of unique `with { ... }` handler bindings keyed by `EffectIdent`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct HandlerSet {
    bindings: BTreeMap<EffectIdent, HandlerBinding>,
}

impl HandlerSet {
    pub fn new() -> Self {
        Self {
            bindings: BTreeMap::new(),
        }
    }

    pub fn insert(&mut self, binding: HandlerBinding) -> Result<(), EffectError> {
        if self.bindings.len() >= MAX_EFFECT_DECLS {
            return Err(EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                format!("handler set exceeds maximum {MAX_EFFECT_DECLS} bindings"),
            ));
        }
        let key = binding.effect.clone();
        if self.bindings.contains_key(&key) {
            return Err(EffectError::new(
                E_EFF_HANDLER_DUPLICATE,
                format!("duplicate handler binding for effect `{key}`"),
            ));
        }
        let _ = self.bindings.insert(key, binding);
        Ok(())
    }

    pub fn get(&self, effect: &EffectIdent) -> Option<&HandlerBinding> {
        self.bindings.get(effect)
    }

    pub fn bindings(&self) -> &BTreeMap<EffectIdent, HandlerBinding> {
        &self.bindings
    }
}

// ============================================================================
// First-Order Effectful Function AST
// ============================================================================

/// First-order binary scalar operators supported in effectful functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum EffectBinOp {
    Add,
    Sub,
    Mul,
    Xor,
    And,
    Or,
    CmpEq,
    CmpNe,
    CmpUlt,
    CmpUle,
}

impl EffectBinOp {
    const fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
            Self::Xor => 4,
            Self::And => 5,
            Self::Or => 6,
            Self::CmpEq => 7,
            Self::CmpNe => 8,
            Self::CmpUlt => 9,
            Self::CmpUle => 10,
        }
    }

    const fn store_world_op(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Xor => "xor",
            Self::And => "and",
            Self::Or => "or",
            Self::CmpEq => "eq",
            Self::CmpNe => "ne",
            Self::CmpUlt => "ult",
            Self::CmpUle => "ule",
        }
    }

    const fn eval(self, lhs: u64, rhs: u64) -> u64 {
        match self {
            Self::Add => lhs.wrapping_add(rhs),
            Self::Sub => lhs.wrapping_sub(rhs),
            Self::Mul => lhs.wrapping_mul(rhs),
            Self::Xor => lhs ^ rhs,
            Self::And => lhs & rhs,
            Self::Or => lhs | rhs,
            Self::CmpEq => {
                if lhs == rhs {
                    1
                } else {
                    0
                }
            }
            Self::CmpNe => {
                if lhs != rhs {
                    1
                } else {
                    0
                }
            }
            Self::CmpUlt => {
                if lhs < rhs {
                    1
                } else {
                    0
                }
            }
            Self::CmpUle => {
                if lhs <= rhs {
                    1
                } else {
                    0
                }
            }
        }
    }
}

/// Scalar SSA operand (`%var` or unsigned 64-bit immediate).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum EffectOperand {
    Var(String),
    Imm(u64),
}

/// Statement AST for first-order effectful `.nssa` functions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum EffectStmt {
    Const {
        dst: String,
        imm: u64,
    },
    Let {
        dst: String,
        src: String,
    },
    BinOp {
        op: EffectBinOp,
        dst: String,
        lhs: EffectOperand,
        rhs: EffectOperand,
    },
    EffCall {
        dst: String,
        effect: EffectIdent,
        op: String,
        args: Vec<EffectOperand>,
    },
    IfNz {
        cond: EffectOperand,
        then_body: Vec<EffectStmt>,
        else_body: Vec<EffectStmt>,
    },
    ForLoop {
        iter_var: String,
        count: EffectOperand,
        body: Vec<EffectStmt>,
    },
}

/// First-order effectful function declaration with explicit `uses { ... }` capability row.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EffectfulFn {
    pub name: String,
    pub params: Vec<String>,
    pub uses: BTreeSet<EffectIdent>,
    pub body: Vec<EffectStmt>,
    pub ret_var: String,
}

// ============================================================================
// Validation Helpers
// ============================================================================

fn validate_ascii_ident(raw: &str, label: &str) -> Result<(), EffectError> {
    let bytes = raw.as_bytes();
    if bytes.is_empty() || bytes.len() > MAX_EFFECT_IDENT_LEN {
        return Err(EffectError::new(
            E_EFF_INVALID_IDENT,
            format!("{label} `{raw}` length must be in 1..={MAX_EFFECT_IDENT_LEN}"),
        ));
    }
    let Some((&first, rest)) = bytes.split_first() else {
        return Err(EffectError::new(
            E_EFF_INVALID_IDENT,
            format!("{label} must be non-empty"),
        ));
    };
    let valid_first = first.is_ascii_alphabetic() || first == b'_';
    let valid_rest = rest.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_');
    if !valid_first || !valid_rest {
        return Err(EffectError::new(
            E_EFF_INVALID_IDENT,
            format!("{label} `{raw}` contains invalid characters"),
        ));
    }
    Ok(())
}

fn validate_ssa_var(raw: &str) -> Result<String, EffectError> {
    let Some(stem) = raw.strip_prefix('%') else {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("expected `%var`, got `{raw}`"),
        ));
    };
    validate_ascii_ident(stem, "SSA variable")?;
    if stem.starts_with(RESERVED_EFFECT_VAR_PREFIX) {
        return Err(EffectError::new(
            E_EFF_INVALID_IDENT,
            format!(
                "SSA variable `{raw}` uses reserved compiler prefix `%{RESERVED_EFFECT_VAR_PREFIX}`"
            ),
        ));
    }
    Ok(raw.to_string())
}

fn decode_lower_hex_nibble(b: u8) -> Result<u8, EffectError> {
    match b {
        b'0'..=b'9' => Ok(b.saturating_sub(b'0')),
        b'a'..=b'f' => Ok(b.saturating_sub(b'a').saturating_add(10)),
        _ => Err(EffectError::new(
            E_EFF_INVALID_HASH,
            format!("invalid lowercase hex byte `0x{b:02x}`"),
        )),
    }
}

fn parse_u64_lit(raw: &str, line_no: usize) -> Result<u64, EffectError> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).map_err(|_| {
            EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: invalid hex literal `{trimmed}`"),
            )
        })
    } else {
        trimmed.parse::<u64>().map_err(|_| {
            EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: invalid u64 literal `{trimmed}`"),
            )
        })
    }
}

fn parse_operand(raw: &str, line_no: usize) -> Result<EffectOperand, EffectError> {
    let trimmed = raw.trim();
    if trimmed.starts_with('%') {
        let var = validate_ssa_var(trimmed)?;
        Ok(EffectOperand::Var(var))
    } else {
        let imm = parse_u64_lit(trimmed, line_no)?;
        Ok(EffectOperand::Imm(imm))
    }
}

fn collect_non_empty_lines(src: &str) -> Result<Vec<(usize, String)>, EffectError> {
    if src.len() > MAX_EFFECT_SOURCE_BYTES {
        return Err(EffectError::new(
            E_EFF_MONOMORPH_OVERFLOW,
            format!(
                "source size {} exceeds maximum {MAX_EFFECT_SOURCE_BYTES}",
                src.len()
            ),
        ));
    }
    let mut lines = Vec::new();
    for (idx, raw) in src.lines().enumerate() {
        let stripped = raw.split("//").next().map_or(raw, |s| s).trim();
        if !stripped.is_empty() {
            lines.push((idx.saturating_add(1), stripped.to_string()));
        }
    }
    Ok(lines)
}

// ============================================================================
// Surface Parser (`effect`, `fn ... uses { ... }`, `with { ... }`)
// ============================================================================

struct LineCursor {
    lines: Vec<(usize, String)>,
    pos: usize,
    stmt_count: usize,
    nesting: usize,
}

impl LineCursor {
    fn new(src: &str) -> Result<Self, EffectError> {
        let lines = collect_non_empty_lines(src)?;
        Ok(Self {
            lines,
            pos: 0,
            stmt_count: 0,
            nesting: 0,
        })
    }

    fn peek(&self) -> Option<(usize, &str)> {
        self.lines.get(self.pos).map(|(n, s)| (*n, s.as_str()))
    }

    fn next_line(&mut self) -> Option<(usize, String)> {
        let item = self.lines.get(self.pos).cloned()?;
        self.pos = self.pos.saturating_add(1);
        Some(item)
    }

    fn bump_stmt(&mut self, line_no: usize) -> Result<(), EffectError> {
        self.stmt_count = self.stmt_count.saturating_add(1);
        if self.stmt_count > MAX_EFFECT_STMTS {
            return Err(EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                format!("line {line_no}: statement count exceeds maximum {MAX_EFFECT_STMTS}"),
            ));
        }
        Ok(())
    }

    fn ensure_exhausted(&self) -> Result<(), EffectError> {
        if let Some((line_no, rest)) = self.peek() {
            return Err(EffectError::new(
                E_EFF_TRAILING_SOURCE,
                format!("line {line_no}: unexpected trailing source `{rest}`"),
            ));
        }
        Ok(())
    }
}

/// Parse one or more `effect <Name> { <op>(...) -> i64 ... }` declarations with whole-input exhaustion.
pub fn parse_effect_decls(src: &str) -> Result<EffectRegistry, EffectError> {
    let mut cur = LineCursor::new(src)?;
    let mut reg = EffectRegistry::new();
    while let Some((_, line)) = cur.peek() {
        if !line.starts_with("effect ") {
            break;
        }
        let decl = parse_single_effect_decl(&mut cur)?;
        reg.register(decl)?;
    }
    cur.ensure_exhausted()?;
    Ok(reg)
}

/// Parse an effectful module (`effect ...` declarations followed by one `fn ...`) with whole-input exhaustion.
pub fn parse_effect_module(src: &str) -> Result<(EffectRegistry, EffectfulFn), EffectError> {
    let mut cur = LineCursor::new(src)?;
    let mut reg = EffectRegistry::new();
    while let Some((_, line)) = cur.peek() {
        if !line.starts_with("effect ") {
            break;
        }
        let decl = parse_single_effect_decl(&mut cur)?;
        reg.register(decl)?;
    }
    let fn_def = parse_fn_from_cursor(&mut cur)?;
    cur.ensure_exhausted()?;
    Ok((reg, fn_def))
}

/// Parse a standalone `fn <name>(...) [uses { ... }] -> i64 { ... }` with whole-input exhaustion.
pub fn parse_effectful_fn(src: &str) -> Result<EffectfulFn, EffectError> {
    let mut cur = LineCursor::new(src)?;
    let fn_def = parse_fn_from_cursor(&mut cur)?;
    cur.ensure_exhausted()?;
    Ok(fn_def)
}

/// Parse a standalone `with { <Eff> { <op> = @<callee>#<64-hex> [uses { ... }] } }` handler block.
pub fn parse_handler_set(src: &str) -> Result<HandlerSet, EffectError> {
    let mut cur = LineCursor::new(src)?;
    let Some((line_no, header)) = cur.next_line() else {
        return Err(EffectError::new(E_EFF_PARSE, "empty `with` handler block"));
    };
    let rest = header.strip_prefix("with").ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `with {{`, got `{header}`"),
        )
    })?;
    if rest.trim() != "{" {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `with {{`, got `{header}`"),
        ));
    }
    let mut set = HandlerSet::new();
    while let Some((sub_line, line)) = cur.next_line() {
        if line == "}" {
            cur.ensure_exhausted()?;
            return Ok(set);
        }
        let binding = parse_single_handler_binding(&mut cur, sub_line, &line)?;
        set.insert(binding)?;
    }
    Err(EffectError::new(
        E_EFF_PARSE,
        "unexpected EOF before closing `}` of `with` block",
    ))
}

fn parse_single_effect_decl(cur: &mut LineCursor) -> Result<EffectDecl, EffectError> {
    let Some((line_no, header)) = cur.next_line() else {
        return Err(EffectError::new(E_EFF_PARSE, "expected `effect` header"));
    };
    let rest = header.strip_prefix("effect ").ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `effect <Name> {{`"),
        )
    })?;
    let name_raw = rest.strip_suffix('{').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: effect header must end with `{{`"),
        )
    })?;
    let ident = EffectIdent::parse(name_raw.trim())?;
    let mut ops = Vec::new();
    while let Some((op_line, line)) = cur.next_line() {
        if line == "}" {
            return EffectDecl::new(ident, ops);
        }
        let sig = parse_effect_op_sig(&line, op_line)?;
        ops.push(sig);
    }
    Err(EffectError::new(
        E_EFF_PARSE,
        format!("line {line_no}: unclosed effect `{ident}` block"),
    ))
}

fn parse_effect_op_sig(line: &str, line_no: usize) -> Result<EffectOpSig, EffectError> {
    let (lhs, ret_raw) = line.split_once("->").ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: effect op must declare `-> i64`"),
        )
    })?;
    if ret_raw.trim() != "i64" && ret_raw.trim() != "u64" {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: first-order effect op must return `i64` or `u64`"),
        ));
    }
    let lhs = lhs.trim();
    let open = lhs.find('(').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: missing `(` in op signature `{lhs}`"),
        )
    })?;
    let close = lhs.rfind(')').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: missing `)` in op signature `{lhs}`"),
        )
    })?;
    if close < open || !lhs[close.saturating_add(1)..].trim().is_empty() {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: malformed op signature `{lhs}`"),
        ));
    }
    let op_name = lhs[..open].trim();
    let params_raw = lhs[open.saturating_add(1)..close].trim();
    let arity = parse_op_sig_arity(params_raw, line_no)?;
    EffectOpSig::new(op_name, arity)
}

fn parse_op_sig_arity(params_raw: &str, line_no: usize) -> Result<u8, EffectError> {
    if params_raw.is_empty() {
        return Ok(0);
    }
    if let Ok(explicit_count) = params_raw.parse::<u8>() {
        return Ok(explicit_count);
    }
    let mut count: u8 = 0;
    for part in params_raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: empty parameter in effect op signature"),
            ));
        }
        let ty = match trimmed.split_once(':') {
            Some((name_part, ty_part)) => {
                let _ = validate_ssa_var(name_part.trim())?;
                ty_part.trim()
            }
            None => trimmed,
        };
        if ty != "i64" && ty != "u64" {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: first-order effect op parameter must be scalar `i64`/`u64`, got `{ty}`"),
            ));
        }
        count = count.checked_add(1).ok_or_else(|| {
            EffectError::new(
                E_EFF_ARITY_MISMATCH,
                format!("line {line_no}: effect op arity overflow"),
            )
        })?;
    }
    Ok(count)
}

fn parse_single_handler_binding(
    cur: &mut LineCursor,
    header_line: usize,
    header: &str,
) -> Result<HandlerBinding, EffectError> {
    let eff_raw = header.strip_suffix('{').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {header_line}: expected `<Effect> {{`, got `{header}`"),
        )
    })?;
    let effect = EffectIdent::parse(eff_raw.trim())?;
    let mut op_impls = BTreeMap::new();
    while let Some((line_no, line)) = cur.next_line() {
        if line == "}" {
            return HandlerBinding::new(effect, op_impls);
        }
        let (op_raw, rhs_raw) = line.split_once('=').ok_or_else(|| {
            EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: expected `<op> = @<callee>#<64-hex>`"),
            )
        })?;
        let op_name = op_raw.trim().to_string();
        validate_ascii_ident(&op_name, "handler op name")?;
        if op_impls.contains_key(&op_name) {
            return Err(EffectError::new(
                E_EFF_HANDLER_DUPLICATE,
                format!("line {line_no}: duplicate handler binding for `{effect}.{op_name}`"),
            ));
        }
        let target = parse_callee_target(rhs_raw.trim(), line_no)?;
        let _ = op_impls.insert(op_name, target);
    }
    Err(EffectError::new(
        E_EFF_PARSE,
        format!("line {header_line}: unclosed handler binding for `{effect}`"),
    ))
}

fn split_callee_uses_clause(raw: &str) -> (&str, Option<&str>) {
    let bytes = raw.as_bytes();
    let mut idx = 0;
    while idx < bytes.len() {
        if bytes[idx].is_ascii_whitespace() {
            let ws_start = idx;
            while idx < bytes.len() && bytes[idx].is_ascii_whitespace() {
                idx = idx.saturating_add(1);
            }
            if let Some(after_kw) = raw[idx..].strip_prefix("uses") {
                let boundary_ok = after_kw.is_empty()
                    || after_kw
                        .as_bytes()
                        .first()
                        .is_some_and(|b| b.is_ascii_whitespace() || *b == b'{');
                if boundary_ok {
                    return (raw[..ws_start].trim(), Some(after_kw.trim()));
                }
            }
        } else {
            idx = idx.saturating_add(1);
        }
    }
    (raw.trim(), None)
}

fn parse_callee_target(raw: &str, line_no: usize) -> Result<CalleeTarget, EffectError> {
    let (target_part, purity) = match split_callee_uses_clause(raw) {
        (lhs, Some(uses_tail)) => {
            let deps = parse_uses_braces(uses_tail, line_no)?;
            if deps.is_empty() {
                (lhs, CalleeEffectPurity::Pure)
            } else {
                (lhs, CalleeEffectPurity::UsesEffects(deps))
            }
        }
        (lhs, None) => (lhs, CalleeEffectPurity::Pure),
    };
    let after_at = target_part.strip_prefix('@').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: callee target `{target_part}` must start with `@`"),
        )
    })?;
    let (callee_name, hash_hex) = after_at.split_once('#').ok_or_else(|| {
        EffectError::new(
            E_EFF_INVALID_HASH,
            format!("line {line_no}: callee target `{target_part}` missing `#<64-hex>`"),
        )
    })?;
    let callee_hash = CalleeHash::parse_hex(hash_hex.trim())?;
    CalleeTarget::new(callee_name.trim(), callee_hash, purity)
}

fn parse_uses_braces(raw: &str, line_no: usize) -> Result<BTreeSet<EffectIdent>, EffectError> {
    let inner = raw
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .ok_or_else(|| {
            EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: expected `{{ Eff1, Eff2 }}`, got `{raw}`"),
            )
        })?
        .trim();
    let mut out = BTreeSet::new();
    if inner.is_empty() {
        return Ok(out);
    }
    for part in inner.split(',') {
        let ident = EffectIdent::parse(part.trim())?;
        if !out.insert(ident.clone()) {
            return Err(EffectError::new(
                E_EFF_HANDLER_DUPLICATE,
                format!("line {line_no}: duplicate effect `{ident}` in `uses` clause"),
            ));
        }
    }
    Ok(out)
}

fn parse_fn_from_cursor(cur: &mut LineCursor) -> Result<EffectfulFn, EffectError> {
    let Some((line_no, header)) = cur.next_line() else {
        return Err(EffectError::new(
            E_EFF_PARSE,
            "empty effectful function source",
        ));
    };
    let (name, params, uses) = parse_fn_header(&header, line_no)?;
    let (body, ret_opt, close) = parse_stmt_block(cur, BlockMode::TopLevel)?;
    if !matches!(close, BlockClose::Brace) {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: malformed top-level block closing"),
        ));
    }
    let ret_var = ret_opt.ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("fn `{name}` missing terminal `ret %var`"),
        )
    })?;
    Ok(EffectfulFn {
        name,
        params,
        uses,
        body,
        ret_var,
    })
}

fn parse_fn_header(
    header: &str,
    line_no: usize,
) -> Result<(String, Vec<String>, BTreeSet<EffectIdent>), EffectError> {
    let rest = header.strip_prefix("fn ").ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `fn <name>(...) [uses {{ ... }}] -> i64 {{`"),
        )
    })?;
    let open = rest.find('(').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: missing `(` in fn header"),
        )
    })?;
    let close = rest.find(')').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: missing `)` in fn header"),
        )
    })?;
    if close < open {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: malformed parameter list"),
        ));
    }
    let fn_name = rest[..open].trim().to_string();
    validate_ascii_ident(&fn_name, "function name")?;
    let params = parse_fn_params(rest[open.saturating_add(1)..close].trim(), line_no)?;
    let after_paren = rest[close.saturating_add(1)..].trim();
    let before_brace = after_paren.strip_suffix('{').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: fn header must end with `{{`"),
        )
    })?;
    let (uses_part, ret_ty) = before_brace.split_once("->").ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: fn header missing `-> i64`"),
        )
    })?;
    let ret_ty = ret_ty.trim();
    if ret_ty != "i64" && ret_ty != "u64" {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: fn must return `i64` or `u64`, got `{ret_ty}`"),
        ));
    }
    let uses_trimmed = uses_part.trim();
    let uses = if uses_trimmed.is_empty() {
        BTreeSet::new()
    } else {
        let braces = uses_trimmed.strip_prefix("uses").ok_or_else(|| {
            EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: expected `uses {{ ... }}`, got `{uses_trimmed}`"),
            )
        })?;
        let boundary_ok = braces
            .as_bytes()
            .first()
            .is_some_and(|b| b.is_ascii_whitespace() || *b == b'{');
        if !boundary_ok {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: expected `uses {{ ... }}`, got `{uses_trimmed}`"),
            ));
        }
        parse_uses_braces(braces.trim(), line_no)?
    };
    Ok((fn_name, params, uses))
}

fn parse_fn_params(params_raw: &str, line_no: usize) -> Result<Vec<String>, EffectError> {
    if params_raw.is_empty() {
        return Ok(Vec::new());
    }
    let mut params = Vec::new();
    let mut seen = BTreeSet::new();
    for raw_param in params_raw.split(',') {
        let (var_raw, ty_raw) = raw_param.split_once(':').ok_or_else(|| {
            EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: expected `%param: i64`, got `{raw_param}`"),
            )
        })?;
        let ty = ty_raw.trim();
        if ty != "i64" && ty != "u64" {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: parameter type must be `i64` or `u64`, got `{ty}`"),
            ));
        }
        let var = validate_ssa_var(var_raw.trim())?;
        if !seen.insert(var.clone()) {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: duplicate parameter `{var}`"),
            ));
        }
        params.push(var);
    }
    if params.len() > usize::from(MAX_EFFECT_OP_ARITY) {
        return Err(EffectError::new(
            E_EFF_ARITY_MISMATCH,
            format!(
                "line {line_no}: fn has {} params, exceeding System V scalar cap {MAX_EFFECT_OP_ARITY}",
                params.len()
            ),
        ));
    }
    Ok(params)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BlockMode {
    TopLevel,
    IfThen,
    ClosedOnly,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BlockClose {
    Brace,
    ElseBrace,
}

fn parse_stmt_block(
    cur: &mut LineCursor,
    mode: BlockMode,
) -> Result<(Vec<EffectStmt>, Option<String>, BlockClose), EffectError> {
    let mut stmts = Vec::new();
    let mut ret_var: Option<String> = None;
    while let Some((line_no, line)) = cur.next_line() {
        if line == "}" {
            return Ok((stmts, ret_var, BlockClose::Brace));
        }
        if matches!(mode, BlockMode::IfThen) && line == "} else {" {
            return Ok((stmts, ret_var, BlockClose::ElseBrace));
        }
        if ret_var.is_some() {
            return Err(EffectError::new(
                E_EFF_DEAD_AFTER_RET,
                format!("line {line_no}: unreachable statement `{line}` after `ret`"),
            ));
        }
        if let Some(arg) = line.strip_prefix("ret ") {
            if !matches!(mode, BlockMode::TopLevel) {
                return Err(EffectError::new(
                    E_EFF_PARSE,
                    format!("line {line_no}: `ret` is only permitted at function top level"),
                ));
            }
            let var = validate_ssa_var(arg.trim())?;
            ret_var = Some(var);
            continue;
        }
        if line == "ret" {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: `ret` requires a `%var` operand"),
            ));
        }
        let stmt = parse_single_stmt(cur, &line, line_no)?;
        stmts.push(stmt);
    }
    Err(EffectError::new(
        E_EFF_PARSE,
        "unexpected EOF before closing `}`",
    ))
}

fn parse_single_stmt(
    cur: &mut LineCursor,
    line: &str,
    line_no: usize,
) -> Result<EffectStmt, EffectError> {
    cur.bump_stmt(line_no)?;
    if let Some(rest) = line
        .strip_prefix("if_nz ")
        .or_else(|| line.strip_prefix("if "))
    {
        return parse_if_stmt(cur, rest, line_no);
    }
    if let Some(rest) = line.strip_prefix("for ") {
        return parse_for_stmt(cur, rest, line_no);
    }
    let assign_line = line.strip_prefix("let ").unwrap_or(line);
    let (lhs_raw, rhs_raw) = assign_line.split_once('=').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: unrecognized statement `{line}`"),
        )
    })?;
    let dst = validate_ssa_var(lhs_raw.trim())?;
    parse_rhs_stmt(dst, rhs_raw.trim(), line_no)
}

fn parse_if_stmt(
    cur: &mut LineCursor,
    rest: &str,
    line_no: usize,
) -> Result<EffectStmt, EffectError> {
    if cur.nesting >= MAX_EFFECT_NESTING_DEPTH {
        return Err(EffectError::new(
            E_EFF_MONOMORPH_OVERFLOW,
            format!("line {line_no}: nesting depth exceeds maximum {MAX_EFFECT_NESTING_DEPTH}"),
        ));
    }
    let cond_raw = rest.strip_suffix('{').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: `if_nz` header must end with `{{`"),
        )
    })?;
    let cond = parse_operand(cond_raw, line_no)?;
    cur.nesting = cur.nesting.saturating_add(1);
    let then_res = parse_stmt_block(cur, BlockMode::IfThen);
    let (then_body, _, close) = match then_res {
        Ok(v) => v,
        Err(e) => {
            cur.nesting = cur.nesting.saturating_sub(1);
            return Err(e);
        }
    };
    let else_body = match close {
        BlockClose::Brace => Vec::new(),
        BlockClose::ElseBrace => match parse_stmt_block(cur, BlockMode::ClosedOnly) {
            Ok((stmts, _, _)) => stmts,
            Err(e) => {
                cur.nesting = cur.nesting.saturating_sub(1);
                return Err(e);
            }
        },
    };
    cur.nesting = cur.nesting.saturating_sub(1);
    Ok(EffectStmt::IfNz {
        cond,
        then_body,
        else_body,
    })
}

fn parse_for_stmt(
    cur: &mut LineCursor,
    rest: &str,
    line_no: usize,
) -> Result<EffectStmt, EffectError> {
    if cur.nesting >= MAX_EFFECT_NESTING_DEPTH {
        return Err(EffectError::new(
            E_EFF_MONOMORPH_OVERFLOW,
            format!("line {line_no}: nesting depth exceeds maximum {MAX_EFFECT_NESTING_DEPTH}"),
        ));
    }
    let header = rest.strip_suffix('{').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: `for` header must end with `{{`"),
        )
    })?;
    let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `for %i in 0..<count> {{`"),
        )
    })?;
    let iter_var = validate_ssa_var(iter_raw.trim())?;
    let count_raw = range_raw.trim().strip_prefix("0..").ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: `for` range must start with `0..`"),
        )
    })?;
    let count = parse_operand(count_raw, line_no)?;
    cur.nesting = cur.nesting.saturating_add(1);
    let body_res = parse_stmt_block(cur, BlockMode::ClosedOnly);
    cur.nesting = cur.nesting.saturating_sub(1);
    let (body, _, _) = body_res?;
    Ok(EffectStmt::ForLoop {
        iter_var,
        count,
        body,
    })
}

fn parse_rhs_stmt(dst: String, rhs: &str, line_no: usize) -> Result<EffectStmt, EffectError> {
    if let Some(rest) = rhs.strip_prefix("eff ") {
        return parse_eff_call(dst, rest.trim(), line_no);
    }
    if let Some(imm_raw) = rhs.strip_prefix("const ") {
        let imm = parse_u64_lit(imm_raw, line_no)?;
        return Ok(EffectStmt::Const { dst, imm });
    }
    if let Some(src_raw) = rhs
        .strip_prefix("let ")
        .or_else(|| rhs.strip_prefix("copy "))
    {
        let src = validate_ssa_var(src_raw.trim())?;
        return Ok(EffectStmt::Let { dst, src });
    }
    if rhs.starts_with('%') {
        let src = validate_ssa_var(rhs)?;
        return Ok(EffectStmt::Let { dst, src });
    }
    if let Some((op_raw, operands_raw)) = rhs.split_once(char::is_whitespace) {
        let op = parse_binop(op_raw.trim(), line_no)?;
        let (lhs_raw, rhs_raw) = operands_raw.split_once(',').ok_or_else(|| {
            EffectError::new(
                E_EFF_PARSE,
                format!("line {line_no}: `{op_raw}` expects two comma-separated operands"),
            )
        })?;
        let lhs = parse_operand(lhs_raw, line_no)?;
        let rhs_op = parse_operand(rhs_raw, line_no)?;
        return Ok(EffectStmt::BinOp {
            op,
            dst,
            lhs,
            rhs: rhs_op,
        });
    }
    let imm = parse_u64_lit(rhs, line_no)?;
    Ok(EffectStmt::Const { dst, imm })
}

fn parse_binop(raw: &str, line_no: usize) -> Result<EffectBinOp, EffectError> {
    let op = raw.strip_prefix("i64.").unwrap_or(raw);
    match op {
        "add" => Ok(EffectBinOp::Add),
        "sub" => Ok(EffectBinOp::Sub),
        "mul" => Ok(EffectBinOp::Mul),
        "xor" => Ok(EffectBinOp::Xor),
        "and" => Ok(EffectBinOp::And),
        "or" => Ok(EffectBinOp::Or),
        "cmp_eq" | "eq" => Ok(EffectBinOp::CmpEq),
        "cmp_ne" | "ne" => Ok(EffectBinOp::CmpNe),
        "cmp_ult" | "ult" => Ok(EffectBinOp::CmpUlt),
        "cmp_ule" | "ule" => Ok(EffectBinOp::CmpUle),
        other => Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: unsupported operator `{other}`"),
        )),
    }
}

fn parse_eff_call(dst: String, expr: &str, line_no: usize) -> Result<EffectStmt, EffectError> {
    let open = expr.find('(').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `(` in `eff {expr}`"),
        )
    })?;
    let close = expr.rfind(')').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `)` in `eff {expr}`"),
        )
    })?;
    if close < open || !expr[close.saturating_add(1)..].trim().is_empty() {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: malformed effect call `eff {expr}`"),
        ));
    }
    let callee_part = expr[..open].trim();
    let (eff_raw, op_raw) = callee_part.split_once('.').ok_or_else(|| {
        EffectError::new(
            E_EFF_PARSE,
            format!("line {line_no}: expected `<EffName>.<op>(...)`, got `{callee_part}`"),
        )
    })?;
    let effect = EffectIdent::parse(eff_raw.trim())?;
    let op = op_raw.trim().to_string();
    validate_ascii_ident(&op, "effect op name")?;
    let args_raw = expr[open.saturating_add(1)..close].trim();
    let mut args = Vec::new();
    if !args_raw.is_empty() {
        for raw_arg in args_raw.split(',') {
            args.push(parse_operand(raw_arg, line_no)?);
        }
    }
    if args.len() > usize::from(MAX_EFFECT_OP_ARITY) {
        return Err(EffectError::new(
            E_EFF_ARITY_MISMATCH,
            format!(
                "line {line_no}: effect call `{effect}.{op}` passes {} args (max {MAX_EFFECT_OP_ARITY})",
                args.len()
            ),
        ));
    }
    Ok(EffectStmt::EffCall {
        dst,
        effect,
        op,
        args,
    })
}

// ============================================================================
// Static Checking (Pure-by-Default, Arity, Completeness, Acyclicity, Bounds)
// ============================================================================

/// Validate an `EffectfulFn` against an `EffectRegistry` (pure-by-default, bounds, def-init, arity).
pub fn check_effectful_fn(
    registry: &EffectRegistry,
    fn_def: &EffectfulFn,
) -> Result<(), EffectError> {
    let EffectfulFn {
        name,
        params,
        uses,
        body,
        ret_var,
    } = fn_def;
    validate_ascii_ident(name, "function name")?;
    if params.len() > usize::from(MAX_EFFECT_OP_ARITY) {
        return Err(EffectError::new(
            E_EFF_ARITY_MISMATCH,
            format!(
                "fn `{name}` has {} params, exceeding cap {MAX_EFFECT_OP_ARITY}",
                params.len()
            ),
        ));
    }
    for eff in uses {
        if registry.get(eff).is_none() {
            return Err(EffectError::new(
                E_EFF_UNKNOWN_EFFECT,
                format!("fn `{name}` declares unknown effect `{eff}` in `uses`"),
            ));
        }
    }
    let mut defined = BTreeSet::new();
    for p in params {
        let valid = validate_ssa_var(p)?;
        if !defined.insert(valid.clone()) {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("fn `{name}` has duplicate parameter `{valid}`"),
            ));
        }
    }
    let mut ctx = CheckCtx {
        registry,
        declared_uses: uses,
        stmt_count: 0,
    };
    check_stmts(&mut ctx, body, &mut defined, 0)?;
    let ret_valid = validate_ssa_var(ret_var)?;
    if !defined.contains(&ret_valid) {
        return Err(EffectError::new(
            E_EFF_UNINIT_VAR,
            format!("fn `{name}` returns undefined variable `{ret_valid}`"),
        ));
    }
    Ok(())
}

struct CheckCtx<'a> {
    registry: &'a EffectRegistry,
    declared_uses: &'a BTreeSet<EffectIdent>,
    stmt_count: usize,
}

fn check_stmts(
    ctx: &mut CheckCtx<'_>,
    stmts: &[EffectStmt],
    defined: &mut BTreeSet<String>,
    depth: usize,
) -> Result<(), EffectError> {
    if depth > MAX_EFFECT_NESTING_DEPTH {
        return Err(EffectError::new(
            E_EFF_MONOMORPH_OVERFLOW,
            format!("control-flow nesting depth exceeds maximum {MAX_EFFECT_NESTING_DEPTH}"),
        ));
    }
    for stmt in stmts {
        ctx.stmt_count = ctx.stmt_count.saturating_add(1);
        if ctx.stmt_count > MAX_EFFECT_STMTS {
            return Err(EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                format!("statement count exceeds maximum {MAX_EFFECT_STMTS}"),
            ));
        }
        check_single_stmt(ctx, stmt, defined, depth)?;
    }
    Ok(())
}

fn check_single_stmt(
    ctx: &mut CheckCtx<'_>,
    stmt: &EffectStmt,
    defined: &mut BTreeSet<String>,
    depth: usize,
) -> Result<(), EffectError> {
    match stmt {
        EffectStmt::Const { dst, imm: _ } => {
            let _ = defined.insert(validate_ssa_var(dst)?);
            Ok(())
        }
        EffectStmt::Let { dst, src } => {
            check_var_defined(src, defined)?;
            let _ = defined.insert(validate_ssa_var(dst)?);
            Ok(())
        }
        EffectStmt::BinOp {
            op: _,
            dst,
            lhs,
            rhs,
        } => {
            check_operand_defined(lhs, defined)?;
            check_operand_defined(rhs, defined)?;
            let _ = defined.insert(validate_ssa_var(dst)?);
            Ok(())
        }
        EffectStmt::EffCall {
            dst,
            effect,
            op,
            args,
        } => {
            check_eff_call(ctx.registry, ctx.declared_uses, effect, op, args, defined)?;
            let _ = defined.insert(validate_ssa_var(dst)?);
            Ok(())
        }
        EffectStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => check_if_stmt(ctx, cond, then_body, else_body, defined, depth),
        EffectStmt::ForLoop {
            iter_var,
            count,
            body,
        } => check_for_stmt(ctx, iter_var, count, body, defined, depth),
    }
}

fn check_eff_call(
    registry: &EffectRegistry,
    declared_uses: &BTreeSet<EffectIdent>,
    effect: &EffectIdent,
    op: &str,
    args: &[EffectOperand],
    defined: &BTreeSet<String>,
) -> Result<(), EffectError> {
    if declared_uses.is_empty() {
        return Err(EffectError::new(
            E_EFF_PURE_BY_DEFAULT,
            format!("pure function (empty `uses`) cannot invoke `eff {effect}.{op}`"),
        ));
    }
    if !declared_uses.contains(effect) {
        return Err(EffectError::new(
            E_EFF_UNDECLARED_EFFECT,
            format!("effect `{effect}` invoked by `{effect}.{op}` is missing from `uses`"),
        ));
    }
    let decl = registry.get(effect).ok_or_else(|| {
        EffectError::new(
            E_EFF_UNKNOWN_EFFECT,
            format!("effect `{effect}` is not registered"),
        )
    })?;
    let sig = decl.op_sig(op).ok_or_else(|| {
        EffectError::new(
            E_EFF_UNKNOWN_OP,
            format!("operation `{op}` is not declared in effect `{effect}`"),
        )
    })?;
    if args.len() != usize::from(sig.param_count) {
        return Err(EffectError::new(
            E_EFF_ARITY_MISMATCH,
            format!(
                "`{effect}.{op}` expects {} args, got {}",
                sig.param_count,
                args.len()
            ),
        ));
    }
    for arg in args {
        check_operand_defined(arg, defined)?;
    }
    Ok(())
}

fn check_if_stmt(
    ctx: &mut CheckCtx<'_>,
    cond: &EffectOperand,
    then_body: &[EffectStmt],
    else_body: &[EffectStmt],
    defined: &mut BTreeSet<String>,
    depth: usize,
) -> Result<(), EffectError> {
    check_operand_defined(cond, defined)?;
    let mut then_def = defined.clone();
    check_stmts(ctx, then_body, &mut then_def, depth.saturating_add(1))?;
    if else_body.is_empty() {
        return Ok(());
    }
    let mut else_def = defined.clone();
    check_stmts(ctx, else_body, &mut else_def, depth.saturating_add(1))?;
    *defined = then_def.intersection(&else_def).cloned().collect();
    Ok(())
}

fn check_for_stmt(
    ctx: &mut CheckCtx<'_>,
    iter_var: &str,
    count: &EffectOperand,
    body: &[EffectStmt],
    defined: &BTreeSet<String>,
    depth: usize,
) -> Result<(), EffectError> {
    check_operand_defined(count, defined)?;
    let iter_valid = validate_ssa_var(iter_var)?;
    if defined.contains(&iter_valid) {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("`for` iterator `{iter_valid}` must not shadow an outer variable"),
        ));
    }
    if let EffectOperand::Var(count_var) = count {
        if count_var == &iter_valid {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("`for` iterator `{iter_valid}` must differ from count variable"),
            ));
        }
        if stmts_write_var(body, count_var) {
            return Err(EffectError::new(
                E_EFF_PARSE,
                format!("`for` body must not overwrite count variable `{count_var}`"),
            ));
        }
    }
    if stmts_write_var(body, &iter_valid) {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("`for` body must not overwrite iterator `{iter_valid}`"),
        ));
    }
    let mut body_def = defined.clone();
    let _ = body_def.insert(iter_valid);
    check_stmts(ctx, body, &mut body_def, depth.saturating_add(1))
}

fn stmts_write_var(stmts: &[EffectStmt], target: &str) -> bool {
    for stmt in stmts {
        let writes = match stmt {
            EffectStmt::Const { dst, imm: _ }
            | EffectStmt::Let { dst, src: _ }
            | EffectStmt::BinOp {
                op: _,
                dst,
                lhs: _,
                rhs: _,
            }
            | EffectStmt::EffCall {
                dst,
                effect: _,
                op: _,
                args: _,
            } => dst == target,
            EffectStmt::IfNz {
                cond: _,
                then_body,
                else_body,
            } => stmts_write_var(then_body, target) || stmts_write_var(else_body, target),
            EffectStmt::ForLoop {
                iter_var,
                count: _,
                body,
            } => iter_var == target || stmts_write_var(body, target),
        };
        if writes {
            return true;
        }
    }
    false
}

fn check_var_defined(var: &str, defined: &BTreeSet<String>) -> Result<(), EffectError> {
    let valid = validate_ssa_var(var)?;
    if !defined.contains(&valid) {
        return Err(EffectError::new(
            E_EFF_UNINIT_VAR,
            format!("use of undefined variable `{valid}`"),
        ));
    }
    Ok(())
}

fn check_operand_defined(
    operand: &EffectOperand,
    defined: &BTreeSet<String>,
) -> Result<(), EffectError> {
    match operand {
        EffectOperand::Var(v) => check_var_defined(v, defined),
        EffectOperand::Imm(_) => Ok(()),
    }
}

/// Validate handler completeness, exactness, acyclicity, and transitive coverage for `fn_def`.
///
/// Returns the closed transitive set of handled `EffectIdent`s required by `fn_def`.
pub fn check_handlers_for_fn(
    registry: &EffectRegistry,
    fn_def: &EffectfulFn,
    handlers: &HandlerSet,
) -> Result<BTreeSet<EffectIdent>, EffectError> {
    for (eff, binding) in handlers.bindings() {
        check_single_handler_binding(registry, eff, binding)?;
    }
    check_handler_graph_acyclic(handlers)?;
    let mut closure = BTreeSet::new();
    let mut queue: Vec<EffectIdent> = fn_def.uses.iter().cloned().collect();
    while let Some(eff) = queue.pop() {
        if !closure.insert(eff.clone()) {
            continue;
        }
        let binding = handlers.get(&eff).ok_or_else(|| {
            EffectError::new(
                E_EFF_UNHANDLED_EFFECT,
                format!(
                    "effect `{eff}` required by `{}` has no handler binding",
                    fn_def.name
                ),
            )
        })?;
        for target in binding.op_impls.values() {
            if let CalleeEffectPurity::UsesEffects(deps) = &target.purity {
                for dep in deps {
                    if !closure.contains(dep) {
                        queue.push(dep.clone());
                    }
                }
            }
        }
    }
    Ok(closure)
}

fn check_single_handler_binding(
    registry: &EffectRegistry,
    eff: &EffectIdent,
    binding: &HandlerBinding,
) -> Result<(), EffectError> {
    let HandlerBinding { effect, op_impls } = binding;
    if effect != eff {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!("handler key `{eff}` mismatches binding effect `{effect}`"),
        ));
    }
    let decl = registry.get(eff).ok_or_else(|| {
        EffectError::new(
            E_EFF_UNKNOWN_EFFECT,
            format!("handler binds unregistered effect `{eff}`"),
        )
    })?;
    let declared_ops: BTreeSet<&str> = decl.ops.iter().map(|o| o.name.as_str()).collect();
    for (op_name, target) in op_impls {
        if !declared_ops.contains(op_name.as_str()) {
            return Err(EffectError::new(
                E_EFF_HANDLER_EXTRA_OP,
                format!("handler for `{eff}` binds undeclared operation `{op_name}`"),
            ));
        }
        if let Some(mock) = target.inline_mock {
            let sig = decl.op_sig(op_name).ok_or_else(|| {
                EffectError::new(
                    E_EFF_UNKNOWN_OP,
                    format!("missing sig for `{eff}.{op_name}`"),
                )
            })?;
            check_inline_mock_arity(eff, op_name, sig.param_count, mock)?;
        }
        if let CalleeEffectPurity::UsesEffects(deps) = &target.purity {
            for dep in deps {
                if registry.get(dep).is_none() {
                    return Err(EffectError::new(
                        E_EFF_UNKNOWN_EFFECT,
                        format!("handler `{eff}.{op_name}` depends on unknown effect `{dep}`"),
                    ));
                }
            }
        }
    }
    for op in &decl.ops {
        if !op_impls.contains_key(&op.name) {
            return Err(EffectError::new(
                E_EFF_HANDLER_INCOMPLETE,
                format!(
                    "handler for `{eff}` is missing binding for operation `{}`",
                    op.name
                ),
            ));
        }
    }
    Ok(())
}

fn check_inline_mock_arity(
    eff: &EffectIdent,
    op_name: &str,
    param_count: u8,
    mock: InlineMockExpr,
) -> Result<(), EffectError> {
    let needed = match mock {
        InlineMockExpr::Const(_) => None,
        InlineMockExpr::Arg(idx)
        | InlineMockExpr::AddConst { arg: idx, imm: _ }
        | InlineMockExpr::XorConst { arg: idx, imm: _ } => Some(idx),
    };
    if let Some(idx) = needed {
        if idx >= param_count {
            return Err(EffectError::new(
                E_EFF_ARITY_MISMATCH,
                format!(
                    "inline mock for `{eff}.{op_name}` references arg index {idx} >= arity {param_count}"
                ),
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitColor {
    Gray,
    Black,
}

fn check_handler_graph_acyclic(handlers: &HandlerSet) -> Result<(), EffectError> {
    let mut colors: BTreeMap<EffectIdent, VisitColor> = BTreeMap::new();
    for eff in handlers.bindings.keys() {
        if !colors.contains_key(eff) {
            dfs_handler_cycle(handlers, eff, &mut colors)?;
        }
    }
    Ok(())
}

fn dfs_handler_cycle(
    handlers: &HandlerSet,
    node: &EffectIdent,
    colors: &mut BTreeMap<EffectIdent, VisitColor>,
) -> Result<(), EffectError> {
    let _ = colors.insert(node.clone(), VisitColor::Gray);
    if let Some(binding) = handlers.get(node) {
        for target in binding.op_impls.values() {
            if let CalleeEffectPurity::UsesEffects(deps) = &target.purity {
                for dep in deps {
                    match colors.get(dep).copied() {
                        Some(VisitColor::Gray) => {
                            return Err(EffectError::new(
                                E_EFF_HANDLER_CYCLE,
                                format!("cyclic handler dependency detected: `{node}` -> `{dep}`"),
                            ));
                        }
                        Some(VisitColor::Black) => {}
                        None => dfs_handler_cycle(handlers, dep, colors)?,
                    }
                }
            }
        }
    }
    let _ = colors.insert(node.clone(), VisitColor::Black);
    Ok(())
}

// ============================================================================
// Alpha-Normalized Canonical BLAKE3 Hashing
// ============================================================================

fn blake3_domain_32(domain: &str, data: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(data);
    *h.finalize().as_bytes()
}

fn push_len_u32(val: usize, out: &mut Vec<u8>) -> Result<(), EffectError> {
    let narrow = u32::try_from(val).map_err(|_| {
        EffectError::new(
            E_EFF_MONOMORPH_OVERFLOW,
            format!("canonical length {val} exceeds u32"),
        )
    })?;
    out.extend_from_slice(&narrow.to_le_bytes());
    Ok(())
}

fn push_str(s: &str, out: &mut Vec<u8>) -> Result<(), EffectError> {
    push_len_u32(s.len(), out)?;
    out.extend_from_slice(s.as_bytes());
    out.push(0);
    Ok(())
}

struct AlphaTable {
    map: BTreeMap<String, u32>,
    next_id: u32,
}

impl AlphaTable {
    fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            next_id: 0,
        }
    }

    fn slot(&mut self, var: &str) -> Result<u32, EffectError> {
        if let Some(&id) = self.map.get(var) {
            return Ok(id);
        }
        let id = self.next_id;
        self.next_id = self.next_id.checked_add(1).ok_or_else(|| {
            EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                "alpha-normalization slot overflow",
            )
        })?;
        let _ = self.map.insert(var.to_string(), id);
        Ok(id)
    }
}

/// Compute the alpha-normalized BLAKE3 digest of an `EffectfulFn` AST (`EFFECT_SOURCE_AST_DOMAIN`).
///
/// Surface function names and `%var` spellings are alpha-normalized so renaming variables or
/// swapping `with { ... }` handlers leaves `source_ast_blake3` bit-for-bit identical.
pub fn compute_effectful_fn_ast_blake3(fn_def: &EffectfulFn) -> Result<[u8; 32], EffectError> {
    let EffectfulFn {
        name: _,
        params,
        uses,
        body,
        ret_var,
    } = fn_def;
    let mut alpha = AlphaTable::new();
    let mut buf = Vec::new();
    push_len_u32(params.len(), &mut buf)?;
    for p in params {
        let id = alpha.slot(p)?;
        buf.extend_from_slice(&id.to_le_bytes());
    }
    push_len_u32(uses.len(), &mut buf)?;
    for eff in uses {
        push_str(eff.as_str(), &mut buf)?;
    }
    encode_stmts_alpha(body, &mut alpha, &mut buf)?;
    let ret_id = alpha.slot(ret_var)?;
    buf.extend_from_slice(&ret_id.to_le_bytes());
    Ok(blake3_domain_32(EFFECT_SOURCE_AST_DOMAIN, &buf))
}

fn encode_operand_alpha(
    op: &EffectOperand,
    alpha: &mut AlphaTable,
    out: &mut Vec<u8>,
) -> Result<(), EffectError> {
    match op {
        EffectOperand::Var(v) => {
            out.push(0x01);
            let id = alpha.slot(v)?;
            out.extend_from_slice(&id.to_le_bytes());
        }
        EffectOperand::Imm(imm) => {
            out.push(0x02);
            out.extend_from_slice(&imm.to_le_bytes());
        }
    }
    Ok(())
}

fn encode_stmts_alpha(
    stmts: &[EffectStmt],
    alpha: &mut AlphaTable,
    out: &mut Vec<u8>,
) -> Result<(), EffectError> {
    push_len_u32(stmts.len(), out)?;
    for stmt in stmts {
        encode_stmt_alpha(stmt, alpha, out)?;
    }
    Ok(())
}

fn encode_stmt_alpha(
    stmt: &EffectStmt,
    alpha: &mut AlphaTable,
    out: &mut Vec<u8>,
) -> Result<(), EffectError> {
    match stmt {
        EffectStmt::Const { dst, imm } => {
            out.push(0x10);
            out.extend_from_slice(&alpha.slot(dst)?.to_le_bytes());
            out.extend_from_slice(&imm.to_le_bytes());
        }
        EffectStmt::Let { dst, src } => {
            out.push(0x11);
            out.extend_from_slice(&alpha.slot(src)?.to_le_bytes());
            out.extend_from_slice(&alpha.slot(dst)?.to_le_bytes());
        }
        EffectStmt::BinOp { op, dst, lhs, rhs } => {
            out.push(0x12);
            out.push(op.canonical_tag());
            encode_operand_alpha(lhs, alpha, out)?;
            encode_operand_alpha(rhs, alpha, out)?;
            out.extend_from_slice(&alpha.slot(dst)?.to_le_bytes());
        }
        EffectStmt::EffCall {
            dst,
            effect,
            op,
            args,
        } => {
            out.push(0x13);
            push_str(effect.as_str(), out)?;
            push_str(op, out)?;
            push_len_u32(args.len(), out)?;
            for arg in args {
                encode_operand_alpha(arg, alpha, out)?;
            }
            out.extend_from_slice(&alpha.slot(dst)?.to_le_bytes());
        }
        EffectStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push(0x14);
            encode_operand_alpha(cond, alpha, out)?;
            encode_stmts_alpha(then_body, alpha, out)?;
            encode_stmts_alpha(else_body, alpha, out)?;
        }
        EffectStmt::ForLoop {
            iter_var,
            count,
            body,
        } => {
            out.push(0x15);
            encode_operand_alpha(count, alpha, out)?;
            out.extend_from_slice(&alpha.slot(iter_var)?.to_le_bytes());
            encode_stmts_alpha(body, alpha, out)?;
        }
    }
    Ok(())
}

// ============================================================================
// Zero-Cost Monomorphized Lowered IR & Sealed Witnesses
// ============================================================================

/// Explicit StoreWorld `call_sw` argument convention (`1..=4` System V scalar ABI).
///
/// StoreWorld `call_sw` strictly requires `1..=4` arguments (`nssa_store_world_ir.rs`).
/// Zero-argument surface effect operations lower explicitly via [`Self::UnitAbiZeroArg`]
/// (targeting a 1-arg StoreWorld callee `fn callee(%unit: i64) -> i64` with unit `0`),
/// keeping source arity (`0`) and StoreWorld ABI arity (`1`) explicitly distinguished in the IR
/// rather than silently fabricating `"0"` during text rendering.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum CallSwArgs {
    /// Explicit 1-arg StoreWorld unit-ABI adaptation for a 0-arg surface effect operation.
    UnitAbiZeroArg,
    /// Direct `1..=4` scalar arguments matching both surface arity and StoreWorld ABI arity.
    Direct(Vec<EffectOperand>),
}

impl CallSwArgs {
    fn from_effect_args(args: &[EffectOperand]) -> Result<Self, EffectError> {
        if args.is_empty() {
            return Ok(Self::UnitAbiZeroArg);
        }
        if args.len() > usize::from(MAX_EFFECT_OP_ARITY) {
            return Err(EffectError::new(
                E_EFF_ARITY_MISMATCH,
                format!(
                    "call_sw passes {} args, exceeding StoreWorld ABI cap {MAX_EFFECT_OP_ARITY}",
                    args.len()
                ),
            ));
        }
        Ok(Self::Direct(args.to_vec()))
    }

    pub fn source_arity(&self) -> usize {
        match self {
            Self::UnitAbiZeroArg => 0,
            Self::Direct(v) => v.len(),
        }
    }

    pub fn store_world_abi_arity(&self) -> usize {
        match self {
            Self::UnitAbiZeroArg => 1,
            Self::Direct(v) => v.len(),
        }
    }
}

/// Effect-free lowered statement AST: `EffCall` is unrepresentable by construction.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub enum LoweredStmt {
    Const {
        dst: String,
        imm: u64,
    },
    Copy {
        dst: String,
        src: String,
    },
    BinOp {
        op: EffectBinOp,
        dst: String,
        lhs: EffectOperand,
        rhs: EffectOperand,
    },
    CallSw {
        dst: String,
        callee_name: String,
        callee_hash: CalleeHash,
        args: CallSwArgs,
    },
    IfNz {
        cond: EffectOperand,
        then_body: Vec<LoweredStmt>,
        else_body: Vec<LoweredStmt>,
    },
    ForLoop {
        iter_var: String,
        count: EffectOperand,
        body: Vec<LoweredStmt>,
    },
}

/// Sealed output of static effect-handler monomorphization (private fields, zero `Deserialize`).
///
/// Honest boundary: `execution_admitted()` is ALWAYS `false`; execution requires downstream
/// Option B PCC certification and `.npkg` v3 admission.
///
/// Private fields prevent external forgery (`E0451`):
/// ```compile_fail,E0451
/// use std::collections::{BTreeMap, BTreeSet};
/// use noble_ssa::effect_handlers::MonomorphizedEffectProgram;
///
/// fn forge() -> MonomorphizedEffectProgram {
///     MonomorphizedEffectProgram {
///         fn_name: String::from("forged"),
///         params: Vec::new(),
///         ret_var: String::from("%r"),
///         source_ast_blake3: [0u8; 32],
///         handled_effects: BTreeSet::new(),
///         bound_ops: BTreeMap::new(),
///         bound_op_callees: BTreeMap::new(),
///         inlined_ops: BTreeSet::new(),
///         unit_abi_adapted_ops: BTreeSet::new(),
///         has_synthetic_unit_param: false,
///         lowered_body: Vec::new(),
///         rendered_nssa: String::new(),
///         lowered_nssa_blake3: [0u8; 32],
///         monomorph_blake3: [0u8; 32],
///         static_call_sw_count: 0,
///         inlined_mock_count: 0,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MonomorphizedEffectProgram {
    fn_name: String,
    params: Vec<String>,
    ret_var: String,
    source_ast_blake3: [u8; 32],
    handled_effects: BTreeSet<EffectIdent>,
    bound_ops: BTreeMap<(EffectIdent, String), CalleeHash>,
    bound_op_callees: BTreeMap<(EffectIdent, String), String>,
    inlined_ops: BTreeSet<(EffectIdent, String)>,
    unit_abi_adapted_ops: BTreeSet<(EffectIdent, String)>,
    has_synthetic_unit_param: bool,
    lowered_body: Vec<LoweredStmt>,
    rendered_nssa: String,
    lowered_nssa_blake3: [u8; 32],
    monomorph_blake3: [u8; 32],
    static_call_sw_count: usize,
    inlined_mock_count: usize,
}

impl MonomorphizedEffectProgram {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn params(&self) -> &[String] {
        &self.params
    }

    pub fn ret_var(&self) -> &str {
        &self.ret_var
    }

    pub const fn source_ast_blake3(&self) -> [u8; 32] {
        self.source_ast_blake3
    }

    pub fn source_ast_blake3_hex(&self) -> String {
        bytes_to_hex(&self.source_ast_blake3)
    }

    pub const fn lowered_nssa_blake3(&self) -> [u8; 32] {
        self.lowered_nssa_blake3
    }

    pub fn lowered_nssa_blake3_hex(&self) -> String {
        bytes_to_hex(&self.lowered_nssa_blake3)
    }

    pub const fn monomorph_blake3(&self) -> [u8; 32] {
        self.monomorph_blake3
    }

    pub fn monomorph_blake3_hex(&self) -> String {
        bytes_to_hex(&self.monomorph_blake3)
    }

    pub fn handled_effects(&self) -> &BTreeSet<EffectIdent> {
        &self.handled_effects
    }

    pub fn bound_ops(&self) -> &BTreeMap<(EffectIdent, String), CalleeHash> {
        &self.bound_ops
    }

    /// 0-arg effect operations explicitly adapted to StoreWorld's 1-arg unit-parameter ABI (`call_sw @callee#<hex>(0)`).
    pub fn unit_abi_adapted_ops(&self) -> &BTreeSet<(EffectIdent, String)> {
        &self.unit_abi_adapted_ops
    }

    /// `true` iff the 0-param surface function received the synthetic `%__eff_unit: i64` parameter for StoreWorld ABI compliance.
    pub const fn has_synthetic_unit_param(&self) -> bool {
        self.has_synthetic_unit_param
    }

    pub fn lowered_body(&self) -> &[LoweredStmt] {
        &self.lowered_body
    }

    pub fn rendered_nssa(&self) -> &str {
        &self.rendered_nssa
    }

    pub const fn static_call_sw_count(&self) -> usize {
        self.static_call_sw_count
    }

    pub const fn inlined_mock_count(&self) -> usize {
        self.inlined_mock_count
    }

    /// Honest boundary: static monomorphization never admits execution without PCC verification.
    pub const fn execution_admitted(&self) -> bool {
        false
    }
}

/// Record of a single effect operation whose bound callee hash changed across a handler swap.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SwappedOpBinding {
    pub effect: EffectIdent,
    pub op: String,
    pub left_hash: CalleeHash,
    pub right_hash: CalleeHash,
}

/// Sealed differential proof that swapping handlers preserves `source_ast_blake3` identically.
///
/// Private fields prevent external forgery (`E0451`):
/// ```compile_fail,E0451
/// use noble_ssa::effect_handlers::HandlerSwapReport;
///
/// fn forge() -> HandlerSwapReport {
///     HandlerSwapReport {
///         source_ast_blake3: [0u8; 32],
///         left_monomorph_blake3: [0u8; 32],
///         right_monomorph_blake3: [0u8; 32],
///         swapped_ops: Vec::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HandlerSwapReport {
    source_ast_blake3: [u8; 32],
    left_monomorph_blake3: [u8; 32],
    right_monomorph_blake3: [u8; 32],
    swapped_ops: Vec<SwappedOpBinding>,
}

impl HandlerSwapReport {
    pub const fn source_ast_identical(&self) -> bool {
        true
    }

    pub fn source_ast_blake3_hex(&self) -> String {
        bytes_to_hex(&self.source_ast_blake3)
    }

    pub fn left_monomorph_blake3_hex(&self) -> String {
        bytes_to_hex(&self.left_monomorph_blake3)
    }

    pub fn right_monomorph_blake3_hex(&self) -> String {
        bytes_to_hex(&self.right_monomorph_blake3)
    }

    pub fn monomorph_changed(&self) -> bool {
        self.left_monomorph_blake3 != self.right_monomorph_blake3
    }

    pub fn swapped_ops(&self) -> &[SwappedOpBinding] {
        &self.swapped_ops
    }

    pub const fn execution_admitted(&self) -> bool {
        false
    }
}

/// Compare two monomorphizations of the same source AST under different handler sets.
pub fn compare_handler_swap(
    left: &MonomorphizedEffectProgram,
    right: &MonomorphizedEffectProgram,
) -> Result<HandlerSwapReport, EffectError> {
    if left.source_ast_blake3 != right.source_ast_blake3 {
        return Err(EffectError::new(
            E_EFF_PARSE,
            format!(
                "handler swap requires identical source_ast_blake3 ({} != {})",
                left.source_ast_blake3_hex(),
                right.source_ast_blake3_hex()
            ),
        ));
    }
    let mut swapped_ops = Vec::new();
    for (key, &left_hash) in &left.bound_ops {
        if let Some(&right_hash) = right.bound_ops.get(key) {
            if left_hash != right_hash {
                swapped_ops.push(SwappedOpBinding {
                    effect: key.0.clone(),
                    op: key.1.clone(),
                    left_hash,
                    right_hash,
                });
            }
        }
    }
    Ok(HandlerSwapReport {
        source_ast_blake3: left.source_ast_blake3,
        left_monomorph_blake3: left.monomorph_blake3,
        right_monomorph_blake3: right.monomorph_blake3,
        swapped_ops,
    })
}

/// Monomorphize an `EffectfulFn` against `handlers`, eliminating 100% of runtime effect dispatch.
pub fn monomorphize_effectful_fn(
    registry: &EffectRegistry,
    fn_def: &EffectfulFn,
    handlers: &HandlerSet,
) -> Result<MonomorphizedEffectProgram, EffectError> {
    check_effectful_fn(registry, fn_def)?;
    let handled_effects = check_handlers_for_fn(registry, fn_def, handlers)?;
    let source_ast_blake3 = compute_effectful_fn_ast_blake3(fn_def)?;
    let mut counts = LowerCounts {
        total_stmts: 0,
        static_call_sw: 0,
        inlined_mocks: 0,
        inlined_ops: BTreeSet::new(),
        unit_abi_adapted_ops: BTreeSet::new(),
    };
    let lowered_body = lower_stmts(&fn_def.body, handlers, &mut counts)?;
    let has_synthetic_unit_param = fn_def.params.is_empty();
    let rendered_nssa =
        render_store_world_nssa(&fn_def.name, &fn_def.params, &lowered_body, &fn_def.ret_var);
    let lowered_nssa_blake3 =
        blake3_domain_32(EFFECT_LOWERED_NSSA_DOMAIN, rendered_nssa.as_bytes());
    let bound_ops = collect_bound_ops(&handled_effects, handlers)?;
    let bound_op_callees = collect_bound_op_callees(&handled_effects, handlers)?;
    let monomorph_blake3 = compute_monomorph_blake3(
        &source_ast_blake3,
        &fn_def.uses,
        &handled_effects,
        handlers,
        &lowered_nssa_blake3,
    )?;
    Ok(MonomorphizedEffectProgram {
        fn_name: fn_def.name.clone(),
        params: fn_def.params.clone(),
        ret_var: fn_def.ret_var.clone(),
        source_ast_blake3,
        handled_effects,
        bound_ops,
        bound_op_callees,
        inlined_ops: counts.inlined_ops,
        unit_abi_adapted_ops: counts.unit_abi_adapted_ops,
        has_synthetic_unit_param,
        lowered_body,
        rendered_nssa,
        lowered_nssa_blake3,
        monomorph_blake3,
        static_call_sw_count: counts.static_call_sw,
        inlined_mock_count: counts.inlined_mocks,
    })
}

/// Alias for [`monomorphize_effectful_fn`].
pub fn monomorphize_with_handlers(
    registry: &EffectRegistry,
    fn_def: &EffectfulFn,
    handlers: &HandlerSet,
) -> Result<MonomorphizedEffectProgram, EffectError> {
    monomorphize_effectful_fn(registry, fn_def, handlers)
}

struct LowerCounts {
    total_stmts: usize,
    static_call_sw: usize,
    inlined_mocks: usize,
    inlined_ops: BTreeSet<(EffectIdent, String)>,
    unit_abi_adapted_ops: BTreeSet<(EffectIdent, String)>,
}

impl LowerCounts {
    fn bump_stmt(&mut self) -> Result<(), EffectError> {
        self.total_stmts = self.total_stmts.saturating_add(1);
        if self.total_stmts > MAX_EFFECT_STMTS {
            return Err(EffectError::new(
                E_EFF_MONOMORPH_OVERFLOW,
                format!("monomorphized statement count exceeds maximum {MAX_EFFECT_STMTS}"),
            ));
        }
        Ok(())
    }
}

fn lower_stmts(
    stmts: &[EffectStmt],
    handlers: &HandlerSet,
    counts: &mut LowerCounts,
) -> Result<Vec<LoweredStmt>, EffectError> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        counts.bump_stmt()?;
        let lowered = lower_single_stmt(stmt, handlers, counts)?;
        out.push(lowered);
    }
    Ok(out)
}

fn lower_single_stmt(
    stmt: &EffectStmt,
    handlers: &HandlerSet,
    counts: &mut LowerCounts,
) -> Result<LoweredStmt, EffectError> {
    match stmt {
        EffectStmt::Const { dst, imm } => Ok(LoweredStmt::Const {
            dst: dst.clone(),
            imm: *imm,
        }),
        EffectStmt::Let { dst, src } => Ok(LoweredStmt::Copy {
            dst: dst.clone(),
            src: src.clone(),
        }),
        EffectStmt::BinOp { op, dst, lhs, rhs } => Ok(LoweredStmt::BinOp {
            op: *op,
            dst: dst.clone(),
            lhs: lhs.clone(),
            rhs: rhs.clone(),
        }),
        EffectStmt::EffCall {
            dst,
            effect,
            op,
            args,
        } => lower_eff_call(dst, effect, op, args, handlers, counts),
        EffectStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => Ok(LoweredStmt::IfNz {
            cond: cond.clone(),
            then_body: lower_stmts(then_body, handlers, counts)?,
            else_body: lower_stmts(else_body, handlers, counts)?,
        }),
        EffectStmt::ForLoop {
            iter_var,
            count,
            body,
        } => Ok(LoweredStmt::ForLoop {
            iter_var: iter_var.clone(),
            count: count.clone(),
            body: lower_stmts(body, handlers, counts)?,
        }),
    }
}

fn lower_eff_call(
    dst: &str,
    effect: &EffectIdent,
    op: &str,
    args: &[EffectOperand],
    handlers: &HandlerSet,
    counts: &mut LowerCounts,
) -> Result<LoweredStmt, EffectError> {
    let binding = handlers.get(effect).ok_or_else(|| {
        EffectError::new(
            E_EFF_UNHANDLED_EFFECT,
            format!("missing handler for `{effect}`"),
        )
    })?;
    let target = binding.op_impls.get(op).ok_or_else(|| {
        EffectError::new(
            E_EFF_HANDLER_INCOMPLETE,
            format!("missing op `{op}` in handler for `{effect}`"),
        )
    })?;
    if let Some(mock) = target.inline_mock {
        counts.inlined_mocks = counts.inlined_mocks.saturating_add(1);
        let _ = counts.inlined_ops.insert((effect.clone(), op.to_string()));
        return lower_inline_mock(dst, mock, args);
    }
    let abi_args = CallSwArgs::from_effect_args(args)?;
    if matches!(abi_args, CallSwArgs::UnitAbiZeroArg) {
        let _ = counts
            .unit_abi_adapted_ops
            .insert((effect.clone(), op.to_string()));
    }
    counts.static_call_sw = counts.static_call_sw.saturating_add(1);
    Ok(LoweredStmt::CallSw {
        dst: dst.to_string(),
        callee_name: target.callee_name.clone(),
        callee_hash: target.callee_hash,
        args: abi_args,
    })
}

fn lower_inline_mock(
    dst: &str,
    mock: InlineMockExpr,
    args: &[EffectOperand],
) -> Result<LoweredStmt, EffectError> {
    match mock {
        InlineMockExpr::Const(imm) => Ok(LoweredStmt::Const {
            dst: dst.to_string(),
            imm,
        }),
        InlineMockExpr::Arg(idx) => {
            let operand = args.get(usize::from(idx)).ok_or_else(|| {
                EffectError::new(
                    E_EFF_ARITY_MISMATCH,
                    format!("inline mock arg index {idx} out of bounds"),
                )
            })?;
            match operand {
                EffectOperand::Var(src) => Ok(LoweredStmt::Copy {
                    dst: dst.to_string(),
                    src: src.clone(),
                }),
                EffectOperand::Imm(imm) => Ok(LoweredStmt::Const {
                    dst: dst.to_string(),
                    imm: *imm,
                }),
            }
        }
        InlineMockExpr::AddConst { arg, imm } => {
            let lhs = args.get(usize::from(arg)).cloned().ok_or_else(|| {
                EffectError::new(
                    E_EFF_ARITY_MISMATCH,
                    format!("inline mock arg index {arg} out of bounds"),
                )
            })?;
            Ok(LoweredStmt::BinOp {
                op: EffectBinOp::Add,
                dst: dst.to_string(),
                lhs,
                rhs: EffectOperand::Imm(imm),
            })
        }
        InlineMockExpr::XorConst { arg, imm } => {
            let lhs = args.get(usize::from(arg)).cloned().ok_or_else(|| {
                EffectError::new(
                    E_EFF_ARITY_MISMATCH,
                    format!("inline mock arg index {arg} out of bounds"),
                )
            })?;
            Ok(LoweredStmt::BinOp {
                op: EffectBinOp::Xor,
                dst: dst.to_string(),
                lhs,
                rhs: EffectOperand::Imm(imm),
            })
        }
    }
}

fn collect_bound_ops(
    handled_effects: &BTreeSet<EffectIdent>,
    handlers: &HandlerSet,
) -> Result<BTreeMap<(EffectIdent, String), CalleeHash>, EffectError> {
    let mut bound = BTreeMap::new();
    for eff in handled_effects {
        let binding = handlers.get(eff).ok_or_else(|| {
            EffectError::new(
                E_EFF_UNHANDLED_EFFECT,
                format!("missing handler for `{eff}`"),
            )
        })?;
        for (op_name, target) in &binding.op_impls {
            let _ = bound.insert((eff.clone(), op_name.clone()), target.callee_hash);
        }
    }
    Ok(bound)
}

fn collect_bound_op_callees(
    handled_effects: &BTreeSet<EffectIdent>,
    handlers: &HandlerSet,
) -> Result<BTreeMap<(EffectIdent, String), String>, EffectError> {
    let mut callees = BTreeMap::new();
    for eff in handled_effects {
        let binding = handlers.get(eff).ok_or_else(|| {
            EffectError::new(
                E_EFF_UNHANDLED_EFFECT,
                format!("missing handler for `{eff}`"),
            )
        })?;
        for (op_name, target) in &binding.op_impls {
            let _ = callees.insert((eff.clone(), op_name.clone()), target.callee_name.clone());
        }
    }
    Ok(callees)
}

fn compute_monomorph_blake3(
    source_ast_blake3: &[u8; 32],
    effect_set: &BTreeSet<EffectIdent>,
    handled_effects: &BTreeSet<EffectIdent>,
    handlers: &HandlerSet,
    lowered_nssa_blake3: &[u8; 32],
) -> Result<[u8; 32], EffectError> {
    let mut buf = Vec::new();
    buf.extend_from_slice(source_ast_blake3);
    push_len_u32(effect_set.len(), &mut buf)?;
    for eff in effect_set {
        push_str(eff.as_str(), &mut buf)?;
    }
    push_len_u32(handled_effects.len(), &mut buf)?;
    for eff in handled_effects {
        let binding = handlers.get(eff).ok_or_else(|| {
            EffectError::new(
                E_EFF_UNHANDLED_EFFECT,
                format!("missing handler for `{eff}` during digest"),
            )
        })?;
        let HandlerBinding { effect, op_impls } = binding;
        push_str(effect.as_str(), &mut buf)?;
        push_len_u32(op_impls.len(), &mut buf)?;
        for (op_name, target) in op_impls {
            let CalleeTarget {
                callee_name: _,
                callee_hash,
                purity,
                inline_mock,
            } = target;
            push_str(op_name, &mut buf)?;
            buf.extend_from_slice(callee_hash.as_bytes());
            encode_purity_canonical(purity, &mut buf)?;
            encode_inline_mock_canonical(*inline_mock, &mut buf);
        }
    }
    buf.extend_from_slice(lowered_nssa_blake3);
    Ok(blake3_domain_32(EFFECT_MONOMORPH_DOMAIN, &buf))
}

fn encode_purity_canonical(
    purity: &CalleeEffectPurity,
    out: &mut Vec<u8>,
) -> Result<(), EffectError> {
    match purity {
        CalleeEffectPurity::Pure => {
            out.push(0x00);
        }
        CalleeEffectPurity::UsesEffects(deps) => {
            out.push(0x01);
            push_len_u32(deps.len(), out)?;
            for dep in deps {
                push_str(dep.as_str(), out)?;
            }
        }
    }
    Ok(())
}

fn encode_inline_mock_canonical(mock: Option<InlineMockExpr>, out: &mut Vec<u8>) {
    match mock {
        None => out.push(0x00),
        Some(InlineMockExpr::Const(v)) => {
            out.push(0x01);
            out.extend_from_slice(&v.to_le_bytes());
        }
        Some(InlineMockExpr::Arg(idx)) => {
            out.push(0x02);
            out.push(idx);
        }
        Some(InlineMockExpr::AddConst { arg, imm }) => {
            out.push(0x03);
            out.push(arg);
            out.extend_from_slice(&imm.to_le_bytes());
        }
        Some(InlineMockExpr::XorConst { arg, imm }) => {
            out.push(0x04);
            out.push(arg);
            out.extend_from_slice(&imm.to_le_bytes());
        }
    }
}

// ============================================================================
// StoreWorld `.nssa` Renderer
// ============================================================================

fn render_store_world_nssa(
    fn_name: &str,
    params: &[String],
    body: &[LoweredStmt],
    ret_var: &str,
) -> String {
    let mut out = String::new();
    out.push_str("fn ");
    out.push_str(fn_name);
    out.push('(');
    if params.is_empty() {
        out.push_str("%__eff_unit: i64");
    } else {
        for (i, p) in params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(p);
            out.push_str(": i64");
        }
    }
    out.push_str(") -> i64 {\n");
    render_lowered_stmts(body, 2, &mut out);
    out.push_str("  ret ");
    out.push_str(ret_var);
    out.push_str("\n}\n");
    out
}

fn render_lowered_stmts(stmts: &[LoweredStmt], indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    for stmt in stmts {
        match stmt {
            LoweredStmt::Const { dst, imm } => {
                out.push_str(&format!("{pad}{dst} = const {imm}\n"));
            }
            LoweredStmt::Copy { dst, src } => {
                out.push_str(&format!("{pad}{dst} = copy {src}\n"));
            }
            LoweredStmt::BinOp { op, dst, lhs, rhs } => {
                let op_str = op.store_world_op();
                let lhs_str = render_operand(lhs);
                let rhs_str = render_operand(rhs);
                out.push_str(&format!("{pad}{dst} = i64.{op_str} {lhs_str}, {rhs_str}\n"));
            }
            LoweredStmt::CallSw {
                dst,
                callee_name,
                callee_hash,
                args,
            } => {
                let args_rendered = match args {
                    CallSwArgs::UnitAbiZeroArg => "0".to_string(),
                    CallSwArgs::Direct(operands) => operands
                        .iter()
                        .map(render_operand)
                        .collect::<Vec<String>>()
                        .join(", "),
                };
                out.push_str(&format!(
                    "{pad}{dst} = call_sw @{callee_name}#{}({args_rendered})\n",
                    callee_hash.to_hex()
                ));
            }
            LoweredStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let cond_str = render_operand(cond);
                out.push_str(&format!("{pad}if {cond_str} {{\n"));
                render_lowered_stmts(then_body, indent.saturating_add(2), out);
                if else_body.is_empty() {
                    out.push_str(&format!("{pad}}}\n"));
                } else {
                    out.push_str(&format!("{pad}}} else {{\n"));
                    render_lowered_stmts(else_body, indent.saturating_add(2), out);
                    out.push_str(&format!("{pad}}}\n"));
                }
            }
            LoweredStmt::ForLoop {
                iter_var,
                count,
                body,
            } => {
                let count_str = render_operand(count);
                out.push_str(&format!("{pad}for {iter_var} in 0..{count_str} {{\n"));
                render_lowered_stmts(body, indent.saturating_add(2), out);
                out.push_str(&format!("{pad}}}\n"));
            }
        }
    }
}

fn render_operand(op: &EffectOperand) -> String {
    match op {
        EffectOperand::Var(v) => v.clone(),
        EffectOperand::Imm(imm) => imm.to_string(),
    }
}

// ============================================================================
// Pure Bounded Deterministic Simulation Evaluator (DST)
// ============================================================================

/// Deterministic behavior for a mocked first-order effect operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum MockOpBehavior {
    FixedReturn(u64),
    ClockNow,
    ClockAdvance,
    KvGet,
    KvPut,
    XorWith(u64),
    AddWith(u64),
}

/// Deterministic trace record of an invoked effect or static `call_sw` operation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MockCallRecord {
    pub label: String,
    pub args: Vec<u64>,
    pub result: u64,
}

/// Deterministic in-memory world state used by `eval_with_handler_table` and lowered parity checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct MockWorldState {
    pub clock_now: u64,
    pub kv: BTreeMap<u64, u64>,
    pub call_log: Vec<MockCallRecord>,
}

impl MockWorldState {
    pub fn new(clock_now: u64) -> Self {
        Self {
            clock_now,
            kv: BTreeMap::new(),
            call_log: Vec::new(),
        }
    }

    pub fn with_kv_entry(mut self, key: u64, val: u64) -> Self {
        let _ = self.kv.insert(key, val);
        self
    }

    fn record_call(&mut self, label: String, args: Vec<u64>, result: u64) {
        if self.call_log.len() < MAX_MOCK_LOG_ENTRIES {
            self.call_log.push(MockCallRecord {
                label,
                args,
                result,
            });
        }
    }
}

/// Deterministic mock dispatch table keyed by `(EffectIdent, op)` and/or `CalleeHash`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct MockHandlerTable {
    by_effect_op: BTreeMap<(EffectIdent, String), MockOpBehavior>,
    by_callee_hash: BTreeMap<CalleeHash, MockOpBehavior>,
}

impl MockHandlerTable {
    pub fn new() -> Self {
        Self {
            by_effect_op: BTreeMap::new(),
            by_callee_hash: BTreeMap::new(),
        }
    }

    pub fn bind_effect_op(
        &mut self,
        effect: EffectIdent,
        op: impl Into<String>,
        behavior: MockOpBehavior,
    ) {
        let _ = self.by_effect_op.insert((effect, op.into()), behavior);
    }

    pub fn bind_callee_hash(&mut self, hash: CalleeHash, behavior: MockOpBehavior) {
        let _ = self.by_callee_hash.insert(hash, behavior);
    }

    /// Mirror all `(EffectIdent, op)` behaviors onto the corresponding `CalleeHash`es in `handlers`.
    pub fn bind_hashes_from_handlers(&mut self, handlers: &HandlerSet) {
        for (eff, binding) in handlers.bindings() {
            for (op_name, target) in &binding.op_impls {
                if let Some(&behavior) = self.by_effect_op.get(&(eff.clone(), op_name.clone())) {
                    let _ = self.by_callee_hash.insert(target.callee_hash, behavior);
                }
            }
        }
    }
}

fn eval_mock_behavior(
    behavior: MockOpBehavior,
    label: String,
    args: &[u64],
    world: &mut MockWorldState,
) -> Result<u64, EffectError> {
    let result = match behavior {
        MockOpBehavior::FixedReturn(v) => v,
        MockOpBehavior::ClockNow => world.clock_now,
        MockOpBehavior::ClockAdvance => {
            let delta = args.first().copied().unwrap_or(1);
            world.clock_now = world.clock_now.wrapping_add(delta);
            world.clock_now
        }
        MockOpBehavior::KvGet => {
            let key = *args.first().ok_or_else(|| {
                EffectError::new(E_EFF_EVAL_FAULT, "MockOpBehavior::KvGet requires key arg")
            })?;
            world.kv.get(&key).copied().unwrap_or(0)
        }
        MockOpBehavior::KvPut => {
            let key = *args.first().ok_or_else(|| {
                EffectError::new(E_EFF_EVAL_FAULT, "MockOpBehavior::KvPut requires key arg")
            })?;
            let val = *args.get(1).ok_or_else(|| {
                EffectError::new(E_EFF_EVAL_FAULT, "MockOpBehavior::KvPut requires val arg")
            })?;
            let _ = world.kv.insert(key, val);
            val
        }
        MockOpBehavior::XorWith(mask) => {
            let v = args.first().copied().unwrap_or(0);
            v ^ mask
        }
        MockOpBehavior::AddWith(delta) => {
            let v = args.first().copied().unwrap_or(0);
            v.wrapping_add(delta)
        }
    };
    world.record_call(label, args.to_vec(), result);
    Ok(result)
}

/// Evaluate an `EffectfulFn` directly against a deterministic `MockHandlerTable` and `MockWorldState`.
pub fn eval_with_handler_table(
    registry: &EffectRegistry,
    fn_def: &EffectfulFn,
    args: &[u64],
    table: &MockHandlerTable,
    world: &mut MockWorldState,
) -> Result<u64, EffectError> {
    check_effectful_fn(registry, fn_def)?;
    if args.len() != fn_def.params.len() {
        return Err(EffectError::new(
            E_EFF_ARITY_MISMATCH,
            format!(
                "fn `{}` expects {} args, got {}",
                fn_def.name,
                fn_def.params.len(),
                args.len()
            ),
        ));
    }
    let mut env = BTreeMap::new();
    for (p, &val) in fn_def.params.iter().zip(args.iter()) {
        let _ = env.insert(p.clone(), val);
    }
    let mut steps: usize = 0;
    eval_effect_stmts(&fn_def.body, &mut env, table, world, &mut steps)?;
    env.get(&fn_def.ret_var).copied().ok_or_else(|| {
        EffectError::new(
            E_EFF_UNINIT_VAR,
            format!("return var `{}` not bound at exit", fn_def.ret_var),
        )
    })
}

fn eval_effect_stmts(
    stmts: &[EffectStmt],
    env: &mut BTreeMap<String, u64>,
    table: &MockHandlerTable,
    world: &mut MockWorldState,
    steps: &mut usize,
) -> Result<(), EffectError> {
    for stmt in stmts {
        bump_eval_step(steps)?;
        match stmt {
            EffectStmt::Const { dst, imm } => {
                let _ = env.insert(dst.clone(), *imm);
            }
            EffectStmt::Let { dst, src } => {
                let val = lookup_env(env, src)?;
                let _ = env.insert(dst.clone(), val);
            }
            EffectStmt::BinOp { op, dst, lhs, rhs } => {
                let l = eval_operand(lhs, env)?;
                let r = eval_operand(rhs, env)?;
                let _ = env.insert(dst.clone(), op.eval(l, r));
            }
            EffectStmt::EffCall {
                dst,
                effect,
                op,
                args,
            } => eval_effect_call_stmt(dst, effect, op, args, env, table, world)?,
            EffectStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let branch = if eval_operand(cond, env)? != 0 {
                    then_body
                } else {
                    else_body
                };
                eval_effect_stmts(branch, env, table, world, steps)?;
            }
            EffectStmt::ForLoop {
                iter_var,
                count,
                body,
            } => {
                let trips = eval_loop_count(count, env)?;
                let prev_iter = env.get(iter_var).copied();
                let pre_keys: BTreeSet<String> = env.keys().cloned().collect();
                for i in 0..trips {
                    let _ = env.insert(iter_var.clone(), i);
                    eval_effect_stmts(body, env, table, world, steps)?;
                }
                env.retain(|k, _| pre_keys.contains(k));
                match prev_iter {
                    Some(prev) => {
                        let _ = env.insert(iter_var.clone(), prev);
                    }
                    None => {
                        let _ = env.remove(iter_var);
                    }
                }
            }
        }
    }
    Ok(())
}

fn eval_effect_call_stmt(
    dst: &str,
    effect: &EffectIdent,
    op: &str,
    args: &[EffectOperand],
    env: &mut BTreeMap<String, u64>,
    table: &MockHandlerTable,
    world: &mut MockWorldState,
) -> Result<(), EffectError> {
    let eval_args = eval_operands(args, env)?;
    let behavior = table
        .by_effect_op
        .get(&(effect.clone(), op.to_string()))
        .copied()
        .ok_or_else(|| {
            EffectError::new(
                E_EFF_UNHANDLED_EFFECT,
                format!("mock handler table missing `{effect}.{op}`"),
            )
        })?;
    let res = eval_mock_behavior(behavior, format!("{effect}.{op}"), &eval_args, world)?;
    let _ = env.insert(dst.to_string(), res);
    Ok(())
}

/// Evaluate a lowered `MonomorphizedEffectProgram` (dispatching `CallSw` strictly by `CalleeHash`).
pub fn eval_monomorphized_program(
    prog: &MonomorphizedEffectProgram,
    args: &[u64],
    table: &MockHandlerTable,
    world: &mut MockWorldState,
) -> Result<u64, EffectError> {
    if args.len() != prog.params.len() {
        return Err(EffectError::new(
            E_EFF_ARITY_MISMATCH,
            format!(
                "lowered fn `{}` expects {} args, got {}",
                prog.fn_name,
                prog.params.len(),
                args.len()
            ),
        ));
    }
    let mut env = BTreeMap::new();
    for (p, &val) in prog.params.iter().zip(args.iter()) {
        let _ = env.insert(p.clone(), val);
    }
    let mut steps: usize = 0;
    eval_lowered_stmts(&prog.lowered_body, &mut env, table, world, &mut steps)?;
    env.get(&prog.ret_var).copied().ok_or_else(|| {
        EffectError::new(
            E_EFF_UNINIT_VAR,
            format!("lowered return var `{}` not bound at exit", prog.ret_var),
        )
    })
}

fn eval_lowered_stmts(
    stmts: &[LoweredStmt],
    env: &mut BTreeMap<String, u64>,
    table: &MockHandlerTable,
    world: &mut MockWorldState,
    steps: &mut usize,
) -> Result<(), EffectError> {
    for stmt in stmts {
        bump_eval_step(steps)?;
        match stmt {
            LoweredStmt::Const { dst, imm } => {
                let _ = env.insert(dst.clone(), *imm);
            }
            LoweredStmt::Copy { dst, src } => {
                let val = lookup_env(env, src)?;
                let _ = env.insert(dst.clone(), val);
            }
            LoweredStmt::BinOp { op, dst, lhs, rhs } => {
                let l = eval_operand(lhs, env)?;
                let r = eval_operand(rhs, env)?;
                let _ = env.insert(dst.clone(), op.eval(l, r));
            }
            LoweredStmt::CallSw {
                dst,
                callee_name,
                callee_hash,
                args,
            } => eval_lowered_call_sw(dst, callee_name, *callee_hash, args, env, table, world)?,
            LoweredStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let branch = if eval_operand(cond, env)? != 0 {
                    then_body
                } else {
                    else_body
                };
                eval_lowered_stmts(branch, env, table, world, steps)?;
            }
            LoweredStmt::ForLoop {
                iter_var,
                count,
                body,
            } => {
                let trips = eval_loop_count(count, env)?;
                let prev_iter = env.get(iter_var).copied();
                let pre_keys: BTreeSet<String> = env.keys().cloned().collect();
                for i in 0..trips {
                    let _ = env.insert(iter_var.clone(), i);
                    eval_lowered_stmts(body, env, table, world, steps)?;
                }
                env.retain(|k, _| pre_keys.contains(k));
                match prev_iter {
                    Some(prev) => {
                        let _ = env.insert(iter_var.clone(), prev);
                    }
                    None => {
                        let _ = env.remove(iter_var);
                    }
                }
            }
        }
    }
    Ok(())
}

fn eval_lowered_call_sw(
    dst: &str,
    callee_name: &str,
    callee_hash: CalleeHash,
    args: &CallSwArgs,
    env: &mut BTreeMap<String, u64>,
    table: &MockHandlerTable,
    world: &mut MockWorldState,
) -> Result<(), EffectError> {
    let eval_args = match args {
        CallSwArgs::UnitAbiZeroArg => Vec::new(),
        CallSwArgs::Direct(operands) => eval_operands(operands, env)?,
    };
    let behavior = table
        .by_callee_hash
        .get(&callee_hash)
        .copied()
        .ok_or_else(|| {
            EffectError::new(
                E_EFF_UNHANDLED_EFFECT,
                format!(
                    "mock handler table missing callee hash `@{callee_name}#{}`",
                    callee_hash.to_hex()
                ),
            )
        })?;
    let res = eval_mock_behavior(behavior, format!("@{callee_name}"), &eval_args, world)?;
    let _ = env.insert(dst.to_string(), res);
    Ok(())
}

fn eval_operands(
    args: &[EffectOperand],
    env: &BTreeMap<String, u64>,
) -> Result<Vec<u64>, EffectError> {
    let mut out = Vec::with_capacity(args.len());
    for arg in args {
        out.push(eval_operand(arg, env)?);
    }
    Ok(out)
}

fn eval_loop_count(count: &EffectOperand, env: &BTreeMap<String, u64>) -> Result<u64, EffectError> {
    let trips = eval_operand(count, env)?;
    if trips > MAX_EVAL_LOOP_ITERS {
        return Err(EffectError::new(
            E_EFF_EVAL_FAULT,
            format!("loop count {trips} exceeds evaluator bound {MAX_EVAL_LOOP_ITERS}"),
        ));
    }
    Ok(trips)
}

/// Evaluate BOTH the source `EffectfulFn` and its monomorphized `MonomorphizedEffectProgram`
/// from identical initial worlds, failing closed if return value, final world state, or the
/// observable effect call log (order, mapped callee, arguments, results) diverges.
pub fn verify_lowered_eval_parity(
    registry: &EffectRegistry,
    fn_def: &EffectfulFn,
    prog: &MonomorphizedEffectProgram,
    args: &[u64],
    table: &MockHandlerTable,
    initial_world: &MockWorldState,
) -> Result<(u64, MockWorldState), EffectError> {
    let initial_log_len = initial_world.call_log.len();
    let mut src_world = initial_world.clone();
    let src_ret = eval_with_handler_table(registry, fn_def, args, table, &mut src_world)?;
    let mut lowered_world = initial_world.clone();
    let lowered_ret = eval_monomorphized_program(prog, args, table, &mut lowered_world)?;
    if src_ret != lowered_ret {
        return Err(EffectError::new(
            E_EFF_EVAL_FAULT,
            format!("source vs lowered return mismatch: {src_ret} != {lowered_ret}"),
        ));
    }
    if src_world.clock_now != lowered_world.clock_now || src_world.kv != lowered_world.kv {
        return Err(EffectError::new(
            E_EFF_EVAL_FAULT,
            "source vs lowered MockWorldState diverged",
        ));
    }
    verify_call_log_parity(
        prog,
        src_world.call_log.get(initial_log_len..).unwrap_or(&[]),
        lowered_world.call_log.get(initial_log_len..).unwrap_or(&[]),
    )?;
    Ok((src_ret, lowered_world))
}

fn verify_call_log_parity(
    prog: &MonomorphizedEffectProgram,
    src_log: &[MockCallRecord],
    lowered_log: &[MockCallRecord],
) -> Result<(), EffectError> {
    let inlined_labels: BTreeSet<String> = prog
        .inlined_ops
        .iter()
        .map(|(eff, op)| format!("{eff}.{op}"))
        .collect();
    let expected_src: Vec<&MockCallRecord> = src_log
        .iter()
        .filter(|rec| !inlined_labels.contains(&rec.label))
        .collect();
    if expected_src.len() != lowered_log.len() {
        return Err(EffectError::new(
            E_EFF_EVAL_FAULT,
            format!(
                "source vs lowered call_log length mismatch: {} != {}",
                expected_src.len(),
                lowered_log.len()
            ),
        ));
    }
    for (idx, (src_rec, low_rec)) in expected_src.iter().zip(lowered_log.iter()).enumerate() {
        let Some((eff_str, op_str)) = src_rec.label.split_once('.') else {
            return Err(EffectError::new(
                E_EFF_EVAL_FAULT,
                format!("malformed source call_log label `{}` at index {idx}", src_rec.label),
            ));
        };
        let eff_id = EffectIdent::parse(eff_str)?;
        let expected_callee = prog
            .bound_op_callees
            .get(&(eff_id, op_str.to_string()))
            .map(|c| format!("@{c}"));
        if expected_callee.as_deref() != Some(low_rec.label.as_str()) {
            return Err(EffectError::new(
                E_EFF_EVAL_FAULT,
                format!(
                    "call_log mismatch at index {idx}: source `{}` expected callee {:?}, lowered invoked `{}`",
                    src_rec.label, expected_callee, low_rec.label
                ),
            ));
        }
        if src_rec.args != low_rec.args || src_rec.result != low_rec.result {
            return Err(EffectError::new(
                E_EFF_EVAL_FAULT,
                format!(
                    "call_log args/result mismatch at index {idx} for `{}` vs `{}`",
                    src_rec.label, low_rec.label
                ),
            ));
        }
    }
    Ok(())
}

fn bump_eval_step(steps: &mut usize) -> Result<(), EffectError> {
    *steps = steps.saturating_add(1);
    if *steps > MAX_EVAL_STEPS {
        return Err(EffectError::new(
            E_EFF_EVAL_FAULT,
            format!("evaluation exceeded step bound {MAX_EVAL_STEPS}"),
        ));
    }
    Ok(())
}

fn lookup_env(env: &BTreeMap<String, u64>, var: &str) -> Result<u64, EffectError> {
    env.get(var).copied().ok_or_else(|| {
        EffectError::new(
            E_EFF_UNINIT_VAR,
            format!("runtime lookup of undefined variable `{var}`"),
        )
    })
}

fn eval_operand(op: &EffectOperand, env: &BTreeMap<String, u64>) -> Result<u64, EffectError> {
    match op {
        EffectOperand::Var(v) => lookup_env(env, v),
        EffectOperand::Imm(imm) => Ok(*imm),
    }
}
