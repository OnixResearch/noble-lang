#![forbid(unsafe_code)]
//! Untrusted Z3 SMT-LIB2 (`QF_BV`) counterexample & invariant hint oracle (`0` TCB trust).
//!
//! Strictly outside the Noble PCC Trusted Computing Base:
//! - Every report hardcodes `trusted: false`, `admitted: false`, and `execution_admitted: false`.
//! - Concrete `sat` models provide fast bug counterexamples (e.g., 64-bit unsigned wraparound).
//! - `unsat` results emit untrusted Lean 4.35 hint skeletons ONLY; independent elaboration in
//!   Lean 4.35 + `nanoda_bin` (8 MiB) + `con-ron` + `leanchecker-paranoid` is still required.
//! - Zero hardcoded toolchain paths: discovers `z3` via explicit config -> `NOBLE_Z3_BIN` ->
//!   `VERUS_Z3_PATH` -> `PATH` and degrades honestly to `SolverUnavailable` when absent.

use std::collections::BTreeMap;
use std::env;
use std::fmt::{self, Write as _};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use noble_ssa_ast::{
    parse_store_world_ssa, ScalarBinOp, StoreWorldSsaProgram, StoreWorldStmt,
    MAX_STORE_WORLD_SSA_BYTES,
};
use serde::Serialize;

/// Maximum recursive expression / predicate AST depth permitted in contract annotations.
pub const MAX_PRED_DEPTH: usize = 32;

/// Maximum contract annotation clauses (`@requires` + `@ensures` + `@invariant`) per block.
pub const MAX_CONTRACT_CLAUSES: usize = 128;

/// Maximum lexical tokens permitted in a single contract predicate.
pub const MAX_CONTRACT_TOKENS: usize = 4_096;

/// Hard I/O byte cap for stdin, stdout, and stderr when invoking Z3 (`1 MiB`).
pub const MAX_Z3_IO_BYTES: usize = 1024 * 1024;

/// Default Z3 solver timeout in seconds.
pub const DEFAULT_Z3_TIMEOUT_SECS: u64 = 5;

/// Maximum permitted Z3 solver timeout in seconds.
pub const MAX_Z3_TIMEOUT_SECS: u64 = 30;

/// Default maximum constant-trip loop unrolling steps for straight-line `QF_BV` encoding.
pub const DEFAULT_MAX_LOOP_UNROLL: u64 = 64;

/// Hard upper bound on emitted SMT-LIB2 SSA definitions to prevent exponential blowup.
const MAX_SMT_DECLS: usize = 16_384;

/// Hard upper bound on `StoreWorld` SSA lines scanned by the contract block parser.
const MAX_SOURCE_LINES: usize = 16_384;

/// Hard upper bound on parameter slots (`StoreWorld` System V ABI arity ceiling).
const MAX_PARAMS: usize = 4;

/// Minimum local slot index matching `noble-ssa-ast` (`SSA_MIN_SLOTS = 4`).
const FIRST_LOCAL_SLOT: usize = 4;

/// Canonical BLAKE3 domain tag for deterministic Z3 SMT-LIB2 query digests.
pub const Z3_ORACLE_QUERY_DOMAIN: &str = "noble-z3-oracle-query/v1";

/// Schema identifier for sealed contract oracle reports.
pub const Z3_ORACLE_REPORT_SCHEMA: &str = "noble.z3-contract-oracle.v1";

/// Schema identifier for sealed loop-invariant hint reports.
pub const Z3_LOOP_HINT_SCHEMA: &str = "noble.z3-loop-invariant-hint.v1";

/// Schema identifier for sealed behavioral loop-invariant + ranking + no-wrap hint bundles
/// consumed as untrusted data by `NobleNativeRefineExt5.validateHintGuidedLoop`.
pub const Z3_BEHAVIORAL_LOOP_HINT_SCHEMA: &str = "noble.z3-behavioral-loop-hint.v1";

/// Mandatory honesty disclaimer pinned on every oracle report and hint.
pub const Z3_ORACLE_HONESTY_NOTE: &str =
    "untrusted SMT counterexample/hint oracle only; Lean 4.35 + Verus required for PCC admission";

/// Search path description reported on `SolverUnavailable`.
pub const Z3_SEARCH_ORDER_DESC: &str =
    "explicit -> NOBLE_Z3_BIN -> VERUS_Z3_PATH -> PATH (z3 or verus/../libexec/verus/z3)";

/// Fail-closed error code for malformed contract annotations or source headers.
pub const E_Z3_CONTRACT_PARSE: &str = "E_Z3_CONTRACT_PARSE";

/// Fail-closed error code for statements outside the pure scalar/branch/bounded-loop `QF_BV` subset.
pub const E_Z3_UNSUPPORTED_STMT: &str = "E_Z3_UNSUPPORTED_STMT";

/// Fail-closed error code when SMT query or solver I/O exceeds `MAX_Z3_IO_BYTES`.
pub const E_Z3_IO_LIMIT: &str = "E_Z3_IO_LIMIT";

/// Fail-closed error code when a Z3 `sat` model cannot be decoded into concrete `u64` bindings.
pub const E_Z3_MODEL_PARSE: &str = "E_Z3_MODEL_PARSE";

/// Structured error returned by the untrusted Z3 contract oracle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Z3OracleError {
    pub code: &'static str,
    pub message: String,
}

impl Z3OracleError {
    fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    fn parse(message: impl Into<String>) -> Self {
        Self::new(E_Z3_CONTRACT_PARSE, message)
    }
}

impl fmt::Display for Z3OracleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for Z3OracleError {}

/// Binary 64-bit unsigned bitvector operator permitted inside contract expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BvBinOp {
    Add,
    Sub,
    Mul,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
}

/// Unsigned 64-bit bitvector comparison operator permitted inside contract predicates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum BvCmpOp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
}

/// 64-bit unsigned bitvector expression inside `@requires` / `@ensures` / `@invariant`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BvExpr {
    Var(String),
    Ret,
    Imm(u64),
    BinOp {
        op: BvBinOp,
        lhs: Box<BvExpr>,
        rhs: Box<BvExpr>,
    },
}

/// Boolean contract predicate over 64-bit bitvector expressions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BvPred {
    Cmp {
        op: BvCmpOp,
        lhs: BvExpr,
        rhs: BvExpr,
    },
    And(Box<BvPred>, Box<BvPred>),
    Or(Box<BvPred>, Box<BvPred>),
    Not(Box<BvPred>),
    Implies(Box<BvPred>, Box<BvPred>),
}

/// Single parsed contract clause retaining its trimmed source text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractClause {
    pub raw: String,
    pub pred: BvPred,
}

/// Parsed contract-annotated `StoreWorld` `.nssa` function block.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractSpecBlock {
    pub fn_name: String,
    pub param_names: Vec<String>,
    pub slot_names: BTreeMap<usize, String>,
    pub name_to_slot: BTreeMap<String, usize>,
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<ContractClause>,
    pub invariants: Vec<ContractClause>,
    pub program: StoreWorldSsaProgram,
    pub clean_nssa_source: String,
}

/// Deterministic SMT-LIB2 (`QF_BV`) query bundle + BLAKE3 identity digest.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EncodedSmtQuery {
    pub fn_name: String,
    pub ssa_blake3: String,
    pub query_blake3: String,
    pub smt2: String,
    pub param_symbols: Vec<(String, String)>,
    pub checked_clauses: usize,
}

/// Configuration for bounded untrusted Z3 subprocess execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Z3OracleConfig {
    pub z3_bin: Option<PathBuf>,
    pub timeout_secs: u64,
    pub max_io_bytes: usize,
    pub max_loop_unroll: u64,
}

impl Z3OracleConfig {
    /// Construct default bounded configuration discovering `z3` from environment / `PATH`.
    pub fn new() -> Self {
        Self {
            z3_bin: None,
            timeout_secs: DEFAULT_Z3_TIMEOUT_SECS,
            max_io_bytes: MAX_Z3_IO_BYTES,
            max_loop_unroll: DEFAULT_MAX_LOOP_UNROLL,
        }
    }

    /// Pin an explicit `z3` binary path (disables env/`PATH` fallback if missing).
    pub fn with_z3_bin(mut self, path: PathBuf) -> Self {
        self.z3_bin = Some(path);
        self
    }

    /// Set solver timeout in seconds (clamped to `1..=MAX_Z3_TIMEOUT_SECS`).
    pub fn with_timeout_secs(mut self, secs: u64) -> Self {
        self.timeout_secs = secs.clamp(1, MAX_Z3_TIMEOUT_SECS);
        self
    }

    /// Set maximum constant-trip loop unroll bound.
    pub fn with_max_loop_unroll(mut self, max_iters: u64) -> Self {
        self.max_loop_unroll = max_iters;
        self
    }

    fn effective_timeout_secs(&self) -> u64 {
        self.timeout_secs.clamp(1, MAX_Z3_TIMEOUT_SECS)
    }

    fn effective_max_io_bytes(&self) -> usize {
        self.max_io_bytes.clamp(1024, MAX_Z3_IO_BYTES)
    }
}

/// Closed verdict enum emitted by the untrusted Z3 contract oracle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "verdict", rename_all = "snake_case")]
pub enum Z3OracleVerdict {
    Counterexample {
        bindings: BTreeMap<String, u64>,
        failing_clause: String,
    },
    UnsatHintOnly {
        checked_clauses: usize,
        lean_hint_skeleton: String,
    },
    Unknown {
        reason: String,
    },
    SolverUnavailable {
        searched: &'static str,
    },
}

/// Sealed untrusted contract-oracle report (non-forgeable; `trusted` / `admitted` /
/// `execution_admitted` are permanently pinned to `false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Z3ContractOracleReport {
    schema: &'static str,
    trusted: bool,
    admitted: bool,
    execution_admitted: bool,
    honesty_note: &'static str,
    fn_name: String,
    ssa_blake3: String,
    query_blake3: String,
    smt2_query: String,
    verdict: Z3OracleVerdict,
}

impl Z3ContractOracleReport {
    fn seal(query: EncodedSmtQuery, verdict: Z3OracleVerdict) -> Self {
        let EncodedSmtQuery {
            fn_name,
            ssa_blake3,
            query_blake3,
            smt2,
            param_symbols: _,
            checked_clauses: _,
        } = query;
        Self {
            schema: Z3_ORACLE_REPORT_SCHEMA,
            trusted: false,
            admitted: false,
            execution_admitted: false,
            honesty_note: Z3_ORACLE_HONESTY_NOTE,
            fn_name,
            ssa_blake3,
            query_blake3,
            smt2_query: smt2,
            verdict,
        }
    }

    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn trusted(&self) -> bool {
        self.trusted
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    pub const fn honesty_note(&self) -> &'static str {
        self.honesty_note
    }

    pub fn fn_name(&self) -> &str {
        self.fn_name.as_str()
    }

    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }

    pub fn query_blake3(&self) -> &str {
        self.query_blake3.as_str()
    }

    pub fn smt2_query(&self) -> &str {
        self.smt2_query.as_str()
    }

    pub fn verdict(&self) -> &Z3OracleVerdict {
        &self.verdict
    }
}

/// Closed verdict enum for bounded loop-invariant hint synthesis.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum LoopInvariantVerdict {
    VerifiedHintOnly {
        invariant_formula: String,
        post_bound_formula: String,
        base_case_unsat: bool,
        inductive_step_unsat: bool,
        post_bound_unsat: bool,
        lean_hint_text: String,
    },
    CandidateRefuted {
        failed_obligation: &'static str,
        candidate_formula: String,
        counterexample: BTreeMap<String, u64>,
    },
    Unknown {
        reason: String,
    },
    SolverUnavailable {
        searched: &'static str,
    },
}

/// Sealed untrusted loop-invariant hint synthesized / checked by Z3 (`trusted == false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoopInvariantHint {
    schema: &'static str,
    trusted: bool,
    admitted: bool,
    execution_admitted: bool,
    honesty_note: &'static str,
    fn_name: String,
    ssa_blake3: String,
    query_blake3: String,
    acc_var: String,
    iter_var: String,
    step_const: u64,
    init_const: u64,
    bound_const: Option<u64>,
    verdict: LoopInvariantVerdict,
}

struct LoopHintMeta {
    fn_name: String,
    ssa_blake3: String,
    query_blake3: String,
    acc_var: String,
    iter_var: String,
    step_const: u64,
    init_const: u64,
    bound_const: Option<u64>,
}

impl LoopInvariantHint {
    fn seal(meta: LoopHintMeta, verdict: LoopInvariantVerdict) -> Self {
        let LoopHintMeta {
            fn_name,
            ssa_blake3,
            query_blake3,
            acc_var,
            iter_var,
            step_const,
            init_const,
            bound_const,
        } = meta;
        Self {
            schema: Z3_LOOP_HINT_SCHEMA,
            trusted: false,
            admitted: false,
            execution_admitted: false,
            honesty_note: Z3_ORACLE_HONESTY_NOTE,
            fn_name,
            ssa_blake3,
            query_blake3,
            acc_var,
            iter_var,
            step_const,
            init_const,
            bound_const,
            verdict,
        }
    }

    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn trusted(&self) -> bool {
        self.trusted
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    pub const fn honesty_note(&self) -> &'static str {
        self.honesty_note
    }

    pub fn fn_name(&self) -> &str {
        self.fn_name.as_str()
    }

    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }

    pub fn query_blake3(&self) -> &str {
        self.query_blake3.as_str()
    }

    pub fn acc_var(&self) -> &str {
        self.acc_var.as_str()
    }

    pub fn iter_var(&self) -> &str {
        self.iter_var.as_str()
    }

    pub const fn step_const(&self) -> u64 {
        self.step_const
    }

    pub const fn init_const(&self) -> u64 {
        self.init_const
    }

    pub const fn bound_const(&self) -> Option<u64> {
        self.bound_const
    }

    pub fn verdict(&self) -> &LoopInvariantVerdict {
        &self.verdict
    }
}

/// Compute the canonical domain-separated BLAKE3 digest over `(ssa_blake3, smt2_query_bytes)`.
pub fn compute_query_blake3(ssa_blake3: &str, smt2_bytes: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(Z3_ORACLE_QUERY_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    let ssa_len = u64::try_from(ssa_blake3.len()).unwrap_or(u64::MAX);
    hasher.update(&ssa_len.to_le_bytes());
    hasher.update(ssa_blake3.as_bytes());
    let smt_len = u64::try_from(smt2_bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&smt_len.to_le_bytes());
    hasher.update(smt2_bytes);
    hasher.finalize().to_hex().to_string()
}

// ============================================================================
// 1. Contract Predicate Lexer & Bounded Recursive-Descent Parser
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Var(String),
    Ret,
    Int(u64),
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Amp,
    Pipe,
    Caret,
    Shl,
    Shr,
    EqEq,
    BangEq,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,
    Bang,
    Implies,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ClauseKind {
    Requires,
    Ensures,
    Invariant,
}

fn parse_u64_literal(raw: &str, line_no: usize) -> Result<u64, Z3OracleError> {
    let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
    if cleaned.is_empty() {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: empty integer literal"
        )));
    }
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        if hex.is_empty() {
            return Err(Z3OracleError::parse(format!(
                "line {line_no}: empty hex literal `{raw}`"
            )));
        }
        return u64::from_str_radix(hex, 16).map_err(|_| {
            Z3OracleError::parse(format!(
                "line {line_no}: invalid 64-bit hex literal `{raw}`"
            ))
        });
    }
    cleaned.parse::<u64>().map_err(|_| {
        Z3OracleError::parse(format!(
            "line {line_no}: invalid 64-bit decimal literal `{raw}`"
        ))
    })
}

fn is_valid_var_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'%' {
        return false;
    }
    bytes[1..]
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'_')
}

fn is_valid_fn_ident(name: &str) -> bool {
    crate::nfd1_view::is_valid_ident(name)
}

fn lex_two_char_op(rest: &str) -> Option<Tok> {
    let prefix = rest.as_bytes().get(0..2)?;
    match prefix {
        b"=>" => Some(Tok::Implies),
        b"&&" => Some(Tok::AndAnd),
        b"||" => Some(Tok::OrOr),
        b"==" => Some(Tok::EqEq),
        b"!=" => Some(Tok::BangEq),
        b"<=" => Some(Tok::Le),
        b">=" => Some(Tok::Ge),
        b"<<" => Some(Tok::Shl),
        b">>" => Some(Tok::Shr),
        _ => None,
    }
}

fn lex_single_char_op(ch: char) -> Option<Tok> {
    match ch {
        '(' => Some(Tok::LParen),
        ')' => Some(Tok::RParen),
        '+' => Some(Tok::Plus),
        '-' => Some(Tok::Minus),
        '*' => Some(Tok::Star),
        '&' => Some(Tok::Amp),
        '|' => Some(Tok::Pipe),
        '^' => Some(Tok::Caret),
        '<' => Some(Tok::Lt),
        '>' => Some(Tok::Gt),
        '!' => Some(Tok::Bang),
        _ => None,
    }
}

fn scan_ident_end(src: &str, start: usize, allow_dot: bool) -> usize {
    let mut end = start;
    for (rel, ch) in src[start..].char_indices() {
        let ok = ch.is_ascii_alphanumeric() || ch == '_' || (allow_dot && ch == '.');
        if ok {
            end = start.saturating_add(rel).saturating_add(ch.len_utf8());
        } else {
            break;
        }
    }
    end
}

fn lex_contract_tokens(src: &str, line_no: usize) -> Result<Vec<Tok>, Z3OracleError> {
    let mut out = Vec::with_capacity(16);
    let mut idx = 0usize;
    while idx < src.len() {
        if out.len() >= MAX_CONTRACT_TOKENS {
            return Err(Z3OracleError::parse(format!(
                "line {line_no}: predicate exceeds {MAX_CONTRACT_TOKENS} tokens"
            )));
        }
        let rest = &src[idx..];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        if ch.is_ascii_whitespace() {
            idx = idx.saturating_add(ch.len_utf8());
            continue;
        }
        if let Some(tok) = lex_two_char_op(rest) {
            out.push(tok);
            idx = idx.saturating_add(2);
            continue;
        }
        if let Some(tok) = lex_single_char_op(ch) {
            out.push(tok);
            idx = idx.saturating_add(ch.len_utf8());
            continue;
        }
        idx = lex_atom_token(src, idx, ch, line_no, &mut out)?;
    }
    Ok(out)
}

fn lex_atom_token(
    src: &str,
    start: usize,
    ch: char,
    line_no: usize,
    out: &mut Vec<Tok>,
) -> Result<usize, Z3OracleError> {
    if ch == '%' {
        let end = scan_ident_end(src, start.saturating_add(1), false);
        let raw = &src[start..end];
        if !is_valid_var_name(raw) {
            return Err(Z3OracleError::parse(format!(
                "line {line_no}: invalid SSA variable `{raw}`"
            )));
        }
        out.push(Tok::Var(raw.to_string()));
        return Ok(end);
    }
    if ch.is_ascii_digit() {
        let end = scan_ident_end(src, start, false);
        let val = parse_u64_literal(&src[start..end], line_no)?;
        out.push(Tok::Int(val));
        return Ok(end);
    }
    if ch.is_ascii_alphabetic() || ch == '_' {
        let end = scan_ident_end(src, start, false);
        let word = &src[start..end];
        if word == "ret" {
            out.push(Tok::Ret);
            return Ok(end);
        }
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: unexpected identifier `{word}` (variables must start with `%`)"
        )));
    }
    Err(Z3OracleError::parse(format!(
        "line {line_no}: unexpected character `{ch}` in contract predicate"
    )))
}

struct PredParser<'a> {
    tokens: Vec<Tok>,
    pos: usize,
    depth: usize,
    line_no: usize,
    kind: ClauseKind,
    allowed_vars: &'a [String],
}

impl<'a> PredParser<'a> {
    fn peek(&self) -> Option<&Tok> {
        self.tokens.get(self.pos)
    }

    fn next_tok(&mut self) -> Option<Tok> {
        let tok = self.tokens.get(self.pos).cloned();
        if tok.is_some() {
            self.pos = self.pos.saturating_add(1);
        }
        tok
    }

    fn enter_depth(&mut self) -> Result<(), Z3OracleError> {
        if self.depth >= MAX_PRED_DEPTH {
            return Err(Z3OracleError::parse(format!(
                "line {}: predicate nesting exceeds MAX_PRED_DEPTH ({MAX_PRED_DEPTH})",
                self.line_no
            )));
        }
        self.depth = self.depth.saturating_add(1);
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn parse_pred(&mut self) -> Result<BvPred, Z3OracleError> {
        self.enter_depth()?;
        let res = self.parse_implies();
        self.leave_depth();
        res
    }

    fn parse_implies(&mut self) -> Result<BvPred, Z3OracleError> {
        let lhs = self.parse_or()?;
        if matches!(self.peek(), Some(Tok::Implies)) {
            self.next_tok();
            let rhs = self.parse_pred()?;
            Ok(BvPred::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Ok(lhs)
        }
    }

    fn parse_or(&mut self) -> Result<BvPred, Z3OracleError> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Some(Tok::OrOr)) {
            self.next_tok();
            let rhs = self.parse_and()?;
            lhs = BvPred::Or(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_and(&mut self) -> Result<BvPred, Z3OracleError> {
        let mut lhs = self.parse_not()?;
        while matches!(self.peek(), Some(Tok::AndAnd)) {
            self.next_tok();
            let rhs = self.parse_not()?;
            lhs = BvPred::And(Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn parse_not(&mut self) -> Result<BvPred, Z3OracleError> {
        if matches!(self.peek(), Some(Tok::Bang)) {
            self.next_tok();
            self.enter_depth()?;
            let inner = self.parse_not();
            self.leave_depth();
            return Ok(BvPred::Not(Box::new(inner?)));
        }
        self.parse_atom_pred()
    }

    fn next_continues_expr(&self) -> bool {
        matches!(
            self.peek(),
            Some(
                Tok::Plus
                    | Tok::Minus
                    | Tok::Star
                    | Tok::Amp
                    | Tok::Pipe
                    | Tok::Caret
                    | Tok::Shl
                    | Tok::Shr
                    | Tok::EqEq
                    | Tok::BangEq
                    | Tok::Lt
                    | Tok::Le
                    | Tok::Gt
                    | Tok::Ge
            )
        )
    }

    fn parse_atom_pred(&mut self) -> Result<BvPred, Z3OracleError> {
        if let Some(paren_pred) = self.try_parse_paren_pred() {
            return Ok(paren_pred);
        }
        let lhs = self.parse_expr()?;
        let op = self.parse_cmp_op()?;
        let rhs = self.parse_expr()?;
        Ok(BvPred::Cmp { op, lhs, rhs })
    }

    fn try_parse_paren_pred(&mut self) -> Option<BvPred> {
        if !matches!(self.peek(), Some(Tok::LParen)) {
            return None;
        }
        let saved = self.pos;
        self.next_tok();
        let inner = self.parse_pred().ok();
        let closed = matches!(self.peek(), Some(Tok::RParen));
        if let (Some(pred), true) = (inner, closed) {
            self.next_tok();
            if !self.next_continues_expr() {
                return Some(pred);
            }
        }
        self.pos = saved;
        None
    }

    fn parse_cmp_op(&mut self) -> Result<BvCmpOp, Z3OracleError> {
        match self.next_tok() {
            Some(Tok::EqEq) => Ok(BvCmpOp::Eq),
            Some(Tok::BangEq) => Ok(BvCmpOp::Ne),
            Some(Tok::Lt) => Ok(BvCmpOp::Ult),
            Some(Tok::Le) => Ok(BvCmpOp::Ule),
            Some(Tok::Gt) => Ok(BvCmpOp::Ugt),
            Some(Tok::Ge) => Ok(BvCmpOp::Uge),
            other => Err(Z3OracleError::parse(format!(
                "line {}: expected comparison operator, got `{other:?}`",
                self.line_no
            ))),
        }
    }

    fn parse_expr(&mut self) -> Result<BvExpr, Z3OracleError> {
        self.enter_depth()?;
        let res = self.parse_bitor();
        self.leave_depth();
        res
    }

    fn parse_bitor(&mut self) -> Result<BvExpr, Z3OracleError> {
        let mut lhs = self.parse_bitxor()?;
        while matches!(self.peek(), Some(Tok::Pipe)) {
            self.next_tok();
            let rhs = self.parse_bitxor()?;
            lhs = BvExpr::BinOp {
                op: BvBinOp::Bor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<BvExpr, Z3OracleError> {
        let mut lhs = self.parse_bitand()?;
        while matches!(self.peek(), Some(Tok::Caret)) {
            self.next_tok();
            let rhs = self.parse_bitand()?;
            lhs = BvExpr::BinOp {
                op: BvBinOp::Bxor,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<BvExpr, Z3OracleError> {
        let mut lhs = self.parse_shift()?;
        while matches!(self.peek(), Some(Tok::Amp)) {
            self.next_tok();
            let rhs = self.parse_shift()?;
            lhs = BvExpr::BinOp {
                op: BvBinOp::Band,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<BvExpr, Z3OracleError> {
        let mut lhs = self.parse_add()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Shl) => BvBinOp::Shl,
                Some(Tok::Shr) => BvBinOp::Shr,
                _ => break,
            };
            self.next_tok();
            let rhs = self.parse_add()?;
            lhs = BvExpr::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<BvExpr, Z3OracleError> {
        let mut lhs = self.parse_mul()?;
        loop {
            let op = match self.peek() {
                Some(Tok::Plus) => BvBinOp::Add,
                Some(Tok::Minus) => BvBinOp::Sub,
                _ => break,
            };
            self.next_tok();
            let rhs = self.parse_mul()?;
            lhs = BvExpr::BinOp {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<BvExpr, Z3OracleError> {
        let mut lhs = self.parse_primary()?;
        while matches!(self.peek(), Some(Tok::Star)) {
            self.next_tok();
            let rhs = self.parse_primary()?;
            lhs = BvExpr::BinOp {
                op: BvBinOp::Mul,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }
        Ok(lhs)
    }

    fn parse_primary(&mut self) -> Result<BvExpr, Z3OracleError> {
        match self.next_tok() {
            Some(Tok::LParen) => {
                let inner = self.parse_expr()?;
                if !matches!(self.next_tok(), Some(Tok::RParen)) {
                    return Err(Z3OracleError::parse(format!(
                        "line {}: expected `)` closing expression",
                        self.line_no
                    )));
                }
                Ok(inner)
            }
            Some(Tok::Int(v)) => Ok(BvExpr::Imm(v)),
            Some(Tok::Ret) => match self.kind {
                ClauseKind::Ensures => Ok(BvExpr::Ret),
                ClauseKind::Requires | ClauseKind::Invariant => Err(Z3OracleError::parse(format!(
                    "line {}: `ret` is only permitted inside `@ensures`",
                    self.line_no
                ))),
            },
            Some(Tok::Var(name)) => {
                if !self.allowed_vars.iter().any(|v| v == &name) {
                    return Err(Z3OracleError::parse(format!(
                        "line {}: variable `{name}` is not in scope",
                        self.line_no
                    )));
                }
                Ok(BvExpr::Var(name))
            }
            other => Err(Z3OracleError::parse(format!(
                "line {}: expected bitvector expression, got `{other:?}`",
                self.line_no
            ))),
        }
    }
}

fn parse_clause_pred(
    raw: &str,
    line_no: usize,
    kind: ClauseKind,
    allowed_vars: &[String],
) -> Result<ContractClause, Z3OracleError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: empty contract clause"
        )));
    }
    let tokens = lex_contract_tokens(trimmed, line_no)?;
    if tokens.is_empty() {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: empty contract clause"
        )));
    }
    let mut parser = PredParser {
        tokens,
        pos: 0,
        depth: 0,
        line_no,
        kind,
        allowed_vars,
    };
    let pred = parser.parse_pred()?;
    if let Some(trailing) = parser.peek() {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: unexpected trailing token `{trailing:?}`"
        )));
    }
    Ok(ContractClause {
        raw: trimmed.to_string(),
        pred,
    })
}

// ============================================================================
// 2. Contract-Annotated StoreWorld Source Parser (`parse_contract_spec_block`)
// ============================================================================

struct RawAnnotation {
    kind: ClauseKind,
    line_no: usize,
    raw: String,
}

fn strip_line_comment(line: &str) -> &str {
    match line.find("//") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

fn parse_annotation_directive(
    trimmed: &str,
    line_no: usize,
) -> Result<Option<RawAnnotation>, Z3OracleError> {
    if !trimmed.starts_with('@') || trimmed.starts_with("@pre ") || trimmed == "@pre" {
        return Ok(None);
    }
    let directives: &[(&str, ClauseKind)] = &[
        ("@requires ", ClauseKind::Requires),
        ("@req ", ClauseKind::Requires),
        ("@ensures ", ClauseKind::Ensures),
        ("@post ", ClauseKind::Ensures),
        ("@invariant ", ClauseKind::Invariant),
        ("@inv ", ClauseKind::Invariant),
    ];
    for &(prefix, kind) in directives {
        if let Some(body) = trimmed.strip_prefix(prefix) {
            return Ok(Some(RawAnnotation {
                kind,
                line_no,
                raw: body.trim().to_string(),
            }));
        }
    }
    Err(Z3OracleError::parse(format!(
        "line {line_no}: unsupported or empty contract directive `{trimmed}`"
    )))
}

fn parse_and_normalize_fn_header(
    trimmed: &str,
    line_no: usize,
) -> Result<(String, Vec<String>, String), Z3OracleError> {
    let after_fn = trimmed
        .strip_prefix("fn ")
        .ok_or_else(|| Z3OracleError::parse(format!("line {line_no}: expected `fn ` header")))?;
    let open = after_fn
        .find('(')
        .ok_or_else(|| Z3OracleError::parse(format!("line {line_no}: missing `(` in fn header")))?;
    let close = after_fn
        .find(')')
        .ok_or_else(|| Z3OracleError::parse(format!("line {line_no}: missing `)` in fn header")))?;
    if close <= open {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: malformed parameter list"
        )));
    }
    let fn_name = after_fn[..open].trim();
    if !is_valid_fn_ident(fn_name) {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: invalid function name `{fn_name}`"
        )));
    }
    let (param_names, norm_params) =
        parse_fn_params(&after_fn[open.saturating_add(1)..close], line_no)?;
    let rest = after_fn[close.saturating_add(1)..].trim();
    let brace = rest.find('{').ok_or_else(|| {
        Z3OracleError::parse(format!("line {line_no}: missing `{{` in fn header"))
    })?;
    let ret_part = rest[..brace].trim();
    let ret_ty = ret_part
        .strip_prefix("->")
        .map(str::trim)
        .ok_or_else(|| Z3OracleError::parse(format!("line {line_no}: missing `->` return type")))?;
    if ret_ty != "i64" && ret_ty != "u64" {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: unsupported return type `{ret_ty}` (expected `i64` or `u64`)"
        )));
    }
    let trail = &rest[brace..];
    let normalized = format!("fn {fn_name}({}) -> i64 {trail}", norm_params.join(", "));
    Ok((fn_name.to_string(), param_names, normalized))
}

fn parse_fn_params(
    raw_params: &str,
    line_no: usize,
) -> Result<(Vec<String>, Vec<String>), Z3OracleError> {
    let mut names = Vec::with_capacity(MAX_PARAMS);
    let mut normalized = Vec::with_capacity(MAX_PARAMS);
    for raw in raw_params.split(',') {
        let p = raw.trim();
        if p.is_empty() {
            return Err(Z3OracleError::parse(format!(
                "line {line_no}: empty parameter in fn header"
            )));
        }
        if names.len() >= MAX_PARAMS {
            return Err(Z3OracleError::parse(format!(
                "line {line_no}: parameter count exceeds {MAX_PARAMS}"
            )));
        }
        let (name, norm) = parse_one_fn_param(p, line_no)?;
        names.push(name);
        normalized.push(norm);
    }
    if names.is_empty() {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: StoreWorld function requires at least 1 parameter"
        )));
    }
    Ok((names, normalized))
}

fn parse_one_fn_param(p: &str, line_no: usize) -> Result<(String, String), Z3OracleError> {
    if let Some(var) = p
        .strip_prefix("buf.u8 ")
        .or_else(|| p.strip_prefix("buf "))
        .map(str::trim)
    {
        if !is_valid_var_name(var) {
            return Err(Z3OracleError::parse(format!(
                "line {line_no}: invalid buffer parameter `{var}`"
            )));
        }
        return Ok((var.to_string(), p.to_string()));
    }
    let (lhs, rhs) = p
        .split_once(':')
        .ok_or_else(|| Z3OracleError::parse(format!("line {line_no}: malformed param `{p}`")))?;
    let var = lhs.trim();
    let ty = rhs.trim();
    if !is_valid_var_name(var) || (ty != "i64" && ty != "u64") {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: invalid scalar parameter `{p}`"
        )));
    }
    Ok((var.to_string(), format!("{var}: i64")))
}

fn intern_local_name(
    name: &str,
    line_no: usize,
    name_to_slot: &mut BTreeMap<String, usize>,
    slot_names: &mut BTreeMap<usize, String>,
    next_slot: &mut usize,
) -> Result<(), Z3OracleError> {
    if !is_valid_var_name(name) {
        return Err(Z3OracleError::parse(format!(
            "line {line_no}: invalid SSA variable `{name}` (only `%[A-Za-z0-9_]+` is permitted)"
        )));
    }
    if !name_to_slot.contains_key(name) {
        let slot = *next_slot;
        *next_slot = next_slot.saturating_add(1);
        name_to_slot.insert(name.to_string(), slot);
        slot_names.insert(slot, name.to_string());
    }
    Ok(())
}

fn record_body_line_vars(
    trimmed: &str,
    line_no: usize,
    name_to_slot: &mut BTreeMap<String, usize>,
    slot_names: &mut BTreeMap<usize, String>,
    next_slot: &mut usize,
) -> Result<(), Z3OracleError> {
    if let Some(rest) = trimmed.strip_prefix("let mut ") {
        if let Some((lhs, _)) = rest.split_once('=') {
            return intern_local_name(lhs.trim(), line_no, name_to_slot, slot_names, next_slot);
        }
        return Ok(());
    }
    if let Some(rest) = trimmed.strip_prefix("let ") {
        if let Some((lhs, _)) = rest.split_once('=') {
            return intern_local_name(lhs.trim(), line_no, name_to_slot, slot_names, next_slot);
        }
        return Ok(());
    }
    if let Some(rest) = trimmed.strip_prefix("set ") {
        if let Some((lhs, _)) = rest.split_once('=') {
            return intern_local_name(lhs.trim(), line_no, name_to_slot, slot_names, next_slot);
        }
        return Ok(());
    }
    if let Some(rest) = trimmed.strip_prefix("for ") {
        if let Some((iter, _)) = rest.split_once(" in ") {
            return intern_local_name(iter.trim(), line_no, name_to_slot, slot_names, next_slot);
        }
        return Ok(());
    }
    if trimmed.starts_with('%') {
        if let Some((lhs, _)) = trimmed.split_once('=') {
            return intern_local_name(lhs.trim(), line_no, name_to_slot, slot_names, next_slot);
        }
    }
    Ok(())
}

fn normalize_immutable_let_line(line: &str, trimmed: &str) -> String {
    if !trimmed.starts_with("let mut ") {
        if let Some(after_let) = trimmed.strip_prefix("let ") {
            if let Some((lhs, _)) = after_let.split_once('=') {
                if lhs.trim().starts_with('%') {
                    let ws_len = line.len().saturating_sub(line.trim_start().len());
                    let rest_start = ws_len.saturating_add(4);
                    if let (Some(prefix), Some(rest)) = (line.get(..ws_len), line.get(rest_start..))
                    {
                        return format!("{prefix}{rest}");
                    }
                }
            }
        }
    }
    line.to_string()
}

struct ScannedSource {
    fn_name: String,
    param_names: Vec<String>,
    slot_names: BTreeMap<usize, String>,
    name_to_slot: BTreeMap<String, usize>,
    raw_annotations: Vec<RawAnnotation>,
    clean_nssa_source: String,
}

fn scan_annotated_source(src: &str) -> Result<ScannedSource, Z3OracleError> {
    if src.len() > MAX_STORE_WORLD_SSA_BYTES {
        return Err(Z3OracleError::parse(format!(
            "source length {} exceeds maximum {MAX_STORE_WORLD_SSA_BYTES}",
            src.len()
        )));
    }
    let mut raw_annotations = Vec::new();
    let mut clean_lines = Vec::new();
    let mut fn_name: Option<String> = None;
    let mut param_names: Vec<String> = Vec::new();
    let mut name_to_slot: BTreeMap<String, usize> = BTreeMap::new();
    let mut slot_names: BTreeMap<usize, String> = BTreeMap::new();
    let mut next_slot = FIRST_LOCAL_SLOT;

    for (idx, line) in src.lines().enumerate() {
        let line_no = idx.saturating_add(1);
        if line_no > MAX_SOURCE_LINES {
            return Err(Z3OracleError::parse(format!(
                "source exceeds maximum {MAX_SOURCE_LINES} lines"
            )));
        }
        let code = strip_line_comment(line);
        let trimmed = code.trim();
        if let Some(ann) = parse_annotation_directive(trimmed, line_no)? {
            if raw_annotations.len() >= MAX_CONTRACT_CLAUSES {
                return Err(Z3OracleError::parse(format!(
                    "line {line_no}: exceeds {MAX_CONTRACT_CLAUSES} contract clauses"
                )));
            }
            raw_annotations.push(ann);
            continue;
        }
        if fn_name.is_none() && trimmed.starts_with("fn ") {
            let (name, params, norm) = parse_and_normalize_fn_header(trimmed, line_no)?;
            for (slot, pname) in params.iter().enumerate() {
                name_to_slot.insert(pname.clone(), slot);
                slot_names.insert(slot, pname.clone());
            }
            fn_name = Some(name);
            param_names = params;
            clean_lines.push(norm);
            continue;
        }
        if fn_name.is_some() {
            record_body_line_vars(
                trimmed,
                line_no,
                &mut name_to_slot,
                &mut slot_names,
                &mut next_slot,
            )?;
            clean_lines.push(normalize_immutable_let_line(line, trimmed));
        } else {
            clean_lines.push(line.to_string());
        }
    }
    let fn_name = fn_name
        .ok_or_else(|| Z3OracleError::parse("missing `fn <name>(...) -> i64|u64 {` header"))?;
    Ok(ScannedSource {
        fn_name,
        param_names,
        slot_names,
        name_to_slot,
        raw_annotations,
        clean_nssa_source: clean_lines.join("\n"),
    })
}

/// Parse a contract-annotated StoreWorld `.nssa` source string into a validated `ContractSpecBlock`.
pub fn parse_contract_spec_block(src: &str) -> Result<ContractSpecBlock, Z3OracleError> {
    let scanned = scan_annotated_source(src)?;
    let program = parse_store_world_ssa(&scanned.clean_nssa_source)
        .map_err(|e| Z3OracleError::parse(format!("StoreWorld SSA parse failed: {e}")))?;
    let all_vars: Vec<String> = scanned.name_to_slot.keys().cloned().collect();
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut invariants = Vec::new();

    for ann in scanned.raw_annotations {
        match ann.kind {
            ClauseKind::Requires => {
                let clause =
                    parse_clause_pred(&ann.raw, ann.line_no, ann.kind, &scanned.param_names)?;
                requires.push(clause);
            }
            ClauseKind::Ensures => {
                let clause =
                    parse_clause_pred(&ann.raw, ann.line_no, ann.kind, &scanned.param_names)?;
                ensures.push(clause);
            }
            ClauseKind::Invariant => {
                let clause = parse_clause_pred(&ann.raw, ann.line_no, ann.kind, &all_vars)?;
                invariants.push(clause);
            }
        }
    }

    Ok(ContractSpecBlock {
        fn_name: scanned.fn_name,
        param_names: scanned.param_names,
        slot_names: scanned.slot_names,
        name_to_slot: scanned.name_to_slot,
        requires,
        ensures,
        invariants,
        program,
        clean_nssa_source: scanned.clean_nssa_source,
    })
}

// ============================================================================
// 3. Deterministic Pure `QF_BV` SMT-LIB2 Encoder (`encode_contract_check_smt2`)
// ============================================================================

fn bv64_hex(v: u64) -> String {
    format!("#x{v:016x}")
}

fn eval_const_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
    let sh = u32::try_from(b & 63).unwrap_or(0);
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl(sh),
        ScalarBinOp::Shr => a.wrapping_shr(sh),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
        ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
    }
}

fn smt_scalar_binop(op: ScalarBinOp, a: &str, b: &str) -> String {
    match op {
        ScalarBinOp::Add => format!("(bvadd {a} {b})"),
        ScalarBinOp::Sub => format!("(bvsub {a} {b})"),
        ScalarBinOp::Mul => format!("(bvmul {a} {b})"),
        ScalarBinOp::Band => format!("(bvand {a} {b})"),
        ScalarBinOp::Bor => format!("(bvor {a} {b})"),
        ScalarBinOp::Bxor => format!("(bvxor {a} {b})"),
        ScalarBinOp::Shl => format!("(bvshl {a} (bvand {b} #x000000000000003f))"),
        ScalarBinOp::Shr => format!("(bvlshr {a} (bvand {b} #x000000000000003f))"),
        ScalarBinOp::Eq => format!("(ite (= {a} {b}) #x0000000000000001 #x0000000000000000)"),
        ScalarBinOp::Ne => {
            format!("(ite (not (= {a} {b})) #x0000000000000001 #x0000000000000000)")
        }
        ScalarBinOp::Ult => format!("(ite (bvult {a} {b}) #x0000000000000001 #x0000000000000000)"),
        ScalarBinOp::Ule => format!("(ite (bvule {a} {b}) #x0000000000000001 #x0000000000000000)"),
        ScalarBinOp::Slt => format!("(ite (bvslt {a} {b}) #x0000000000000001 #x0000000000000000)"),
        ScalarBinOp::Sle => format!("(ite (bvsle {a} {b}) #x0000000000000001 #x0000000000000000)"),
    }
}

fn encode_bv_expr(
    expr: &BvExpr,
    var_env: &BTreeMap<String, String>,
    ret_sym: Option<&str>,
) -> Result<String, Z3OracleError> {
    match expr {
        BvExpr::Imm(v) => Ok(bv64_hex(*v)),
        BvExpr::Ret => ret_sym
            .map(str::to_string)
            .ok_or_else(|| Z3OracleError::parse("`ret` is not bound in this SMT context")),
        BvExpr::Var(name) => var_env.get(name).cloned().ok_or_else(|| {
            Z3OracleError::parse(format!("variable `{name}` has no SMT symbol binding"))
        }),
        BvExpr::BinOp { op, lhs, rhs } => {
            let l = encode_bv_expr(lhs, var_env, ret_sym)?;
            let r = encode_bv_expr(rhs, var_env, ret_sym)?;
            let rendered = match op {
                BvBinOp::Add => format!("(bvadd {l} {r})"),
                BvBinOp::Sub => format!("(bvsub {l} {r})"),
                BvBinOp::Mul => format!("(bvmul {l} {r})"),
                BvBinOp::Band => format!("(bvand {l} {r})"),
                BvBinOp::Bor => format!("(bvor {l} {r})"),
                BvBinOp::Bxor => format!("(bvxor {l} {r})"),
                BvBinOp::Shl => format!("(bvshl {l} (bvand {r} #x000000000000003f))"),
                BvBinOp::Shr => format!("(bvlshr {l} (bvand {r} #x000000000000003f))"),
            };
            Ok(rendered)
        }
    }
}

fn encode_bv_pred(
    pred: &BvPred,
    var_env: &BTreeMap<String, String>,
    ret_sym: Option<&str>,
) -> Result<String, Z3OracleError> {
    match pred {
        BvPred::Cmp { op, lhs, rhs } => {
            let l = encode_bv_expr(lhs, var_env, ret_sym)?;
            let r = encode_bv_expr(rhs, var_env, ret_sym)?;
            let rendered = match op {
                BvCmpOp::Eq => format!("(= {l} {r})"),
                BvCmpOp::Ne => format!("(not (= {l} {r}))"),
                BvCmpOp::Ult => format!("(bvult {l} {r})"),
                BvCmpOp::Ule => format!("(bvule {l} {r})"),
                BvCmpOp::Ugt => format!("(bvugt {l} {r})"),
                BvCmpOp::Uge => format!("(bvuge {l} {r})"),
            };
            Ok(rendered)
        }
        BvPred::And(a, b) => Ok(format!(
            "(and {} {})",
            encode_bv_pred(a, var_env, ret_sym)?,
            encode_bv_pred(b, var_env, ret_sym)?
        )),
        BvPred::Or(a, b) => Ok(format!(
            "(or {} {})",
            encode_bv_pred(a, var_env, ret_sym)?,
            encode_bv_pred(b, var_env, ret_sym)?
        )),
        BvPred::Not(inner) => Ok(format!(
            "(not {})",
            encode_bv_pred(inner, var_env, ret_sym)?
        )),
        BvPred::Implies(a, b) => Ok(format!(
            "(=> {} {})",
            encode_bv_pred(a, var_env, ret_sym)?,
            encode_bv_pred(b, var_env, ret_sym)?
        )),
    }
}

#[derive(Clone, Debug)]
struct SymState {
    slots: BTreeMap<usize, String>,
    const_vals: BTreeMap<usize, u64>,
    broken: Option<String>,
}

struct SmtEmitter {
    decls: Vec<String>,
    next_id: usize,
    max_loop_unroll: u64,
}

fn reject_unsupported_qfbv_stmt(stmt: &StoreWorldStmt) -> Result<(), Z3OracleError> {
    match stmt {
        StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => Err(Z3OracleError::new(
            E_Z3_UNSUPPORTED_STMT,
            "memory load/store and call statements are outside the pure scalar QF_BV subset",
        )),
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::IfNz {
            cond: _,
            then_body: _,
            else_body: _,
        }
        | StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body: _,
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ }
        | StoreWorldStmt::Pair(_, _) => Ok(()),
    }
}

impl SmtEmitter {
    fn new(max_loop_unroll: u64) -> Self {
        Self {
            decls: Vec::with_capacity(64),
            next_id: 0,
            max_loop_unroll,
        }
    }

    fn define_bv(&mut self, expr: String) -> Result<String, Z3OracleError> {
        if self.decls.len() >= MAX_SMT_DECLS {
            return Err(Z3OracleError::new(
                E_Z3_IO_LIMIT,
                format!("SMT declaration count exceeds {MAX_SMT_DECLS}"),
            ));
        }
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        let name = format!("s_{id}");
        self.decls
            .push(format!("(define-fun {name} () (_ BitVec 64) {expr})"));
        Ok(name)
    }

    fn define_bool(&mut self, expr: String) -> Result<String, Z3OracleError> {
        if self.decls.len() >= MAX_SMT_DECLS {
            return Err(Z3OracleError::new(
                E_Z3_IO_LIMIT,
                format!("SMT declaration count exceeds {MAX_SMT_DECLS}"),
            ));
        }
        let id = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        let name = format!("b_{id}");
        self.decls
            .push(format!("(define-fun {name} () Bool {expr})"));
        Ok(name)
    }

    fn slot_sym(&self, state: &SymState, slot: usize) -> Result<String, Z3OracleError> {
        state.slots.get(&slot).cloned().ok_or_else(|| {
            Z3OracleError::new(
                E_Z3_UNSUPPORTED_STMT,
                format!("slot {slot} read before symbolic definition"),
            )
        })
    }

    fn encode_binop_stmt(
        &mut self,
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
        state: &mut SymState,
    ) -> Result<(), Z3OracleError> {
        let a = self.slot_sym(state, lhs)?;
        let b = self.slot_sym(state, rhs)?;
        let sym = self.define_bv(smt_scalar_binop(op, &a, &b))?;
        state.slots.insert(dst, sym);
        match (state.const_vals.get(&lhs), state.const_vals.get(&rhs)) {
            (Some(&av), Some(&bv)) => {
                state.const_vals.insert(dst, eval_const_binop(op, av, bv));
            }
            _ => {
                state.const_vals.remove(&dst);
            }
        }
        Ok(())
    }

    fn encode_stmt(
        &mut self,
        stmt: &StoreWorldStmt,
        state: &mut SymState,
    ) -> Result<(), Z3OracleError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(()),
            StoreWorldStmt::SetConst { dst, imm } => {
                let sym = self.define_bv(bv64_hex(*imm))?;
                state.slots.insert(*dst, sym);
                state.const_vals.insert(*dst, *imm);
                Ok(())
            }
            StoreWorldStmt::Copy { dst, src } => {
                let sym = self.slot_sym(state, *src)?;
                state.slots.insert(*dst, sym);
                if let Some(v) = state.const_vals.get(src).copied() {
                    state.const_vals.insert(*dst, v);
                } else {
                    state.const_vals.remove(dst);
                }
                Ok(())
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                self.encode_binop_stmt(*op, *dst, *lhs, *rhs, state)
            }
            StoreWorldStmt::Pair(first, second) => {
                self.encode_stmt(first, state)?;
                if let Some(brk) = state.broken.clone() {
                    let before_second = state.clone();
                    state.broken = None;
                    self.encode_stmt(second, state)?;
                    let after_second = state.clone();
                    self.join_break_guarded_state(&brk, &before_second, &after_second, state)?;
                    state.broken = match after_second.broken {
                        None => Some(brk),
                        Some(after_brk) => {
                            Some(self.define_bool(format!("(or {brk} {after_brk})"))?)
                        }
                    };
                    Ok(())
                } else {
                    self.encode_stmt(second, state)
                }
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => self.encode_if_nz(*cond, then_body, else_body, state),
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => self.encode_for_loop(*count_slot, *iter_slot, body, state),
            StoreWorldStmt::BreakIf { cond_slot } => self.encode_break_if(*cond_slot, state),
            other => {
                reject_unsupported_qfbv_stmt(other)?;
                Ok(())
            }
        }
    }

    fn encode_if_nz(
        &mut self,
        cond: usize,
        then_body: &StoreWorldStmt,
        else_body: &StoreWorldStmt,
        state: &mut SymState,
    ) -> Result<(), Z3OracleError> {
        let cond_sym = self.slot_sym(state, cond)?;
        let cond_bool = self.define_bool(format!("(not (= {cond_sym} #x0000000000000000))"))?;
        let mut then_st = state.clone();
        let mut else_st = state.clone();
        self.encode_stmt(then_body, &mut then_st)?;
        self.encode_stmt(else_body, &mut else_st)?;
        self.join_branch_states(&cond_bool, &then_st, &else_st, state)
    }

    fn join_slot_value(
        &mut self,
        cond_bool: &str,
        slot: usize,
        then_sym: &str,
        else_sym: &str,
        then_consts: &BTreeMap<usize, u64>,
        else_consts: &BTreeMap<usize, u64>,
    ) -> Result<(String, Option<u64>), Z3OracleError> {
        if then_sym == else_sym {
            let same_const = match (then_consts.get(&slot), else_consts.get(&slot)) {
                (Some(&tv), Some(&ev)) if tv == ev => Some(tv),
                _ => None,
            };
            return Ok((then_sym.to_string(), same_const));
        }
        let merged = self.define_bv(format!("(ite {cond_bool} {then_sym} {else_sym})"))?;
        Ok((merged, None))
    }

    fn join_branch_states(
        &mut self,
        cond_bool: &str,
        then_st: &SymState,
        else_st: &SymState,
        out: &mut SymState,
    ) -> Result<(), Z3OracleError> {
        let mut joined_slots = BTreeMap::new();
        let mut joined_consts = BTreeMap::new();
        for (&slot, then_sym) in &then_st.slots {
            let Some(else_sym) = else_st.slots.get(&slot) else {
                continue;
            };
            let (sym, cval) = self.join_slot_value(
                cond_bool,
                slot,
                then_sym,
                else_sym,
                &then_st.const_vals,
                &else_st.const_vals,
            )?;
            joined_slots.insert(slot, sym);
            if let Some(v) = cval {
                joined_consts.insert(slot, v);
            }
        }
        out.slots = joined_slots;
        out.const_vals = joined_consts;
        out.broken = match (&then_st.broken, &else_st.broken) {
            (None, None) => None,
            (Some(tb), Some(eb)) if tb == eb => Some(tb.clone()),
            (tb, eb) => {
                let t_expr = tb.as_deref().unwrap_or("false");
                let e_expr = eb.as_deref().unwrap_or("false");
                Some(self.define_bool(format!("(ite {cond_bool} {t_expr} {e_expr})"))?)
            }
        };
        Ok(())
    }

    fn join_break_guarded_state(
        &mut self,
        brk_bool: &str,
        before_st: &SymState,
        after_st: &SymState,
        out: &mut SymState,
    ) -> Result<(), Z3OracleError> {
        let mut joined_slots = BTreeMap::new();
        let mut joined_consts = BTreeMap::new();
        for (&slot, before_sym) in &before_st.slots {
            if let Some(after_sym) = after_st.slots.get(&slot) {
                let (sym, cval) = self.join_slot_value(
                    brk_bool,
                    slot,
                    before_sym,
                    after_sym,
                    &before_st.const_vals,
                    &after_st.const_vals,
                )?;
                joined_slots.insert(slot, sym);
                if let Some(v) = cval {
                    joined_consts.insert(slot, v);
                }
            } else {
                joined_slots.insert(slot, before_sym.clone());
                if let Some(&v) = before_st.const_vals.get(&slot) {
                    joined_consts.insert(slot, v);
                }
            }
        }
        for (&slot, after_sym) in &after_st.slots {
            if !before_st.slots.contains_key(&slot) {
                joined_slots.insert(slot, after_sym.clone());
                if let Some(&v) = after_st.const_vals.get(&slot) {
                    joined_consts.insert(slot, v);
                }
            }
        }
        out.slots = joined_slots;
        out.const_vals = joined_consts;
        Ok(())
    }

    fn encode_break_if(
        &mut self,
        cond_slot: usize,
        state: &mut SymState,
    ) -> Result<(), Z3OracleError> {
        let cond_sym = self.slot_sym(state, cond_slot)?;
        let fired = format!("(not (= {cond_sym} #x0000000000000000))");
        let next_broken = match &state.broken {
            Some(prev) => self.define_bool(format!("(or {prev} {fired})"))?,
            None => self.define_bool(fired)?,
        };
        state.broken = Some(next_broken);
        Ok(())
    }

    fn encode_for_loop(
        &mut self,
        count_slot: usize,
        iter_slot: usize,
        body: &StoreWorldStmt,
        state: &mut SymState,
    ) -> Result<(), Z3OracleError> {
        let Some(&trip_count) = state.const_vals.get(&count_slot) else {
            return Err(Z3OracleError::new(
                E_Z3_UNSUPPORTED_STMT,
                "symbolic `for` trip count requires `synthesize_loop_hints_with_z3`",
            ));
        };
        if trip_count > self.max_loop_unroll {
            return Err(Z3OracleError::new(
                E_Z3_UNSUPPORTED_STMT,
                format!(
                    "loop trip count {trip_count} exceeds max_loop_unroll ({})",
                    self.max_loop_unroll
                ),
            ));
        }
        let outer_broken = state.broken.take();
        let zero_sym = self.define_bv(bv64_hex(0))?;
        state.slots.insert(iter_slot, zero_sym);
        state.const_vals.insert(iter_slot, 0);
        let mut loop_broken: Option<String> = None;
        for step in 0..trip_count {
            let before = state.clone();
            let iter_sym = self.define_bv(bv64_hex(step))?;
            state.slots.insert(iter_slot, iter_sym);
            state.const_vals.insert(iter_slot, step);
            state.broken = None;
            self.encode_stmt(body, state)?;
            let iter_broken = state.broken.take();
            let next_step = step.wrapping_add(1);
            let next_iter_sym = self.define_bv(bv64_hex(next_step))?;
            if let Some(ref ib) = iter_broken {
                let cur_iter_sym = self.slot_sym(state, iter_slot)?;
                let post_iter_sym =
                    self.define_bv(format!("(ite {ib} {cur_iter_sym} {next_iter_sym})"))?;
                state.slots.insert(iter_slot, post_iter_sym);
                state.const_vals.remove(&iter_slot);
            } else {
                state.slots.insert(iter_slot, next_iter_sym);
                state.const_vals.insert(iter_slot, next_step);
            }
            if let Some(ref prev_brk) = loop_broken {
                let after = state.clone();
                self.join_break_guarded_state(prev_brk, &before, &after, state)?;
            }
            loop_broken = match (loop_broken, iter_broken) {
                (None, None) => None,
                (Some(pb), None) => Some(pb),
                (None, Some(ib)) => Some(ib),
                (Some(pb), Some(ib)) => Some(self.define_bool(format!("(or {pb} {ib})"))?),
            };
        }
        state.broken = outer_broken;
        Ok(())
    }
}

fn append_contract_assertions(
    smt2: &mut String,
    spec: &ContractSpecBlock,
    ensures_clauses: &[&ContractClause],
    var_env: &BTreeMap<String, String>,
    param_symbols: &[(String, String)],
) -> Result<(), Z3OracleError> {
    emit_entry_pre_bounds(smt2, spec, param_symbols);
    for req in &spec.requires {
        let pred_smt = encode_bv_pred(&req.pred, var_env, None)?;
        let _ = writeln!(smt2, "(assert {pred_smt})");
    }
    let mut ens_exprs = Vec::with_capacity(ensures_clauses.len());
    for ens in ensures_clauses {
        ens_exprs.push(encode_bv_pred(&ens.pred, var_env, Some("ret_val"))?);
    }
    let combined_ens = if ens_exprs.len() == 1 {
        ens_exprs[0].clone()
    } else {
        format!("(and {})", ens_exprs.join(" "))
    };
    let _ = writeln!(smt2, "(assert (not {combined_ens}))");
    let _ = writeln!(smt2, "(check-sat)");
    let query_vars: Vec<&str> = param_symbols
        .iter()
        .map(|(_, sym)| sym.as_str())
        .chain(std::iter::once("ret_val"))
        .collect();
    let _ = writeln!(smt2, "(get-value ({}))", query_vars.join(" "));
    Ok(())
}

fn encode_contract_for_clauses(
    spec: &ContractSpecBlock,
    ensures_clauses: &[&ContractClause],
    max_loop_unroll: u64,
) -> Result<EncodedSmtQuery, Z3OracleError> {
    if ensures_clauses.is_empty() {
        return Err(Z3OracleError::parse(
            "contract block requires at least one `@ensures` clause",
        ));
    }
    let mut emitter = SmtEmitter::new(max_loop_unroll);
    let mut state = SymState {
        slots: BTreeMap::new(),
        const_vals: BTreeMap::new(),
        broken: None,
    };
    let mut param_symbols = Vec::with_capacity(spec.param_names.len());
    let mut var_env = BTreeMap::new();
    let mut smt2 = String::with_capacity(1024);
    let _ = writeln!(smt2, "(set-logic QF_BV)");
    let _ = writeln!(smt2, "(set-option :produce-models true)");
    for (slot, pname) in spec.param_names.iter().enumerate() {
        let sym = format!("p_{slot}");
        let _ = writeln!(smt2, "(declare-const {sym} (_ BitVec 64))");
        state.slots.insert(slot, sym.clone());
        var_env.insert(pname.clone(), sym.clone());
        param_symbols.push((pname.clone(), sym));
    }
    emitter.encode_stmt(spec.program.body(), &mut state)?;
    for decl in &emitter.decls {
        let _ = writeln!(smt2, "{decl}");
    }
    let ret_sym = emitter.slot_sym(&state, spec.program.ret_slot())?;
    let _ = writeln!(smt2, "(define-fun ret_val () (_ BitVec 64) {ret_sym})");
    append_contract_assertions(&mut smt2, spec, ensures_clauses, &var_env, &param_symbols)?;
    if smt2.len() > MAX_Z3_IO_BYTES {
        return Err(Z3OracleError::new(
            E_Z3_IO_LIMIT,
            format!("encoded SMT-LIB2 query exceeds {MAX_Z3_IO_BYTES} bytes"),
        ));
    }
    let ssa_blake3 = spec.program.ssa_blake3().to_string();
    let query_blake3 = compute_query_blake3(&ssa_blake3, smt2.as_bytes());
    Ok(EncodedSmtQuery {
        fn_name: spec.fn_name.clone(),
        ssa_blake3,
        query_blake3,
        smt2,
        param_symbols,
        checked_clauses: ensures_clauses.len(),
    })
}

fn emit_entry_pre_bounds(
    smt2: &mut String,
    spec: &ContractSpecBlock,
    param_symbols: &[(String, String)],
) {
    for &(slot, lo, hi) in &spec.program.entry_pre().arg_bounds {
        if let Some((_, sym)) = param_symbols.get(slot) {
            let _ = writeln!(
                smt2,
                "(assert (and (bvuge {sym} {}) (bvule {sym} {})))",
                bv64_hex(lo),
                bv64_hex(hi)
            );
        }
    }
}

/// Deterministically encode a `ContractSpecBlock` into a self-contained `QF_BV` SMT-LIB2 query.
pub fn encode_contract_check_smt2(
    spec: &ContractSpecBlock,
) -> Result<EncodedSmtQuery, Z3OracleError> {
    let refs: Vec<&ContractClause> = spec.ensures.iter().collect();
    encode_contract_for_clauses(spec, &refs, DEFAULT_MAX_LOOP_UNROLL)
}

// ============================================================================
// 4. Zero-Hardcoded-Path Z3 Discovery & Bounded Subprocess Execution
// ============================================================================

fn is_executable_file(path: &Path) -> bool {
    path.is_file()
}

fn verus_sibling_z3(verus_bin: &Path) -> Option<PathBuf> {
    if !is_executable_file(verus_bin) {
        return None;
    }
    if let Some(candidate) = verus_bin
        .parent()
        .and_then(Path::parent)
        .map(|root| root.join("libexec").join("verus").join("z3"))
    {
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    if let Ok(canon) = std::fs::canonicalize(verus_bin) {
        if let Some(candidate) = canon
            .parent()
            .and_then(Path::parent)
            .map(|root| root.join("libexec").join("verus").join("z3"))
        {
            if is_executable_file(&candidate) {
                return Some(candidate);
            }
        }
    }
    None
}

/// Pure deterministic `z3` path resolver (explicit -> `NOBLE_Z3_BIN` -> `VERUS_Z3_PATH` -> `PATH`
/// `z3` -> `PATH` `verus` -> `../libexec/verus/z3`).
pub fn resolve_z3_binary_with_env(
    explicit: Option<&Path>,
    noble_z3_bin: Option<&str>,
    verus_z3_path: Option<&str>,
    path_env: Option<&str>,
) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return is_executable_file(p).then(|| p.to_path_buf());
    }
    for env_candidate in [noble_z3_bin, verus_z3_path].into_iter().flatten() {
        let trimmed = env_candidate.trim();
        if !trimmed.is_empty() {
            let candidate = PathBuf::from(trimmed);
            if is_executable_file(&candidate) {
                return Some(candidate);
            }
        }
    }
    if let Some(path_str) = path_env {
        for dir in env::split_paths(path_str) {
            let candidate = dir.join("z3");
            if is_executable_file(&candidate) {
                return Some(candidate);
            }
        }
        for dir in env::split_paths(path_str) {
            if let Some(candidate) = verus_sibling_z3(&dir.join("verus")) {
                return Some(candidate);
            }
        }
    }
    None
}

/// Discover a `z3` binary via `config.z3_bin` -> `NOBLE_Z3_BIN` -> `VERUS_Z3_PATH` -> `PATH`.
pub fn discover_z3_binary(config: &Z3OracleConfig) -> Option<PathBuf> {
    let noble_env = env::var("NOBLE_Z3_BIN").ok();
    let verus_env = env::var("VERUS_Z3_PATH").ok();
    let path_env = env::var("PATH").ok();
    resolve_z3_binary_with_env(
        config.z3_bin.as_deref(),
        noble_env.as_deref(),
        verus_env.as_deref(),
        path_env.as_deref(),
    )
}

enum RawZ3Exec {
    Completed {
        stdout: String,
        stderr: String,
        exit_ok: bool,
    },
    TimedOut,
    OutputLimitExceeded,
    SpawnFailed(String),
}

fn read_capped_stream<R: Read>(mut reader: R, max_bytes: usize) -> Result<Vec<u8>, bool> {
    let limit = u64::try_from(max_bytes.saturating_add(1)).unwrap_or(u64::MAX);
    let mut buf = Vec::new();
    let mut limited = reader.by_ref().take(limit);
    let _ = limited.read_to_end(&mut buf);
    if buf.len() > max_bytes {
        return Err(true);
    }
    Ok(buf)
}

fn wait_with_deadline(child: &mut Child, deadline: Instant) -> Result<bool, String> {
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return Ok(status.success()),
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err("timeout".to_string());
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(e.to_string());
            }
        }
    }
}

fn exec_z3_smt2(z3_bin: &Path, smt2: &str, config: &Z3OracleConfig) -> RawZ3Exec {
    let max_io = config.effective_max_io_bytes();
    if smt2.len() > max_io {
        return RawZ3Exec::OutputLimitExceeded;
    }
    let timeout_secs = config.effective_timeout_secs();
    let mut child = match Command::new(z3_bin)
        .args(["-smt2", &format!("-T:{timeout_secs}"), "-in"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => return RawZ3Exec::SpawnFailed(e.to_string()),
    };

    // Spawn bounded stdout/stderr drain threads BEFORE writing stdin to prevent >64 KiB pipe
    // buffer deadlocks when Z3 emits diagnostics or incremental output while reading input.
    let stdout_pipe = child.stdout.take();
    let stderr_pipe = child.stderr.take();
    let out_handle = thread::spawn(move || match stdout_pipe {
        Some(r) => read_capped_stream(r, max_io),
        None => Ok(Vec::new()),
    });
    let err_handle = thread::spawn(move || match stderr_pipe {
        Some(r) => read_capped_stream(r, max_io),
        None => Ok(Vec::new()),
    });

    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(smt2.as_bytes());
    }

    let deadline = Instant::now() + Duration::from_secs(timeout_secs.saturating_add(2));
    let wait_res = wait_with_deadline(&mut child, deadline);
    let out_res = out_handle.join().unwrap_or(Ok(Vec::new()));
    let err_res = err_handle.join().unwrap_or(Ok(Vec::new()));

    match wait_res {
        Err(ref tag) if tag == "timeout" => RawZ3Exec::TimedOut,
        Err(e) => RawZ3Exec::SpawnFailed(e),
        Ok(exit_ok) => match (out_res, err_res) {
            (Ok(out_bytes), Ok(err_bytes)) => RawZ3Exec::Completed {
                stdout: String::from_utf8_lossy(&out_bytes).into_owned(),
                stderr: String::from_utf8_lossy(&err_bytes).into_owned(),
                exit_ok,
            },
            _ => RawZ3Exec::OutputLimitExceeded,
        },
    }
}

// ============================================================================
// 5. SMT-LIB2 `(get-value ...)` Model Extractor & Lean 4.35 Hint Renderer
// ============================================================================

fn parse_smt_bv64(raw: &str) -> Result<u64, Z3OracleError> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed.strip_prefix("#x") {
        return u64::from_str_radix(hex, 16)
            .map_err(|_| Z3OracleError::new(E_Z3_MODEL_PARSE, format!("bad #x bv64 `{trimmed}`")));
    }
    if let Some(bin) = trimmed.strip_prefix("#b") {
        return u64::from_str_radix(bin, 2)
            .map_err(|_| Z3OracleError::new(E_Z3_MODEL_PARSE, format!("bad #b bv64 `{trimmed}`")));
    }
    if let Some(inner) = trimmed
        .strip_prefix("(_ bv")
        .and_then(|s| s.strip_suffix(" 64)"))
    {
        return inner.trim().parse::<u64>().map_err(|_| {
            Z3OracleError::new(E_Z3_MODEL_PARSE, format!("bad indexed bv64 `{trimmed}`"))
        });
    }
    Err(Z3OracleError::new(
        E_Z3_MODEL_PARSE,
        format!("unrecognized SMT-LIB2 bitvector value `{trimmed}`"),
    ))
}

fn parse_get_value_pairs(text: &str) -> Result<BTreeMap<String, u64>, Z3OracleError> {
    let mut pairs = BTreeMap::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'(' {
            let next = i.saturating_add(1);
            if next < bytes.len() && bytes[next] != b'(' && bytes[next] != b'_' {
                if let Some((sym, val, end)) = parse_one_binding(text, next)? {
                    pairs.insert(sym, val);
                    i = end;
                    continue;
                }
            }
        }
        i = i.saturating_add(1);
    }
    Ok(pairs)
}

fn parse_one_binding(
    text: &str,
    start: usize,
) -> Result<Option<(String, u64, usize)>, Z3OracleError> {
    let mut depth = 1usize;
    let mut end = start;
    for (rel, ch) in text[start..].char_indices() {
        match ch {
            '(' => depth = depth.saturating_add(1),
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    end = start.saturating_add(rel);
                    break;
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Ok(None);
    }
    let inner = text[start..end].trim();
    let Some(ws) = inner.find(|c: char| c.is_ascii_whitespace()) else {
        return Ok(None);
    };
    let sym = inner[..ws].trim();
    let val_str = inner[ws..].trim();
    if sym.is_empty() || val_str.is_empty() || sym == "error" {
        return Ok(None);
    }
    let val = parse_smt_bv64(val_str)?;
    Ok(Some((sym.to_string(), val, end.saturating_add(1))))
}

fn map_model_bindings(
    raw_pairs: &BTreeMap<String, u64>,
    symbol_map: &[(String, String)],
) -> BTreeMap<String, u64> {
    let mut out = BTreeMap::new();
    for (user_name, smt_sym) in symbol_map {
        if let Some(&val) = raw_pairs.get(smt_sym) {
            out.insert(user_name.clone(), val);
        }
    }
    if let Some(&ret_v) = raw_pairs.get("ret_val") {
        out.insert("ret".to_string(), ret_v);
    }
    out
}

fn lean_var_ident(var_name: &str) -> String {
    let raw = var_name.trim_start_matches('%');
    let mut sanitized = String::with_capacity(raw.len().saturating_add(2));
    if raw
        .as_bytes()
        .first()
        .is_none_or(|b| !(b.is_ascii_alphabetic() || *b == b'_'))
    {
        sanitized.push_str("v_");
    }
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            sanitized.push(ch);
        } else {
            sanitized.push('_');
        }
    }
    sanitized
}

fn render_lean_expr(expr: &BvExpr) -> String {
    match expr {
        BvExpr::Var(name) => lean_var_ident(name),
        BvExpr::Ret => "ret".to_string(),
        BvExpr::Imm(v) => format!("({v}#64 : BitVec 64)"),
        BvExpr::BinOp { op, lhs, rhs } => {
            let l = render_lean_expr(lhs);
            let r = render_lean_expr(rhs);
            match op {
                BvBinOp::Add => format!("({l} + {r})"),
                BvBinOp::Sub => format!("({l} - {r})"),
                BvBinOp::Mul => format!("({l} * {r})"),
                BvBinOp::Band => format!("({l} &&& {r})"),
                BvBinOp::Bor => format!("({l} ||| {r})"),
                BvBinOp::Bxor => format!("({l} ^^^ {r})"),
                BvBinOp::Shl => format!("({l} <<< ({r}.toNat % 64))"),
                BvBinOp::Shr => format!("({l} >>> ({r}.toNat % 64))"),
            }
        }
    }
}

fn render_lean_pred(pred: &BvPred) -> String {
    match pred {
        BvPred::Cmp { op, lhs, rhs } => {
            let l = render_lean_expr(lhs);
            let r = render_lean_expr(rhs);
            match op {
                BvCmpOp::Eq => format!("({l} = {r})"),
                BvCmpOp::Ne => format!("({l} ≠ {r})"),
                BvCmpOp::Ult => format!("(BitVec.ult {l} {r} = true)"),
                BvCmpOp::Ule => format!("(BitVec.ule {l} {r} = true)"),
                BvCmpOp::Ugt => format!("(BitVec.ult {r} {l} = true)"),
                BvCmpOp::Uge => format!("(BitVec.ule {r} {l} = true)"),
            }
        }
        BvPred::And(a, b) => format!("({} ∧ {})", render_lean_pred(a), render_lean_pred(b)),
        BvPred::Or(a, b) => format!("({} ∨ {})", render_lean_pred(a), render_lean_pred(b)),
        BvPred::Not(a) => format!("(¬ {})", render_lean_pred(a)),
        BvPred::Implies(a, b) => format!("({} → {})", render_lean_pred(a), render_lean_pred(b)),
    }
}

fn build_lean_hint_skeleton(spec: &ContractSpecBlock) -> String {
    let mut out = String::with_capacity(512);
    let _ = writeln!(
        out,
        "-- UNTRUSTED Z3 QF_BV HINT SKELETON ONLY (0 TCB TRUST; NOT ADMITTED)"
    );
    let _ = writeln!(
        out,
        "-- Independent Lean 4.35 + nanoda_bin (8 MiB) + con-ron + leanchecker-paranoid required."
    );
    let _ = writeln!(out, "import NobleBaseDefs");
    let _ = writeln!(out, "import X86_64StoreWorldSem");
    let _ = writeln!(out, "import NobleNativeRefineExt4");
    let _ = writeln!(out);
    let _ = write!(out, "theorem hint_{}_contract", spec.fn_name);
    for p in &spec.param_names {
        let ident = lean_var_ident(p);
        let _ = write!(out, " ({ident} : BitVec 64)");
    }
    let _ = writeln!(out, " (ret : BitVec 64)");
    for (idx, req) in spec.requires.iter().enumerate() {
        let _ = writeln!(out, "    (hreq_{idx} : {})", render_lean_pred(&req.pred));
    }
    let goal = spec
        .ensures
        .iter()
        .map(|c| render_lean_pred(&c.pred))
        .collect::<Vec<_>>()
        .join(" ∧ ");
    let _ = writeln!(out, "    (hsem : True) : {goal} := by");
    let _ = writeln!(
        out,
        "  -- UNTRUSTED HINT: replace with pure kernel-checked Lean 4.35 proof"
    );
    let _ = writeln!(out, "  -- (zero sorryAx, zero bv_decide / native axioms)");
    out
}

enum ParsedZ3Response {
    Unsat,
    Sat(BTreeMap<String, u64>),
    Unknown(String),
}

fn interpret_z3_exec(exec: RawZ3Exec) -> ParsedZ3Response {
    match exec {
        RawZ3Exec::TimedOut => ParsedZ3Response::Unknown("z3 wall-clock timeout".to_string()),
        RawZ3Exec::OutputLimitExceeded => {
            ParsedZ3Response::Unknown("z3 I/O exceeded MAX_Z3_IO_BYTES".to_string())
        }
        RawZ3Exec::SpawnFailed(msg) => {
            ParsedZ3Response::Unknown(format!("failed to execute z3: {msg}"))
        }
        RawZ3Exec::Completed {
            stdout,
            stderr,
            exit_ok,
        } => parse_z3_stdout(&stdout, &stderr, exit_ok),
    }
}

fn parse_z3_stdout(stdout: &str, stderr: &str, exit_ok: bool) -> ParsedZ3Response {
    let mut lines = stdout.lines().map(str::trim).filter(|l| !l.is_empty());
    let Some(first) = lines.next() else {
        let detail = if stderr.trim().is_empty() {
            "empty z3 output".to_string()
        } else {
            format!("z3 error: {}", stderr.trim())
        };
        return ParsedZ3Response::Unknown(detail);
    };
    match first {
        "unsat" => {
            if exit_ok || stderr.trim().is_empty() {
                ParsedZ3Response::Unsat
            } else {
                ParsedZ3Response::Unknown(format!(
                    "z3 exited non-zero after unsat: {}",
                    stderr.trim()
                ))
            }
        }
        "sat" => {
            let rest: String = lines.collect::<Vec<_>>().join(" ");
            match parse_get_value_pairs(&rest) {
                Ok(pairs) if !pairs.is_empty() => ParsedZ3Response::Sat(pairs),
                Ok(_) => {
                    ParsedZ3Response::Unknown("z3 returned sat without model values".to_string())
                }
                Err(e) => ParsedZ3Response::Unknown(e.to_string()),
            }
        }
        "unknown" => ParsedZ3Response::Unknown("z3 returned unknown".to_string()),
        other => ParsedZ3Response::Unknown(format!("unexpected z3 response `{other}`")),
    }
}

fn pinpoint_failing_clause(
    spec: &ContractSpecBlock,
    z3_bin: &Path,
    config: &Z3OracleConfig,
    fallback_bindings: BTreeMap<String, u64>,
) -> Z3OracleVerdict {
    if spec.ensures.len() == 1 {
        return Z3OracleVerdict::Counterexample {
            bindings: fallback_bindings,
            failing_clause: spec.ensures[0].raw.clone(),
        };
    }
    for clause in &spec.ensures {
        if let Ok(q) = encode_contract_for_clauses(spec, &[clause], config.max_loop_unroll) {
            if let ParsedZ3Response::Sat(raw) =
                interpret_z3_exec(exec_z3_smt2(z3_bin, &q.smt2, config))
            {
                return Z3OracleVerdict::Counterexample {
                    bindings: map_model_bindings(&raw, &q.param_symbols),
                    failing_clause: clause.raw.clone(),
                };
            }
        }
    }
    Z3OracleVerdict::Counterexample {
        bindings: fallback_bindings,
        failing_clause: spec.ensures[0].raw.clone(),
    }
}

/// Run the untrusted Z3 `QF_BV` contract oracle against a parsed `ContractSpecBlock`.
///
/// Always seals `trusted: false`, `admitted: false`, and `execution_admitted: false`.
pub fn run_z3_contract_oracle(
    spec: &ContractSpecBlock,
    config: &Z3OracleConfig,
) -> Result<Z3ContractOracleReport, Z3OracleError> {
    let refs: Vec<&ContractClause> = spec.ensures.iter().collect();
    let query = encode_contract_for_clauses(spec, &refs, config.max_loop_unroll)?;
    let Some(z3_bin) = discover_z3_binary(config) else {
        return Ok(Z3ContractOracleReport::seal(
            query,
            Z3OracleVerdict::SolverUnavailable {
                searched: Z3_SEARCH_ORDER_DESC,
            },
        ));
    };
    let verdict = match interpret_z3_exec(exec_z3_smt2(&z3_bin, &query.smt2, config)) {
        ParsedZ3Response::Unsat => Z3OracleVerdict::UnsatHintOnly {
            checked_clauses: query.checked_clauses,
            lean_hint_skeleton: build_lean_hint_skeleton(spec),
        },
        ParsedZ3Response::Sat(raw_pairs) => {
            let bindings = map_model_bindings(&raw_pairs, &query.param_symbols);
            pinpoint_failing_clause(spec, &z3_bin, config, bindings)
        }
        ParsedZ3Response::Unknown(reason) => Z3OracleVerdict::Unknown { reason },
    };
    Ok(Z3ContractOracleReport::seal(query, verdict))
}

// ============================================================================
// 6. Bounded Linear Loop-Invariant & Bound Hint Synthesizer
// ============================================================================

enum LoopBoundSource {
    Const(u64),
    Param {
        slot: usize,
        var_name: String,
    },
    PreLoopLocal {
        var_name: String,
        smt_sym: String,
        pre_decls: Vec<String>,
    },
}

impl LoopBoundSource {
    const fn bound_const(&self) -> Option<u64> {
        match self {
            Self::Const(n) => Some(*n),
            Self::Param {
                slot: _,
                var_name: _,
            }
            | Self::PreLoopLocal {
                var_name: _,
                smt_sym: _,
                pre_decls: _,
            } => None,
        }
    }

    fn smt_expr(&self) -> String {
        match self {
            Self::Const(n) => bv64_hex(*n),
            Self::Param { slot, var_name: _ } => format!("p_{slot}"),
            Self::PreLoopLocal {
                var_name: _,
                smt_sym,
                pre_decls: _,
            } => smt_sym.clone(),
        }
    }

    fn symbolic_var_name(&self) -> Option<&str> {
        match self {
            Self::Const(_) => None,
            Self::Param { slot: _, var_name }
            | Self::PreLoopLocal {
                var_name,
                smt_sym: _,
                pre_decls: _,
            } => Some(var_name.as_str()),
        }
    }
}

struct LinearLoopShape {
    acc_var: String,
    iter_var: String,
    init_const: u64,
    step_const: u64,
    bound: LoopBoundSource,
}

fn flatten_top_stmts<'a>(stmt: &'a StoreWorldStmt, out: &mut Vec<&'a StoreWorldStmt>) {
    match stmt {
        StoreWorldStmt::Pair(a, b) => {
            flatten_top_stmts(a, out);
            flatten_top_stmts(b, out);
        }
        other => out.push(other),
    }
}

fn extract_step_from_loop_body(
    body: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
    count_slot: usize,
    iter_slot: usize,
    num_params: usize,
) -> Option<(usize, u64)> {
    let mut flat = Vec::new();
    flatten_top_stmts(body, &mut flat);
    let mut local_consts = consts.clone();
    let mut body_const_defs: Vec<usize> = Vec::new();
    let mut step_slot_used: Option<usize> = None;
    let mut pending_add: Option<(usize, usize, usize)> = None;
    let mut found_acc: Option<(usize, u64)> = None;

    for stmt in flat {
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, imm } => {
                if found_acc.is_some()
                    || pending_add.is_some()
                    || *dst == count_slot
                    || *dst == iter_slot
                    || *dst < num_params
                    || consts.contains_key(dst)
                {
                    return None;
                }
                body_const_defs.push(*dst);
                local_consts.insert(*dst, *imm);
            }
            StoreWorldStmt::BinOp {
                op: ScalarBinOp::Add,
                dst,
                lhs,
                rhs,
            } => {
                if found_acc.is_some() || pending_add.is_some() || *lhs == *rhs {
                    return None;
                }
                if *dst == *lhs {
                    let &k = local_consts.get(rhs)?;
                    step_slot_used = Some(*rhs);
                    found_acc = Some((*dst, k));
                } else if *dst == *rhs {
                    let &k = local_consts.get(lhs)?;
                    step_slot_used = Some(*lhs);
                    found_acc = Some((*dst, k));
                } else {
                    pending_add = Some((*dst, *lhs, *rhs));
                }
            }
            StoreWorldStmt::Copy { dst, src } => {
                if found_acc.is_some() {
                    return None;
                }
                let (tmp, lhs, rhs) = pending_add.take()?;
                if *src != tmp {
                    return None;
                }
                if *dst == lhs {
                    let &k = local_consts.get(&rhs)?;
                    step_slot_used = Some(rhs);
                    found_acc = Some((lhs, k));
                } else if *dst == rhs {
                    let &k = local_consts.get(&lhs)?;
                    step_slot_used = Some(lhs);
                    found_acc = Some((rhs, k));
                } else {
                    return None;
                }
            }
            StoreWorldStmt::BinOp {
                op: _,
                dst: _,
                lhs: _,
                rhs: _,
            }
            | StoreWorldStmt::IfNz {
                cond: _,
                then_body: _,
                else_body: _,
            }
            | StoreWorldStmt::ForLoop {
                count_slot: _,
                iter_slot: _,
                body: _,
            }
            | StoreWorldStmt::BreakIf { cond_slot: _ }
            | StoreWorldStmt::Load {
                rc: _,
                width: _,
                dst: _,
                base: _,
                idx: _,
            }
            | StoreWorldStmt::LoadBE {
                rc: _,
                width: _,
                dst: _,
                base: _,
                idx: _,
            }
            | StoreWorldStmt::Store {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | StoreWorldStmt::StoreBE {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | StoreWorldStmt::Call {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | StoreWorldStmt::CallSW {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | StoreWorldStmt::Pair(_, _) => return None,
        }
    }

    if pending_add.is_some() {
        return None;
    }
    let (acc_slot, step_const) = found_acc?;
    if acc_slot == iter_slot || acc_slot == count_slot {
        return None;
    }
    if !body_const_defs.iter().all(|s| {
        Some(*s) == step_slot_used
            && *s != acc_slot
            && *s != iter_slot
            && *s != count_slot
            && *s >= num_params
    }) {
        return None;
    }
    Some((acc_slot, step_const))
}

fn resolve_loop_bound_source(
    spec: &ContractSpecBlock,
    count_slot: usize,
    consts: &BTreeMap<usize, u64>,
    pre_stmts: &[&StoreWorldStmt],
    max_loop_unroll: u64,
) -> Result<LoopBoundSource, Z3OracleError> {
    if let Some(&n) = consts.get(&count_slot) {
        return Ok(LoopBoundSource::Const(n));
    }
    if let Some(pname) = spec.param_names.get(count_slot) {
        return Ok(LoopBoundSource::Param {
            slot: count_slot,
            var_name: pname.clone(),
        });
    }
    let mut emitter = SmtEmitter::new(max_loop_unroll);
    let mut state = SymState {
        slots: BTreeMap::new(),
        const_vals: BTreeMap::new(),
        broken: None,
    };
    for (slot, _) in spec.param_names.iter().enumerate() {
        state.slots.insert(slot, format!("p_{slot}"));
    }
    for &stmt in pre_stmts {
        emitter.encode_stmt(stmt, &mut state).map_err(|_| {
            Z3OracleError::new(
                E_Z3_UNSUPPORTED_STMT,
                "non-parameter loop trip-count local cannot be resolved from pure QF_BV pre-loop state",
            )
        })?;
    }
    let smt_sym = emitter.slot_sym(&state, count_slot).map_err(|_| {
        Z3OracleError::new(
            E_Z3_UNSUPPORTED_STMT,
            "non-parameter loop trip-count local has no symbolic pre-loop definition",
        )
    })?;
    let var_name = spec
        .slot_names
        .get(&count_slot)
        .cloned()
        .unwrap_or_else(|| format!("%slot_{count_slot}"));
    Ok(LoopBoundSource::PreLoopLocal {
        var_name,
        smt_sym,
        pre_decls: emitter.decls,
    })
}

fn build_linear_loop_shape(
    spec: &ContractSpecBlock,
    count_slot: usize,
    iter_slot: usize,
    body: &StoreWorldStmt,
    consts: &BTreeMap<usize, u64>,
    pre_stmts: &[&StoreWorldStmt],
    max_loop_unroll: u64,
) -> Result<LinearLoopShape, Z3OracleError> {
    let (acc_slot, step_const) =
        extract_step_from_loop_body(body, consts, count_slot, iter_slot, spec.param_names.len())
            .ok_or_else(|| {
                Z3OracleError::new(
                    E_Z3_UNSUPPORTED_STMT,
                    "loop body is not a pure linear constant-step accumulation (`%acc = i64.add %acc, %step`)",
                )
            })?;
    if spec.program.ret_slot() != acc_slot {
        return Err(Z3OracleError::new(
            E_Z3_UNSUPPORTED_STMT,
            format!(
                "function return slot ({}) must match linear loop accumulator slot ({acc_slot})",
                spec.program.ret_slot()
            ),
        ));
    }
    let init_const = consts.get(&acc_slot).copied().ok_or_else(|| {
        Z3OracleError::new(
            E_Z3_UNSUPPORTED_STMT,
            "linear accumulator must have a statically known constant initializer",
        )
    })?;
    let bound = resolve_loop_bound_source(spec, count_slot, consts, pre_stmts, max_loop_unroll)?;
    let acc_var = spec
        .slot_names
        .get(&acc_slot)
        .cloned()
        .unwrap_or_else(|| format!("%slot_{acc_slot}"));
    let iter_var = spec
        .slot_names
        .get(&iter_slot)
        .cloned()
        .unwrap_or_else(|| format!("%slot_{iter_slot}"));
    Ok(LinearLoopShape {
        acc_var,
        iter_var,
        init_const,
        step_const,
        bound,
    })
}

fn extract_linear_loop(
    spec: &ContractSpecBlock,
    max_loop_unroll: u64,
) -> Result<LinearLoopShape, Z3OracleError> {
    let mut flat = Vec::new();
    flatten_top_stmts(spec.program.body(), &mut flat);
    let mut consts: BTreeMap<usize, u64> = BTreeMap::new();
    let mut pre_stmts: Vec<&StoreWorldStmt> = Vec::new();
    let mut found_loop: Option<(usize, usize, &StoreWorldStmt)> = None;
    for stmt in flat {
        if found_loop.is_some() {
            match stmt {
                StoreWorldStmt::Nop => continue,
                StoreWorldStmt::ForLoop {
                    count_slot: _,
                    iter_slot: _,
                    body: _,
                } => {
                    return Err(Z3OracleError::new(
                        E_Z3_UNSUPPORTED_STMT,
                        "multiple `for` loops are not supported by linear loop extractor",
                    ));
                }
                StoreWorldStmt::SetConst { dst: _, imm: _ }
                | StoreWorldStmt::Copy { dst: _, src: _ }
                | StoreWorldStmt::BinOp {
                    op: _,
                    dst: _,
                    lhs: _,
                    rhs: _,
                }
                | StoreWorldStmt::Load {
                    rc: _,
                    width: _,
                    dst: _,
                    base: _,
                    idx: _,
                }
                | StoreWorldStmt::LoadBE {
                    rc: _,
                    width: _,
                    dst: _,
                    base: _,
                    idx: _,
                }
                | StoreWorldStmt::Store {
                    rc: _,
                    width: _,
                    base: _,
                    idx: _,
                    val: _,
                }
                | StoreWorldStmt::StoreBE {
                    rc: _,
                    width: _,
                    base: _,
                    idx: _,
                    val: _,
                }
                | StoreWorldStmt::Call {
                    dst: _,
                    callee_idx: _,
                    callee_hash: _,
                    args: _,
                }
                | StoreWorldStmt::CallSW {
                    dst: _,
                    callee_idx: _,
                    callee_hash: _,
                    args: _,
                }
                | StoreWorldStmt::IfNz {
                    cond: _,
                    then_body: _,
                    else_body: _,
                }
                | StoreWorldStmt::BreakIf { cond_slot: _ }
                | StoreWorldStmt::Pair(_, _) => {
                    return Err(Z3OracleError::new(
                        E_Z3_UNSUPPORTED_STMT,
                        "post-loop statements are not supported by linear loop extractor",
                    ));
                }
            }
        }
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                found_loop = Some((*count_slot, *iter_slot, body));
            }
            StoreWorldStmt::SetConst { dst, imm } => {
                consts.insert(*dst, *imm);
                pre_stmts.push(stmt);
            }
            StoreWorldStmt::Copy { dst, src } => {
                if let Some(&v) = consts.get(src) {
                    consts.insert(*dst, v);
                } else {
                    consts.remove(dst);
                }
                pre_stmts.push(stmt);
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                match (consts.get(lhs), consts.get(rhs)) {
                    (Some(&av), Some(&bv)) => {
                        consts.insert(*dst, eval_const_binop(*op, av, bv));
                    }
                    _ => {
                        consts.remove(dst);
                    }
                }
                pre_stmts.push(stmt);
            }
            StoreWorldStmt::IfNz {
                cond: _,
                then_body: _,
                else_body: _,
            }
            | StoreWorldStmt::BreakIf { cond_slot: _ }
            | StoreWorldStmt::Load {
                rc: _,
                width: _,
                dst: _,
                base: _,
                idx: _,
            }
            | StoreWorldStmt::LoadBE {
                rc: _,
                width: _,
                dst: _,
                base: _,
                idx: _,
            }
            | StoreWorldStmt::Store {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | StoreWorldStmt::StoreBE {
                rc: _,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | StoreWorldStmt::Call {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | StoreWorldStmt::CallSW {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | StoreWorldStmt::Pair(_, _) => {
                return Err(Z3OracleError::new(
                    E_Z3_UNSUPPORTED_STMT,
                    "unmodeled pre-loop statement is not supported by linear loop extractor",
                ));
            }
        }
    }
    let Some((count_slot, iter_slot, body)) = found_loop else {
        return Err(Z3OracleError::new(
            E_Z3_UNSUPPORTED_STMT,
            "no bounded `for` loop found in function body",
        ));
    };
    build_linear_loop_shape(
        spec,
        count_slot,
        iter_slot,
        body,
        &consts,
        &pre_stmts,
        max_loop_unroll,
    )
}

fn build_loop_var_env(
    spec: &ContractSpecBlock,
    shape: &LinearLoopShape,
    acc_sym: &str,
    iter_sym: &str,
) -> (
    BTreeMap<String, String>,
    Vec<(String, String)>,
    Vec<(String, String)>,
) {
    let mut env = BTreeMap::new();
    let mut param_syms = Vec::with_capacity(spec.param_names.len());
    let mut syms = Vec::with_capacity(spec.param_names.len().saturating_add(3));
    for (slot, pname) in spec.param_names.iter().enumerate() {
        let sym = format!("p_{slot}");
        env.insert(pname.clone(), sym.clone());
        param_syms.push((pname.clone(), sym.clone()));
        syms.push((pname.clone(), sym));
    }
    if let LoopBoundSource::PreLoopLocal {
        var_name,
        smt_sym,
        pre_decls: _,
    } = &shape.bound
    {
        env.insert(var_name.clone(), smt_sym.clone());
        syms.push((var_name.clone(), smt_sym.clone()));
    }
    env.insert(shape.acc_var.clone(), acc_sym.to_string());
    env.insert(shape.iter_var.clone(), iter_sym.to_string());
    syms.push((shape.acc_var.clone(), acc_sym.to_string()));
    syms.push((shape.iter_var.clone(), iter_sym.to_string()));
    (env, param_syms, syms)
}

fn build_loop_vc_header(
    spec: &ContractSpecBlock,
    shape: &LinearLoopShape,
    pre_env: &BTreeMap<String, String>,
    param_syms: &[(String, String)],
) -> Result<String, Z3OracleError> {
    let mut header = String::with_capacity(512);
    let _ = writeln!(header, "(set-logic QF_BV)");
    let _ = writeln!(header, "(set-option :produce-models true)");
    for (slot, _) in spec.param_names.iter().enumerate() {
        let _ = writeln!(header, "(declare-const p_{slot} (_ BitVec 64))");
    }
    if let LoopBoundSource::PreLoopLocal {
        var_name: _,
        smt_sym: _,
        pre_decls,
    } = &shape.bound
    {
        for decl in pre_decls {
            let _ = writeln!(header, "{decl}");
        }
    }
    let _ = writeln!(header, "(declare-const acc (_ BitVec 64))");
    let _ = writeln!(header, "(declare-const iter (_ BitVec 64))");
    emit_entry_pre_bounds(&mut header, spec, param_syms);
    for req in &spec.requires {
        let req_smt = encode_bv_pred(&req.pred, pre_env, None)?;
        let _ = writeln!(header, "(assert {req_smt})");
    }
    Ok(header)
}

struct LoopVcBundle {
    header: String,
    n_expr: String,
    get_vals: String,
    base_q: String,
    step_q: String,
    no_wrap_q: Option<(String, String)>,
    post_q: String,
    pre_env: BTreeMap<String, String>,
    next_env: BTreeMap<String, String>,
    inv_cur_smt: String,
    syms: Vec<(String, String)>,
}

fn build_loop_vc_queries(
    spec: &ContractSpecBlock,
    shape: &LinearLoopShape,
    inv_pred: &BvPred,
    post_pred: &BvPred,
) -> Result<LoopVcBundle, Z3OracleError> {
    let (pre_env, param_syms, syms) = build_loop_var_env(spec, shape, "acc", "iter");
    let (next_env, _, _) = build_loop_var_env(spec, shape, "acc_next", "iter_next");
    let n_expr = shape.bound.smt_expr();
    let header = build_loop_vc_header(spec, shape, &pre_env, &param_syms)?;
    let inv_cur = encode_bv_pred(inv_pred, &pre_env, None)?;
    let inv_next = encode_bv_pred(inv_pred, &next_env, None)?;
    let pp_smt = encode_bv_pred(post_pred, &pre_env, None)?;
    let get_vals = syms
        .iter()
        .map(|(_, s)| s.as_str())
        .collect::<Vec<_>>()
        .join(" ");

    let mut base_q = header.clone();
    let _ = writeln!(base_q, "(assert (= iter #x0000000000000000))");
    let _ = writeln!(base_q, "(assert (= acc {}))", bv64_hex(shape.init_const));
    let _ = writeln!(base_q, "(assert (not {inv_cur}))");
    let _ = writeln!(base_q, "(check-sat)\n(get-value ({get_vals}))");

    let mut step_q = header.clone();
    let _ = writeln!(step_q, "(assert (bvult iter {n_expr}))");
    let _ = writeln!(step_q, "(assert {inv_cur})");
    let _ = writeln!(
        step_q,
        "(define-fun acc_next () (_ BitVec 64) (bvadd acc {}))",
        bv64_hex(shape.step_const)
    );
    let _ = writeln!(
        step_q,
        "(define-fun iter_next () (_ BitVec 64) (bvadd iter #x0000000000000001))"
    );
    let _ = writeln!(step_q, "(assert (not {inv_next}))");
    let _ = writeln!(step_q, "(check-sat)\n(get-value ({get_vals}))");

    let no_wrap_q = shape.bound.symbolic_var_name().map(|bound_var| {
        let mut nw_q = header.clone();
        let init_hex = bv64_hex(shape.init_const);
        let step_hex = bv64_hex(shape.step_const);
        let _ = writeln!(
            nw_q,
            "(assert (not (bvule \
             (bvadd ((_ zero_extend 64) {init_hex}) \
             (bvmul ((_ zero_extend 64) {step_hex}) ((_ zero_extend 64) {n_expr}))) \
             #x0000000000000000ffffffffffffffff)))"
        );
        let _ = writeln!(nw_q, "(check-sat)\n(get-value ({get_vals}))");
        let formula = format!(
            "{} + {} * {bound_var} < 2^64",
            shape.init_const, shape.step_const
        );
        (nw_q, formula)
    });

    let mut post_q = header.clone();
    let _ = writeln!(post_q, "(assert (= iter {n_expr}))");
    let _ = writeln!(post_q, "(assert {inv_cur})");
    let _ = writeln!(post_q, "(assert (not {pp_smt}))");
    let _ = writeln!(post_q, "(check-sat)\n(get-value ({get_vals}))");

    Ok(LoopVcBundle {
        header,
        n_expr,
        get_vals,
        base_q,
        step_q,
        no_wrap_q,
        post_q,
        pre_env,
        next_env,
        inv_cur_smt: inv_cur,
        syms,
    })
}

fn default_linear_invariant(
    shape: &LinearLoopShape,
) -> Result<(String, BvPred, String, BvPred), Z3OracleError> {
    let inv_formula = format!(
        "{} == {} * {} + {}",
        shape.acc_var, shape.step_const, shape.iter_var, shape.init_const
    );
    let inv_pred = BvPred::Cmp {
        op: BvCmpOp::Eq,
        lhs: BvExpr::Var(shape.acc_var.clone()),
        rhs: BvExpr::BinOp {
            op: BvBinOp::Add,
            lhs: Box::new(BvExpr::BinOp {
                op: BvBinOp::Mul,
                lhs: Box::new(BvExpr::Imm(shape.step_const)),
                rhs: Box::new(BvExpr::Var(shape.iter_var.clone())),
            }),
            rhs: Box::new(BvExpr::Imm(shape.init_const)),
        },
    };
    let (post_formula, post_pred) = match shape.bound.bound_const() {
        Some(n) => {
            let max_bound = shape
                .step_const
                .checked_mul(n)
                .and_then(|prod| prod.checked_add(shape.init_const))
                .ok_or_else(|| {
                    Z3OracleError::parse("linear post-loop bound overflows 64-bit unsigned range")
                })?;
            let f = format!("{} <= {max_bound}", shape.acc_var);
            let p = BvPred::Cmp {
                op: BvCmpOp::Ule,
                lhs: BvExpr::Var(shape.acc_var.clone()),
                rhs: BvExpr::Imm(max_bound),
            };
            (f, p)
        }
        None => {
            let bound_var = shape
                .bound
                .symbolic_var_name()
                .unwrap_or(shape.iter_var.as_str());
            let f = format!(
                "{inv_formula} && ({} + {} * {bound_var} < 2^64)",
                shape.init_const, shape.step_const
            );
            (f, inv_pred.clone())
        }
    };
    Ok((inv_formula, inv_pred, post_formula, post_pred))
}

fn combine_invariant_clauses(clauses: &[ContractClause]) -> Option<(String, BvPred)> {
    let first = clauses.first()?;
    if clauses.len() == 1 {
        return Some((first.raw.clone(), first.pred.clone()));
    }
    let formula = clauses
        .iter()
        .map(|c| c.raw.as_str())
        .collect::<Vec<_>>()
        .join(" && ");
    let mut combined = first.pred.clone();
    for clause in clauses.iter().skip(1) {
        combined = BvPred::And(Box::new(combined), Box::new(clause.pred.clone()));
    }
    Some((formula, combined))
}

fn collect_expr_vars(expr: &BvExpr, out: &mut Vec<String>) {
    match expr {
        BvExpr::Var(name) => {
            if !out.iter().any(|v| v == name) {
                out.push(name.clone());
            }
        }
        BvExpr::Ret | BvExpr::Imm(_) => {}
        BvExpr::BinOp { op: _, lhs, rhs } => {
            collect_expr_vars(lhs, out);
            collect_expr_vars(rhs, out);
        }
    }
}

fn collect_pred_vars(pred: &BvPred, out: &mut Vec<String>) {
    match pred {
        BvPred::Cmp { op: _, lhs, rhs } => {
            collect_expr_vars(lhs, out);
            collect_expr_vars(rhs, out);
        }
        BvPred::And(a, b) | BvPred::Or(a, b) | BvPred::Implies(a, b) => {
            collect_pred_vars(a, out);
            collect_pred_vars(b, out);
        }
        BvPred::Not(inner) => collect_pred_vars(inner, out),
    }
}

fn format_loop_lean_binders(shape: &LinearLoopShape, pred: &BvPred) -> String {
    let mut vars = Vec::new();
    collect_pred_vars(pred, &mut vars);
    let mut extra_idents: Vec<String> = Vec::new();
    for var in vars {
        if var != shape.iter_var && var != shape.acc_var {
            let ident = lean_var_ident(&var);
            if !extra_idents.iter().any(|e| e == &ident) {
                extra_idents.push(ident);
            }
        }
    }
    let iter = lean_var_ident(&shape.iter_var);
    let acc = lean_var_ident(&shape.acc_var);
    if extra_idents.is_empty() {
        format!("({iter} {acc} : BitVec 64)")
    } else {
        format!("({} {iter} {acc} : BitVec 64)", extra_idents.join(" "))
    }
}

fn render_loop_lean_hint(
    spec: &ContractSpecBlock,
    shape: &LinearLoopShape,
    inv_pred: &BvPred,
    post_pred: &BvPred,
) -> String {
    let mut out = String::with_capacity(512);
    let _ = writeln!(
        out,
        "-- UNTRUSTED Z3 QF_BV LOOP INVARIANT HINT ONLY (0 TCB TRUST; NOT ADMITTED)"
    );
    let _ = writeln!(
        out,
        "-- Compatible with NobleNativeRefineExt4; independent Lean 4.35 + 3-kernel check required."
    );
    let _ = writeln!(out, "import NobleBaseDefs");
    let _ = writeln!(out, "import NobleNativeRefineExt4");
    let _ = writeln!(out);
    if let Some(bound_var) = shape.bound.symbolic_var_name() {
        let bound_ident = lean_var_ident(bound_var);
        let _ = writeln!(
            out,
            "def hint_{}_no_wrap ({bound_ident} : BitVec 64) : Prop :=",
            spec.fn_name
        );
        let _ = writeln!(
            out,
            "  ({} + {} * {bound_ident}.toNat < 2 ^ 64)",
            shape.init_const, shape.step_const
        );
        let _ = writeln!(out);
    }
    let inv_binders = format_loop_lean_binders(shape, inv_pred);
    let _ = writeln!(
        out,
        "def hint_{}_loop_inv {inv_binders} : Prop :=",
        spec.fn_name
    );
    let _ = writeln!(out, "  {}", render_lean_pred(inv_pred));
    let _ = writeln!(out);
    let post_binders = format_loop_lean_binders(shape, post_pred);
    let _ = writeln!(
        out,
        "def hint_{}_post_bound {post_binders} : Prop :=",
        spec.fn_name
    );
    let _ = writeln!(out, "  {}", render_lean_pred(post_pred));
    out
}

fn check_single_loop_vc(
    z3_bin: &Path,
    query: &str,
    config: &Z3OracleConfig,
    syms: &[(String, String)],
    obligation: &'static str,
    candidate_formula: &str,
) -> Result<(), LoopInvariantVerdict> {
    match interpret_z3_exec(exec_z3_smt2(z3_bin, query, config)) {
        ParsedZ3Response::Unsat => Ok(()),
        ParsedZ3Response::Sat(raw) => Err(LoopInvariantVerdict::CandidateRefuted {
            failed_obligation: obligation,
            candidate_formula: candidate_formula.to_string(),
            counterexample: map_model_bindings(&raw, syms),
        }),
        ParsedZ3Response::Unknown(reason) => Err(LoopInvariantVerdict::Unknown { reason }),
    }
}

fn pinpoint_failing_invariant_clause(
    z3_bin: &Path,
    spec: &ContractSpecBlock,
    shape: &LinearLoopShape,
    vcs: &LoopVcBundle,
    config: &Z3OracleConfig,
    obligation: &'static str,
    fallback: LoopInvariantVerdict,
) -> LoopInvariantVerdict {
    if spec.invariants.len() <= 1 {
        return fallback;
    }
    for clause in &spec.invariants {
        let query = if obligation == "base_case" {
            let Ok(c_smt) = encode_bv_pred(&clause.pred, &vcs.pre_env, None) else {
                continue;
            };
            let mut q = vcs.header.clone();
            let _ = writeln!(q, "(assert (= iter #x0000000000000000))");
            let _ = writeln!(q, "(assert (= acc {}))", bv64_hex(shape.init_const));
            let _ = writeln!(q, "(assert (not {c_smt}))");
            let _ = writeln!(q, "(check-sat)\n(get-value ({}))", vcs.get_vals);
            q
        } else {
            let Ok(c_next_smt) = encode_bv_pred(&clause.pred, &vcs.next_env, None) else {
                continue;
            };
            let mut q = vcs.header.clone();
            let _ = writeln!(q, "(assert (bvult iter {}))", vcs.n_expr);
            let _ = writeln!(q, "(assert {})", vcs.inv_cur_smt);
            let _ = writeln!(
                q,
                "(define-fun acc_next () (_ BitVec 64) (bvadd acc {}))",
                bv64_hex(shape.step_const)
            );
            let _ = writeln!(
                q,
                "(define-fun iter_next () (_ BitVec 64) (bvadd iter #x0000000000000001))"
            );
            let _ = writeln!(q, "(assert (not {c_next_smt}))");
            let _ = writeln!(q, "(check-sat)\n(get-value ({}))", vcs.get_vals);
            q
        };
        if let ParsedZ3Response::Sat(raw) = interpret_z3_exec(exec_z3_smt2(z3_bin, &query, config))
        {
            return LoopInvariantVerdict::CandidateRefuted {
                failed_obligation: obligation,
                candidate_formula: clause.raw.clone(),
                counterexample: map_model_bindings(&raw, &vcs.syms),
            };
        }
    }
    fallback
}

fn run_loop_vc_sequence(
    z3_bin: &Path,
    spec: &ContractSpecBlock,
    shape: &LinearLoopShape,
    vcs: &LoopVcBundle,
    config: &Z3OracleConfig,
    inv_formula: &str,
    post_formula: &str,
) -> Result<(), LoopInvariantVerdict> {
    if let Err(verdict) = check_single_loop_vc(
        z3_bin,
        &vcs.base_q,
        config,
        &vcs.syms,
        "base_case",
        inv_formula,
    ) {
        return Err(pinpoint_failing_invariant_clause(
            z3_bin,
            spec,
            shape,
            vcs,
            config,
            "base_case",
            verdict,
        ));
    }
    if let Err(verdict) = check_single_loop_vc(
        z3_bin,
        &vcs.step_q,
        config,
        &vcs.syms,
        "inductive_step",
        inv_formula,
    ) {
        return Err(pinpoint_failing_invariant_clause(
            z3_bin,
            spec,
            shape,
            vcs,
            config,
            "inductive_step",
            verdict,
        ));
    }
    if let Some((ref nw_q, ref nw_formula)) = vcs.no_wrap_q {
        check_single_loop_vc(z3_bin, nw_q, config, &vcs.syms, "no_wrap_64", nw_formula)?;
    }
    check_single_loop_vc(
        z3_bin,
        &vcs.post_q,
        config,
        &vcs.syms,
        "post_bound",
        post_formula,
    )
}

/// Synthesize (or verify explicit `@invariant` candidates for) a bounded linear accumulation
/// loop using untrusted Z3 `QF_BV` base-case + inductive-step + no-wrap + post-bound checks.
///
/// Always seals `trusted: false`, `admitted: false`, and `execution_admitted: false`.
pub fn synthesize_loop_hints_with_z3(
    spec: &ContractSpecBlock,
    config: &Z3OracleConfig,
) -> Result<LoopInvariantHint, Z3OracleError> {
    let shape = extract_linear_loop(spec, config.max_loop_unroll)?;
    let (inv_formula, inv_pred, post_formula, post_pred) =
        match combine_invariant_clauses(&spec.invariants) {
            Some((explicit_formula, explicit_pred)) => {
                let (_, _, default_post_f, default_post_p) = default_linear_invariant(&shape)?;
                (
                    explicit_formula,
                    explicit_pred,
                    default_post_f,
                    default_post_p,
                )
            }
            None => default_linear_invariant(&shape)?,
        };
    let vcs = build_loop_vc_queries(spec, &shape, &inv_pred, &post_pred)?;
    let mut combined = format!(
        "{}\n;;---\n{}\n;;---\n{}",
        vcs.base_q, vcs.step_q, vcs.post_q
    );
    if let Some((ref nw_q, _)) = vcs.no_wrap_q {
        combined.push_str("\n;;---\n");
        combined.push_str(nw_q);
    }
    let ssa_blake3 = spec.program.ssa_blake3().to_string();
    let query_blake3 = compute_query_blake3(&ssa_blake3, combined.as_bytes());
    let meta = LoopHintMeta {
        fn_name: spec.fn_name.clone(),
        ssa_blake3,
        query_blake3,
        acc_var: shape.acc_var.clone(),
        iter_var: shape.iter_var.clone(),
        step_const: shape.step_const,
        init_const: shape.init_const,
        bound_const: shape.bound.bound_const(),
    };
    let Some(z3_bin) = discover_z3_binary(config) else {
        return Ok(LoopInvariantHint::seal(
            meta,
            LoopInvariantVerdict::SolverUnavailable {
                searched: Z3_SEARCH_ORDER_DESC,
            },
        ));
    };
    if let Err(verdict) = run_loop_vc_sequence(
        &z3_bin,
        spec,
        &shape,
        &vcs,
        config,
        &inv_formula,
        &post_formula,
    ) {
        return Ok(LoopInvariantHint::seal(meta, verdict));
    }
    let lean_hint_text = render_loop_lean_hint(spec, &shape, &inv_pred, &post_pred);
    Ok(LoopInvariantHint::seal(
        meta,
        LoopInvariantVerdict::VerifiedHintOnly {
            invariant_formula: inv_formula,
            post_bound_formula: post_formula,
            base_case_unsat: true,
            inductive_step_unsat: true,
            post_bound_unsat: true,
            lean_hint_text,
        },
    ))
}

/// Sealed untrusted behavioral loop hint bundle (linear invariant + strict ranking function +
/// 64-bit no-wrap side condition) targeting `NobleNativeRefineExt5.validateHintGuidedLoop`.
///
/// Strictly outside Noble's TCB: `trusted`, `admitted`, and `execution_admitted` are private
/// fields permanently pinned to `false` inside `BehavioralLoopHintBundle::seal`.
///
/// ```compile_fail,E0451
/// use noble_tools::z3_contract_oracle::{BehavioralLoopHintBundle, LoopInvariantVerdict};
/// fn forge_behavioral_hint(v: LoopInvariantVerdict) -> BehavioralLoopHintBundle {
///     BehavioralLoopHintBundle {
///         schema: "forged",
///         trusted: true,
///         admitted: true,
///         execution_admitted: true,
///         honesty_note: "",
///         fn_name: String::new(),
///         ssa_blake3: String::new(),
///         query_blake3: String::new(),
///         acc_var: String::new(),
///         iter_var: String::new(),
///         init_const: 0,
///         step_const: 1,
///         bound_const: Some(10),
///         ranking_fn_formula: String::new(),
///         no_wrap_64_formula: String::new(),
///         ranking_strictly_decreasing_unsat: true,
///         no_wrap_64_unsat: true,
///         invariant_verdict: v,
///         ext5_hint_lean_expr: None,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BehavioralLoopHintBundle {
    schema: &'static str,
    trusted: bool,
    admitted: bool,
    execution_admitted: bool,
    honesty_note: &'static str,
    fn_name: String,
    ssa_blake3: String,
    query_blake3: String,
    acc_var: String,
    iter_var: String,
    init_const: u64,
    step_const: u64,
    bound_const: Option<u64>,
    ranking_fn_formula: String,
    no_wrap_64_formula: String,
    ranking_strictly_decreasing_unsat: bool,
    no_wrap_64_unsat: bool,
    invariant_verdict: LoopInvariantVerdict,
    #[serde(skip_serializing_if = "Option::is_none")]
    ext5_hint_lean_expr: Option<String>,
}

struct BehavioralLoopBundleInput {
    meta: LoopHintMeta,
    ranking_fn_formula: String,
    no_wrap_64_formula: String,
    ranking_strictly_decreasing_unsat: bool,
    no_wrap_64_unsat: bool,
    invariant_verdict: LoopInvariantVerdict,
    ext5_hint_lean_expr: Option<String>,
}

impl BehavioralLoopHintBundle {
    fn seal(inp: BehavioralLoopBundleInput) -> Self {
        let BehavioralLoopBundleInput {
            meta,
            ranking_fn_formula,
            no_wrap_64_formula,
            ranking_strictly_decreasing_unsat,
            no_wrap_64_unsat,
            invariant_verdict,
            ext5_hint_lean_expr,
        } = inp;
        let LoopHintMeta {
            fn_name,
            ssa_blake3,
            query_blake3,
            acc_var,
            iter_var,
            step_const,
            init_const,
            bound_const,
        } = meta;
        Self {
            schema: Z3_BEHAVIORAL_LOOP_HINT_SCHEMA,
            trusted: false,
            admitted: false,
            execution_admitted: false,
            honesty_note: Z3_ORACLE_HONESTY_NOTE,
            fn_name,
            ssa_blake3,
            query_blake3,
            acc_var,
            iter_var,
            init_const,
            step_const,
            bound_const,
            ranking_fn_formula,
            no_wrap_64_formula,
            ranking_strictly_decreasing_unsat,
            no_wrap_64_unsat,
            invariant_verdict,
            ext5_hint_lean_expr,
        }
    }

    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    pub const fn trusted(&self) -> bool {
        self.trusted
    }

    pub const fn admitted(&self) -> bool {
        self.admitted
    }

    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }

    pub const fn honesty_note(&self) -> &'static str {
        self.honesty_note
    }

    pub fn fn_name(&self) -> &str {
        self.fn_name.as_str()
    }

    pub fn ssa_blake3(&self) -> &str {
        self.ssa_blake3.as_str()
    }

    pub fn query_blake3(&self) -> &str {
        self.query_blake3.as_str()
    }

    pub fn acc_var(&self) -> &str {
        self.acc_var.as_str()
    }

    pub fn iter_var(&self) -> &str {
        self.iter_var.as_str()
    }

    pub const fn init_const(&self) -> u64 {
        self.init_const
    }

    pub const fn step_const(&self) -> u64 {
        self.step_const
    }

    pub const fn bound_const(&self) -> Option<u64> {
        self.bound_const
    }

    pub fn ranking_fn_formula(&self) -> &str {
        self.ranking_fn_formula.as_str()
    }

    pub fn no_wrap_64_formula(&self) -> &str {
        self.no_wrap_64_formula.as_str()
    }

    pub const fn ranking_strictly_decreasing_unsat(&self) -> bool {
        self.ranking_strictly_decreasing_unsat
    }

    pub const fn no_wrap_64_unsat(&self) -> bool {
        self.no_wrap_64_unsat
    }

    pub fn invariant_verdict(&self) -> &LoopInvariantVerdict {
        &self.invariant_verdict
    }

    pub fn ext5_hint_lean_expr(&self) -> Option<&str> {
        self.ext5_hint_lean_expr.as_deref()
    }

    /// True iff Z3 returned `unsat` on all obligations (base, inductive step, strict ranking
    /// descent, 64-bit no-wrap, and post bound) — still UNTRUSTED (`trusted() == false`) until
    /// independently discharged by Lean 4.35 + Gate 17 replay!
    pub fn is_all_obligations_unsat(&self) -> bool {
        self.ranking_strictly_decreasing_unsat
            && self.no_wrap_64_unsat
            && matches!(
                self.invariant_verdict,
                LoopInvariantVerdict::VerifiedHintOnly {
                    base_case_unsat: true,
                    inductive_step_unsat: true,
                    post_bound_unsat: true,
                    invariant_formula: _,
                    post_bound_formula: _,
                    lean_hint_text: _,
                }
            )
    }
}

fn build_ranking_and_nowrap_queries(
    shape: &LinearLoopShape,
    vcs: &LoopVcBundle,
) -> (String, String, String, String) {
    let bound_label = match shape.bound.bound_const() {
        Some(n) => n.to_string(),
        None => shape
            .bound
            .symbolic_var_name()
            .unwrap_or(shape.iter_var.as_str())
            .to_string(),
    };
    let ranking_formula = format!("{bound_label} - {}", shape.iter_var);
    let mut rank_q = vcs.header.clone();
    let _ = writeln!(rank_q, "(assert (bvult iter {}))", vcs.n_expr);
    let _ = writeln!(
        rank_q,
        "(define-fun r_cur () (_ BitVec 64) (bvsub {} iter))",
        vcs.n_expr
    );
    let _ = writeln!(
        rank_q,
        "(define-fun r_next () (_ BitVec 64) (bvsub {} (bvadd iter #x0000000000000001)))",
        vcs.n_expr
    );
    let _ = writeln!(rank_q, "(assert (not (bvult r_next r_cur)))");
    let _ = writeln!(rank_q, "(check-sat)\n(get-value ({}))", vcs.get_vals);

    let no_wrap_formula = format!(
        "{} + {} * {bound_label} < 2^64",
        shape.init_const, shape.step_const
    );
    let mut nw_q = vcs.header.clone();
    let init_hex = bv64_hex(shape.init_const);
    let step_hex = bv64_hex(shape.step_const);
    let _ = writeln!(
        nw_q,
        "(assert (not (bvule (bvadd ((_ zero_extend 64) {init_hex}) \
         (bvmul ((_ zero_extend 64) {step_hex}) ((_ zero_extend 64) {}))) \
         #x0000000000000000ffffffffffffffff)))",
        vcs.n_expr
    );
    let _ = writeln!(nw_q, "(check-sat)\n(get-value ({}))", vcs.get_vals);
    (ranking_formula, rank_q, no_wrap_formula, nw_q)
}

fn render_ext5_hint_lean_expr(shape: &LinearLoopShape) -> Option<String> {
    let max_trips = shape.bound.bound_const()?;
    Some(format!(
        "({{ initConst := {}#64, stepConst := {}#64, maxTrips := {max_trips}, \
         claimedBoundA := 7, claimedBoundB := 16, noWrapFlag := true, rankingFlag := true }} : \
         NobleNativeExt5.Z3LoopInvHint)",
        shape.init_const, shape.step_const
    ))
}

/// Synthesize a complete untrusted behavioral loop hint bundle (linear invariant + strict
/// ranking function `bound - iter` + 64-bit unsigned no-wrap side condition + post bound)
/// using Z3 `QF_BV`, targeting `NobleNativeRefineExt5.validateHintGuidedLoop`.
///
/// Always seals `trusted: false`, `admitted: false`, and `execution_admitted: false`.
pub fn synthesize_behavioral_loop_hint_with_z3(
    spec: &ContractSpecBlock,
    config: &Z3OracleConfig,
) -> Result<BehavioralLoopHintBundle, Z3OracleError> {
    let shape = extract_linear_loop(spec, config.max_loop_unroll)?;
    let (inv_formula, inv_pred, post_formula, post_pred) =
        match combine_invariant_clauses(&spec.invariants) {
            Some((explicit_formula, explicit_pred)) => {
                let (_, _, default_post_f, default_post_p) = default_linear_invariant(&shape)?;
                (
                    explicit_formula,
                    explicit_pred,
                    default_post_f,
                    default_post_p,
                )
            }
            None => default_linear_invariant(&shape)?,
        };
    let vcs = build_loop_vc_queries(spec, &shape, &inv_pred, &post_pred)?;
    let (ranking_fn_formula, rank_q, no_wrap_64_formula, nw_q) =
        build_ranking_and_nowrap_queries(&shape, &vcs);
    let combined = format!(
        "{}\n;;---\n{}\n;;---\n{}\n;;---\n{}\n;;---\n{}",
        vcs.base_q, vcs.step_q, rank_q, nw_q, vcs.post_q
    );
    let ssa_blake3 = spec.program.ssa_blake3().to_string();
    let query_blake3 = compute_query_blake3(&ssa_blake3, combined.as_bytes());
    let meta = LoopHintMeta {
        fn_name: spec.fn_name.clone(),
        ssa_blake3,
        query_blake3,
        acc_var: shape.acc_var.clone(),
        iter_var: shape.iter_var.clone(),
        step_const: shape.step_const,
        init_const: shape.init_const,
        bound_const: shape.bound.bound_const(),
    };
    let Some(z3_bin) = discover_z3_binary(config) else {
        return Ok(BehavioralLoopHintBundle::seal(BehavioralLoopBundleInput {
            meta,
            ranking_fn_formula,
            no_wrap_64_formula,
            ranking_strictly_decreasing_unsat: false,
            no_wrap_64_unsat: false,
            invariant_verdict: LoopInvariantVerdict::SolverUnavailable {
                searched: Z3_SEARCH_ORDER_DESC,
            },
            ext5_hint_lean_expr: None,
        }));
    };
    if let Err(verdict) = check_single_loop_vc(
        &z3_bin,
        &rank_q,
        config,
        &vcs.syms,
        "ranking_descent",
        &ranking_fn_formula,
    ) {
        return Ok(BehavioralLoopHintBundle::seal(BehavioralLoopBundleInput {
            meta,
            ranking_fn_formula,
            no_wrap_64_formula,
            ranking_strictly_decreasing_unsat: false,
            no_wrap_64_unsat: false,
            invariant_verdict: verdict,
            ext5_hint_lean_expr: None,
        }));
    }
    if let Err(verdict) = check_single_loop_vc(
        &z3_bin,
        &nw_q,
        config,
        &vcs.syms,
        "no_wrap_64",
        &no_wrap_64_formula,
    ) {
        return Ok(BehavioralLoopHintBundle::seal(BehavioralLoopBundleInput {
            meta,
            ranking_fn_formula,
            no_wrap_64_formula,
            ranking_strictly_decreasing_unsat: true,
            no_wrap_64_unsat: false,
            invariant_verdict: verdict,
            ext5_hint_lean_expr: None,
        }));
    }
    if let Err(verdict) = run_loop_vc_sequence(
        &z3_bin,
        spec,
        &shape,
        &vcs,
        config,
        &inv_formula,
        &post_formula,
    ) {
        return Ok(BehavioralLoopHintBundle::seal(BehavioralLoopBundleInput {
            meta,
            ranking_fn_formula,
            no_wrap_64_formula,
            ranking_strictly_decreasing_unsat: true,
            no_wrap_64_unsat: true,
            invariant_verdict: verdict,
            ext5_hint_lean_expr: None,
        }));
    }
    let lean_hint_text = render_loop_lean_hint(spec, &shape, &inv_pred, &post_pred);
    let ext5_hint_lean_expr = render_ext5_hint_lean_expr(&shape);
    Ok(BehavioralLoopHintBundle::seal(BehavioralLoopBundleInput {
        meta,
        ranking_fn_formula,
        no_wrap_64_formula,
        ranking_strictly_decreasing_unsat: true,
        no_wrap_64_unsat: true,
        invariant_verdict: LoopInvariantVerdict::VerifiedHintOnly {
            invariant_formula: inv_formula,
            post_bound_formula: post_formula,
            base_case_unsat: true,
            inductive_step_unsat: true,
            post_bound_unsat: true,
            lean_hint_text,
        },
        ext5_hint_lean_expr,
    }))
}

/// Schema identifier for structured loop/buffer/`split_mut` verification & counterexample reports.
pub const Z3_LOOP_HINT_VERIFICATION_SCHEMA: &str = "noble.z3-loop-hint-verification.v1";

/// Closed contract class evaluated by [`Z3LoopHintVerification`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Z3ContractKind {
    BoundedLinearLoop,
    BufferSliceContract,
    SplitMutDisjointContract,
}

/// Sealed untrusted Z3 verification + counterexample report for bounded loops, buffer slices,
/// and `split_mut` disjoint-slice contracts (`trusted == false`, `admitted == false`,
/// `execution_admitted == false`, ZERO `Deserialize`).
///
/// ```compile_fail,E0451
/// use noble_tools::z3_contract_oracle::{Z3ContractKind, Z3LoopHintVerification};
/// fn forge() -> Z3LoopHintVerification {
///     Z3LoopHintVerification {
///         schema: "forged",
///         trusted: true,
///         admitted: true,
///         execution_admitted: true,
///         honesty_note: "",
///         fn_name: String::new(),
///         contract_kind: Z3ContractKind::BoundedLinearLoop,
///         verified_unsat: true,
///         failed_obligation: None,
///         failing_formula: None,
///         counterexample_bindings: Vec::new(),
///         counterexample_u64: std::collections::BTreeMap::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Z3LoopHintVerification {
    schema: &'static str,
    trusted: bool,
    admitted: bool,
    execution_admitted: bool,
    honesty_note: &'static str,
    fn_name: String,
    contract_kind: Z3ContractKind,
    verified_unsat: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    failed_obligation: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    failing_formula: Option<String>,
    counterexample_bindings: Vec<(String, i64)>,
    counterexample_u64: BTreeMap<String, u64>,
}

impl Z3LoopHintVerification {
    fn seal(
        fn_name: String,
        contract_kind: Z3ContractKind,
        verified_unsat: bool,
        failed_obligation: Option<&'static str>,
        failing_formula: Option<String>,
        counterexample_u64: BTreeMap<String, u64>,
    ) -> Self {
        let counterexample_bindings = counterexample_u64
            .iter()
            .map(|(k, &v)| (k.clone(), v as i64))
            .collect();
        Self {
            schema: Z3_LOOP_HINT_VERIFICATION_SCHEMA,
            trusted: false,
            admitted: false,
            execution_admitted: false,
            honesty_note: Z3_ORACLE_HONESTY_NOTE,
            fn_name,
            contract_kind,
            verified_unsat,
            failed_obligation,
            failing_formula,
            counterexample_bindings,
            counterexample_u64,
        }
    }

    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn trusted(&self) -> bool {
        self.trusted
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub const fn honesty_note(&self) -> &'static str {
        self.honesty_note
    }
    pub fn fn_name(&self) -> &str {
        self.fn_name.as_str()
    }
    pub const fn contract_kind(&self) -> Z3ContractKind {
        self.contract_kind
    }
    pub const fn verified_unsat(&self) -> bool {
        self.verified_unsat
    }
    pub const fn failed_obligation(&self) -> Option<&'static str> {
        self.failed_obligation
    }
    pub fn failing_formula(&self) -> Option<&str> {
        self.failing_formula.as_deref()
    }
    pub fn counterexample_bindings(&self) -> &[(String, i64)] {
        self.counterexample_bindings.as_slice()
    }
    pub fn counterexample_u64(&self) -> &BTreeMap<String, u64> {
        &self.counterexample_u64
    }
}

/// Verify a bounded linear loop contract + invariant candidate with Z3 and return structured
/// [`Z3LoopHintVerification`] with exact failing input bindings (`Vec<(String, i64)>`) on `sat`.
pub fn verify_loop_hint_with_counterexample(
    spec: &ContractSpecBlock,
    config: &Z3OracleConfig,
) -> Result<Z3LoopHintVerification, Z3OracleError> {
    let bundle = synthesize_behavioral_loop_hint_with_z3(spec, config)?;
    let fn_name = bundle.fn_name().to_string();
    if bundle.is_all_obligations_unsat() {
        return Ok(Z3LoopHintVerification::seal(
            fn_name,
            Z3ContractKind::BoundedLinearLoop,
            true,
            None,
            None,
            BTreeMap::new(),
        ));
    }
    match bundle.invariant_verdict() {
        LoopInvariantVerdict::CandidateRefuted {
            failed_obligation,
            candidate_formula,
            counterexample,
        } => Ok(Z3LoopHintVerification::seal(
            fn_name,
            Z3ContractKind::BoundedLinearLoop,
            false,
            Some(*failed_obligation),
            Some(candidate_formula.clone()),
            counterexample.clone(),
        )),
        LoopInvariantVerdict::Unknown { reason } => Ok(Z3LoopHintVerification::seal(
            fn_name,
            Z3ContractKind::BoundedLinearLoop,
            false,
            Some("solver_unknown"),
            Some(reason.clone()),
            BTreeMap::new(),
        )),
        LoopInvariantVerdict::SolverUnavailable { searched } => Ok(Z3LoopHintVerification::seal(
            fn_name,
            Z3ContractKind::BoundedLinearLoop,
            false,
            Some("solver_unavailable"),
            Some((*searched).to_string()),
            BTreeMap::new(),
        )),
        LoopInvariantVerdict::VerifiedHintOnly {
            invariant_formula: _,
            post_bound_formula: _,
            base_case_unsat: _,
            inductive_step_unsat: _,
            post_bound_unsat: _,
            lean_hint_text: _,
        } => Ok(Z3LoopHintVerification::seal(
            fn_name,
            Z3ContractKind::BoundedLinearLoop,
            false,
            Some("incomplete_obligations"),
            None,
            BTreeMap::new(),
        )),
    }
}

/// Specification of a `split_mut` disjoint-slice buffer access contract for Z3 `QF_BV` checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SplitMutContractSpec {
    pub fn_name: String,
    pub parent_base: u64,
    pub parent_len: u64,
    pub split_at: u64,
    pub left_write_off: u64,
    pub left_write_width: u64,
    pub right_read_off: u64,
    pub right_read_width: u64,
}

/// Verify a `split_mut` disjoint-slice contract using untrusted Z3 `QF_BV`: checks
/// `split_at <= parent_len`, in-bounds left/right accesses, no 64-bit address wrap, and strict
/// byte-address disjointness, extracting exact failing `Vec<(String, i64)>` bindings on `sat`.
pub fn verify_split_mut_contract_with_z3(
    spec: &SplitMutContractSpec,
    config: &Z3OracleConfig,
) -> Result<Z3LoopHintVerification, Z3OracleError> {
    let Some(z3_bin) = discover_z3_binary(config) else {
        return Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::SplitMutDisjointContract,
            false,
            Some("solver_unavailable"),
            Some(Z3_SEARCH_ORDER_DESC.to_string()),
            BTreeMap::new(),
        ));
    };
    let mut smt = String::with_capacity(1024);
    let _ = writeln!(smt, "(set-logic QF_BV)");
    let _ = writeln!(smt, "(declare-const p (_ BitVec 64))");
    let _ = writeln!(smt, "(declare-const parent_base (_ BitVec 64))");
    let _ = writeln!(smt, "(declare-const parent_len (_ BitVec 64))");
    let _ = writeln!(smt, "(declare-const split_at (_ BitVec 64))");
    let _ = writeln!(smt, "(declare-const left_off (_ BitVec 64))");
    let _ = writeln!(smt, "(declare-const right_off (_ BitVec 64))");
    let base_hex = bv64_hex(spec.parent_base);
    let plen_hex = bv64_hex(spec.parent_len);
    let lw_hex = bv64_hex(spec.left_write_width);
    let rw_hex = bv64_hex(spec.right_read_width);
    let _ = writeln!(smt, "(assert (= parent_base {base_hex}))");
    let _ = writeln!(smt, "(assert (= parent_len {plen_hex}))");
    let _ = writeln!(smt, "(assert (= split_at {}))", bv64_hex(spec.split_at));
    let _ = writeln!(
        smt,
        "(assert (= left_off {}))",
        bv64_hex(spec.left_write_off)
    );
    let _ = writeln!(
        smt,
        "(assert (= right_off {}))",
        bv64_hex(spec.right_read_off)
    );
    let _ = writeln!(
        smt,
        "(define-fun z64 ((x (_ BitVec 64))) (_ BitVec 128) ((_ zero_extend 64) x))"
    );
    let _ = writeln!(
        smt,
        "(define-fun in_left ((x (_ BitVec 128))) Bool \
         (and (bvule (bvadd (z64 parent_base) (z64 left_off)) x) \
              (bvult x (bvadd (bvadd (z64 parent_base) (z64 left_off)) (z64 {lw_hex})))))"
    );
    let _ = writeln!(
        smt,
        "(define-fun in_right ((x (_ BitVec 128))) Bool \
         (and (bvule (bvadd (bvadd (z64 parent_base) (z64 split_at)) (z64 right_off)) x) \
              (bvult x (bvadd (bvadd (bvadd (z64 parent_base) (z64 split_at)) (z64 right_off)) \
                              (z64 {rw_hex})))))"
    );
    let _ = writeln!(
        smt,
        "(define-fun bad_split () Bool (bvugt split_at parent_len))"
    );
    let _ = writeln!(
        smt,
        "(define-fun bad_left_oob () Bool \
         (bvugt (bvadd (z64 left_off) (z64 {lw_hex})) (z64 split_at)))"
    );
    let _ = writeln!(
        smt,
        "(define-fun bad_right_oob () Bool \
         (bvugt (bvadd (bvadd (z64 split_at) (z64 right_off)) (z64 {rw_hex})) (z64 parent_len)))"
    );
    let _ = writeln!(
        smt,
        "(define-fun bad_overlap () Bool (and (in_left (z64 p)) (in_right (z64 p))))"
    );
    let _ = writeln!(
        smt,
        "(define-fun bad_wrap () Bool (bvult (bvadd parent_base parent_len) parent_base))"
    );
    let _ = writeln!(
        smt,
        "(assert (or bad_split bad_left_oob bad_right_oob bad_overlap bad_wrap))"
    );
    let _ = writeln!(smt, "(check-sat)");
    let _ = writeln!(
        smt,
        "(get-value (p parent_base parent_len split_at left_off right_off))"
    );
    let syms = vec![
        ("p".to_string(), "p".to_string()),
        ("parent_base".to_string(), "parent_base".to_string()),
        ("parent_len".to_string(), "parent_len".to_string()),
        ("split_at".to_string(), "split_at".to_string()),
        ("left_off".to_string(), "left_off".to_string()),
        ("right_off".to_string(), "right_off".to_string()),
    ];
    match interpret_z3_exec(exec_z3_smt2(&z3_bin, &smt, config)) {
        ParsedZ3Response::Unsat => Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::SplitMutDisjointContract,
            true,
            None,
            None,
            BTreeMap::new(),
        )),
        ParsedZ3Response::Sat(raw) => Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::SplitMutDisjointContract,
            false,
            Some("split_mut_bounds_or_disjointness"),
            Some(format!(
                "split_at={} <= parent_len={}, left=[{}..+{}), right=[{}..+{})",
                spec.split_at,
                spec.parent_len,
                spec.left_write_off,
                spec.left_write_width,
                spec.right_read_off,
                spec.right_read_width
            )),
            map_model_bindings(&raw, &syms),
        )),
        ParsedZ3Response::Unknown(reason) => Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::SplitMutDisjointContract,
            false,
            Some("solver_unknown"),
            Some(reason),
            BTreeMap::new(),
        )),
    }
}

/// Specification of a single buffer slice read/write access contract for Z3 `QF_BV` checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BufferSliceAccessSpec {
    pub fn_name: String,
    pub slice_base: u64,
    pub slice_len: u64,
    pub slice_writable: bool,
    pub is_write: bool,
    pub access_off: u64,
    pub access_width: u64,
}

/// Verify a buffer-slice bounds + writability + no-wrap contract using untrusted Z3 `QF_BV`,
/// extracting exact failing `Vec<(String, i64)>` bindings on `sat`.
pub fn verify_buffer_slice_contract_with_z3(
    spec: &BufferSliceAccessSpec,
    config: &Z3OracleConfig,
) -> Result<Z3LoopHintVerification, Z3OracleError> {
    let Some(z3_bin) = discover_z3_binary(config) else {
        return Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::BufferSliceContract,
            false,
            Some("solver_unavailable"),
            Some(Z3_SEARCH_ORDER_DESC.to_string()),
            BTreeMap::new(),
        ));
    };
    let mut smt = String::with_capacity(768);
    let _ = writeln!(smt, "(set-logic QF_BV)");
    let _ = writeln!(smt, "(declare-const off (_ BitVec 64))");
    let _ = writeln!(smt, "(declare-const width (_ BitVec 64))");
    let _ = writeln!(smt, "(declare-const slice_len (_ BitVec 64))");
    let _ = writeln!(smt, "(assert (= off {}))", bv64_hex(spec.access_off));
    let _ = writeln!(smt, "(assert (= width {}))", bv64_hex(spec.access_width));
    let _ = writeln!(smt, "(assert (= slice_len {}))", bv64_hex(spec.slice_len));
    let base_hex = bv64_hex(spec.slice_base);
    let wr_bad = if spec.is_write && !spec.slice_writable {
        "true"
    } else {
        "false"
    };
    let _ = writeln!(
        smt,
        "(define-fun z64 ((x (_ BitVec 64))) (_ BitVec 128) ((_ zero_extend 64) x))"
    );
    let _ = writeln!(
        smt,
        "(define-fun bad_oob () Bool (bvugt (bvadd (z64 off) (z64 width)) (z64 slice_len)))"
    );
    let _ = writeln!(
        smt,
        "(define-fun bad_wrap () Bool \
         (bvugt (bvadd (z64 {base_hex}) (bvadd (z64 off) (z64 width))) \
                #x0000000000000000ffffffffffffffff))"
    );
    let _ = writeln!(smt, "(assert (or {wr_bad} bad_oob bad_wrap))");
    let _ = writeln!(smt, "(check-sat)");
    let _ = writeln!(smt, "(get-value (off width slice_len))");
    let syms = vec![
        ("off".to_string(), "off".to_string()),
        ("width".to_string(), "width".to_string()),
        ("slice_len".to_string(), "slice_len".to_string()),
    ];
    match interpret_z3_exec(exec_z3_smt2(&z3_bin, &smt, config)) {
        ParsedZ3Response::Unsat => Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::BufferSliceContract,
            true,
            None,
            None,
            BTreeMap::new(),
        )),
        ParsedZ3Response::Sat(raw) => Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::BufferSliceContract,
            false,
            Some("buffer_slice_bounds_or_writability"),
            Some(format!(
                "access=[{}..+{}) in slice_len={} (writable={}, is_write={})",
                spec.access_off,
                spec.access_width,
                spec.slice_len,
                spec.slice_writable,
                spec.is_write
            )),
            map_model_bindings(&raw, &syms),
        )),
        ParsedZ3Response::Unknown(reason) => Ok(Z3LoopHintVerification::seal(
            spec.fn_name.clone(),
            Z3ContractKind::BufferSliceContract,
            false,
            Some("solver_unknown"),
            Some(reason),
            BTreeMap::new(),
        )),
    }
}
