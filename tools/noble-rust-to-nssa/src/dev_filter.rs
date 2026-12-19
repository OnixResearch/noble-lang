#![forbid(unsafe_code)]
//! Incremental `--only <prefix_or_fn>` development filter returning a dedicated
//! private-constructor [`DevDiagnostic`] newtype (`admitted: false`, non-convertible
//! into any release/dossier receipt type; Never-Regress #15, #16).

use serde::Serialize;

use crate::ast::{
    AuthoringMetadata, LoweringDialect, SourceSpan, TranspileError, UntrustedProofHint,
    AUTHORITY_TARGET_EMITTED_NSSA_ONLY, MAX_SOURCE_BYTES,
};
use crate::c_subset::parse_c_subset_with_line_offset;
use crate::lexer::{lex_rust_subset_with_line_offset, Token, TokenKind};
use crate::lower::lower_parsed_fn_to_nssa_with_dialect;
use crate::parser::parse_rust_subset_with_line_offset;

/// Schema identifier for `--only` incremental development diagnostics.
pub const DEV_DIAGNOSTIC_SCHEMA: &str = "noble-r2n-dev-diagnostic/v1";

/// Fixed trust role stamped on every [`DevDiagnostic`] (strictly non-admittable).
pub const DEV_DIAGNOSTIC_TRUST_ROLE: &str = "untrusted_incremental_dev_filter_non_admittable";

/// Source chunk corresponding to one top-level function definition in a `.rs`/`.c` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleFunctionChunk {
    pub source: String,
    pub start_line: usize,
}

/// Splits a single- or multi-function Rust-subset or C-subset source file into top-level
/// function chunks (grouping leading comments/doc-contracts with each function body and
/// preserving exact 1-based starting line numbers).
pub fn split_module_functions(src: &str) -> Result<Vec<ModuleFunctionChunk>, TranspileError> {
    if src.len() > MAX_SOURCE_BYTES {
        return Err(TranspileError::new(
            "E_R2N_LEX",
            0,
            format!(
                "source length {} exceeds maximum {MAX_SOURCE_BYTES}",
                src.len()
            ),
        ));
    }

    let bytes = src.as_bytes();
    let mut chunks: Vec<ModuleFunctionChunk> = Vec::new();
    let mut chunk_start = 0usize;
    let mut chunk_start_line = 1usize;
    let mut depth = 0usize;
    let mut saw_brace = false;
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\n' {
            line = line.saturating_add(1);
            col = 1;
            i = i.saturating_add(1);
            continue;
        }
        // Skip line comments without affecting brace depth.
        if b == b'/' && i.saturating_add(1) < bytes.len() && bytes[i.saturating_add(1)] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i = i.saturating_add(1);
                col = col.saturating_add(1);
            }
            continue;
        }
        // Skip block comments without affecting brace depth.
        if b == b'/' && i.saturating_add(1) < bytes.len() && bytes[i.saturating_add(1)] == b'*' {
            let start_span = SourceSpan::new(line, col);
            i = i.saturating_add(2);
            col = col.saturating_add(2);
            let mut closed = false;
            while i.saturating_add(1) < bytes.len() {
                if bytes[i] == b'\n' {
                    line = line.saturating_add(1);
                    col = 1;
                    i = i.saturating_add(1);
                    continue;
                }
                if bytes[i] == b'*' && bytes[i.saturating_add(1)] == b'/' {
                    i = i.saturating_add(2);
                    col = col.saturating_add(2);
                    closed = true;
                    break;
                }
                i = i.saturating_add(1);
                col = col.saturating_add(1);
            }
            if !closed {
                return Err(TranspileError::with_span(
                    "E_R2N_LEX",
                    start_span,
                    "unterminated block comment",
                ));
            }
            continue;
        }

        if b == b'{' {
            depth = depth.saturating_add(1);
            saw_brace = true;
            i = i.saturating_add(1);
            col = col.saturating_add(1);
            continue;
        }
        if b == b'}' {
            if depth == 0 {
                return Err(TranspileError::with_span(
                    "E_R2N_PARSE",
                    SourceSpan::new(line, col),
                    "unexpected closing `}` outside function body",
                ));
            }
            depth = depth.saturating_sub(1);
            i = i.saturating_add(1);
            col = col.saturating_add(1);
            if depth == 0 && saw_brace {
                chunks.push(ModuleFunctionChunk {
                    source: src[chunk_start..i].to_string(),
                    start_line: chunk_start_line,
                });
                chunk_start = i;
                chunk_start_line = line;
                saw_brace = false;
            }
            continue;
        }

        i = i.saturating_add(1);
        col = col.saturating_add(1);
    }

    if depth != 0 {
        return Err(TranspileError::with_span(
            "E_R2N_PARSE",
            SourceSpan::new(line, col),
            "unterminated `{` block before end of file",
        ));
    }

    let trailing = &src[chunk_start..];
    if !trailing.trim().is_empty() {
        let lexed = lex_rust_subset_with_line_offset(trailing, chunk_start_line)?;
        if let Some(first) = lexed.tokens.first() {
            if first.kind != TokenKind::Eof {
                return Err(TranspileError::with_span(
                    "E_R2N_TRAILING_SOURCE",
                    first.span,
                    format!("unexpected trailing token `{:?}` outside function", first.kind),
                ));
            }
        }
    }

    if chunks.is_empty() {
        return Err(TranspileError::new(
            "E_R2N_PARSE",
            1,
            "no function definitions found in source",
        ));
    }

    Ok(chunks)
}

fn extract_chunk_header(tokens: &[Token]) -> Result<(String, bool), TranspileError> {
    let first = tokens.first().ok_or_else(|| {
        TranspileError::new("E_R2N_PARSE", 1, "empty function chunk")
    })?;
    let is_rust = matches!(first.kind, TokenKind::Pub | TokenKind::Fn);
    if is_rust {
        let mut idx = 0usize;
        if tokens.get(idx).is_some_and(|t| t.kind == TokenKind::Pub) {
            idx = idx.saturating_add(1);
        }
        if !tokens.get(idx).is_some_and(|t| t.kind == TokenKind::Fn) {
            return Err(TranspileError::with_span(
                "E_R2N_PARSE",
                first.span,
                "expected `fn` in Rust-subset function header",
            ));
        }
        idx = idx.saturating_add(1);
        match tokens.get(idx) {
            Some(Token {
                kind: TokenKind::Ident(name),
                span: _,
                start_byte: _,
                end_byte: _,
            }) => Ok((name.clone(), true)),
            Some(other) => Err(TranspileError::with_span(
                "E_R2N_PARSE",
                other.span,
                format!("expected function name identifier, got `{:?}`", other.kind),
            )),
            None => Err(TranspileError::with_span(
                "E_R2N_PARSE",
                first.span,
                "unexpected EOF after `fn`",
            )),
        }
    } else {
        // C header: `[static|inline]* [const] <ret_type> <name> (`
        for idx in 1..tokens.len() {
            if tokens[idx].kind == TokenKind::LParen {
                if let TokenKind::Ident(name) = &tokens[idx.saturating_sub(1)].kind {
                    return Ok((name.clone(), false));
                }
                break;
            }
        }
        Err(TranspileError::with_span(
            "E_R2N_PARSE",
            first.span,
            "could not determine C-subset function name before `(`",
        ))
    }
}

/// Structured error detail recorded inside [`DevFunctionResult`] when a matched function fails.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DevFunctionError {
    code: String,
    line: usize,
    column: usize,
    message: String,
    counterexample: Option<String>,
    hint: Option<String>,
}

impl DevFunctionError {
    fn from_transpile_error(err: TranspileError) -> Self {
        Self {
            code: err.code,
            line: err.line,
            column: err.column,
            message: err.message,
            counterexample: err.counterexample,
            hint: err.hint,
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub const fn line(&self) -> usize {
        self.line
    }

    pub const fn column(&self) -> usize {
        self.column
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn counterexample(&self) -> Option<&str> {
        self.counterexample.as_deref()
    }

    pub fn hint(&self) -> Option<&str> {
        self.hint.as_deref()
    }
}

/// Per-function incremental dev check/lift result inside [`DevDiagnostic`].
///
/// Private fields & zero `Deserialize` prevent forgery or conversion into release receipts.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DevFunctionResult {
    fn_name: String,
    lang: &'static str,
    ok: bool,
    ssa_blake3: Option<String>,
    arity: Option<usize>,
    num_slots: Option<usize>,
    frame_bytes: Option<usize>,
    precheck_vectors_run: usize,
    proof_hints: Vec<UntrustedProofHint>,
    error: Option<DevFunctionError>,
}

impl DevFunctionResult {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub const fn lang(&self) -> &'static str {
        self.lang
    }

    pub const fn ok(&self) -> bool {
        self.ok
    }

    pub fn ssa_blake3(&self) -> Option<&str> {
        self.ssa_blake3.as_deref()
    }

    pub const fn arity(&self) -> Option<usize> {
        self.arity
    }

    pub const fn num_slots(&self) -> Option<usize> {
        self.num_slots
    }

    pub const fn frame_bytes(&self) -> Option<usize> {
        self.frame_bytes
    }

    pub const fn precheck_vectors_run(&self) -> usize {
        self.precheck_vectors_run
    }

    pub fn proof_hints(&self) -> &[UntrustedProofHint] {
        &self.proof_hints
    }

    pub fn error(&self) -> Option<&DevFunctionError> {
        self.error.as_ref()
    }
}

/// Private inner payload of [`DevDiagnostic`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct DevDiagnosticInner {
    schema: &'static str,
    trust_role: &'static str,
    admitted: bool,
    partial_module_filter: bool,
    scaffolding_only: bool,
    authority_target: &'static str,
    metadata: AuthoringMetadata,
    filter: String,
    dialect: LoweringDialect,
    matched_functions: Vec<DevFunctionResult>,
    skipped_functions: Vec<String>,
    all_matched_ok: bool,
}

/// Private-constructor newtype returned exclusively by `--only <prefix_or_fn>`.
///
/// **Hard Type-Level Invariants (Never-Regress #15, #16):**
/// - Private constructor (`DevDiagnosticInner` is private to this module).
/// - `admitted()` is unconditionally `false` (NEVER admittable as a whole-module check).
/// - `partial_module_filter()` is unconditionally `true`.
/// - `scaffolding_only()` is unconditionally `true` and `authority_target()` is
///   unconditionally `"emitted_nssa_only"`.
/// - Zero `Deserialize` implementation and zero `From`/`Into`/`TryFrom` conversions
///   into `TranspileOutput`, `FrozenSpecDossier`, `LiftedDossierManifest`, or any receipt type.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct DevDiagnostic(DevDiagnosticInner);

impl DevDiagnostic {
    fn new_private(
        filter: String,
        dialect: LoweringDialect,
        matched_functions: Vec<DevFunctionResult>,
        skipped_functions: Vec<String>,
    ) -> Self {
        let all_matched_ok = !matched_functions.is_empty() && matched_functions.iter().all(|f| f.ok);
        Self(DevDiagnosticInner {
            schema: DEV_DIAGNOSTIC_SCHEMA,
            trust_role: DEV_DIAGNOSTIC_TRUST_ROLE,
            admitted: false,
            partial_module_filter: true,
            scaffolding_only: true,
            authority_target: AUTHORITY_TARGET_EMITTED_NSSA_ONLY,
            metadata: AuthoringMetadata::for_dialect(dialect),
            filter,
            dialect,
            matched_functions,
            skipped_functions,
            all_matched_ok,
        })
    }

    pub const fn schema(&self) -> &'static str {
        self.0.schema
    }

    pub const fn trust_role(&self) -> &'static str {
        self.0.trust_role
    }

    /// Always `false` — `--only` incremental output is NEVER admittable.
    pub const fn admitted(&self) -> bool {
        self.0.admitted
    }

    pub const fn partial_module_filter(&self) -> bool {
        self.0.partial_module_filter
    }

    pub const fn scaffolding_only(&self) -> bool {
        self.0.scaffolding_only
    }

    pub const fn authority_target(&self) -> &'static str {
        self.0.authority_target
    }

    pub const fn metadata(&self) -> &AuthoringMetadata {
        &self.0.metadata
    }

    pub fn filter(&self) -> &str {
        &self.0.filter
    }

    pub const fn dialect(&self) -> LoweringDialect {
        self.0.dialect
    }

    pub fn matched_functions(&self) -> &[DevFunctionResult] {
        &self.0.matched_functions
    }

    pub fn skipped_functions(&self) -> &[String] {
        &self.0.skipped_functions
    }

    pub const fn all_matched_ok(&self) -> bool {
        self.0.all_matched_ok
    }

    pub fn to_json_pretty(&self) -> Result<String, TranspileError> {
        serde_json::to_string_pretty(self).map_err(|e| {
            TranspileError::new(
                "E_R2N_JSON",
                0,
                format!("failed to serialize DevDiagnostic: {e}"),
            )
        })
    }
}

/// Runs incremental `--only <prefix_or_fn>` checking/lowering over a single- or multi-function
/// Rust-subset or C-subset source, skipping non-matching functions and returning a strictly
/// non-admittable [`DevDiagnostic`] newtype (`admitted == false`).
pub fn run_dev_only_filter(
    src: &str,
    filter: &str,
    dialect: LoweringDialect,
) -> Result<DevDiagnostic, TranspileError> {
    let trimmed = filter.trim();
    if trimmed.is_empty() {
        return Err(TranspileError::new(
            "E_R2N_INVALID_ONLY_FILTER",
            0,
            "`--only` filter must be a non-empty function name or prefix",
        )
        .with_hint("pass `--only <fn_name_or_prefix>`"));
    }

    let chunks = split_module_functions(src)?;
    let mut matched_functions = Vec::new();
    let mut skipped_functions = Vec::new();
    let mut all_names = Vec::with_capacity(chunks.len());

    for chunk in chunks {
        let lexed = lex_rust_subset_with_line_offset(&chunk.source, chunk.start_line)?;
        let (fn_name, is_rust) = extract_chunk_header(&lexed.tokens)?;
        all_names.push(fn_name.clone());

        let is_match = fn_name == trimmed || fn_name.starts_with(trimmed);
        if !is_match {
            skipped_functions.push(fn_name);
            continue;
        }

        let lang = if is_rust { "rust-subset" } else { "c-subset" };
        let parsed = if is_rust {
            parse_rust_subset_with_line_offset(&chunk.source, chunk.start_line)
        } else {
            parse_c_subset_with_line_offset(&chunk.source, chunk.start_line)
        };
        let lowered = parsed.and_then(|f| lower_parsed_fn_to_nssa_with_dialect(f, dialect));
        match lowered {
            Ok(out) => {
                matched_functions.push(DevFunctionResult {
                    fn_name: out.fn_name,
                    lang,
                    ok: true,
                    ssa_blake3: Some(out.ssa_blake3.as_str().to_string()),
                    arity: Some(out.arity),
                    num_slots: Some(out.num_slots),
                    frame_bytes: Some(out.frame_bytes),
                    precheck_vectors_run: out.precheck_vectors_run,
                    proof_hints: out.proof_hints,
                    error: None,
                });
            }
            Err(err) => {
                matched_functions.push(DevFunctionResult {
                    fn_name,
                    lang,
                    ok: false,
                    ssa_blake3: None,
                    arity: None,
                    num_slots: None,
                    frame_bytes: None,
                    precheck_vectors_run: 0,
                    proof_hints: lexed.proof_hints,
                    error: Some(DevFunctionError::from_transpile_error(err)),
                });
            }
        }
    }

    if matched_functions.is_empty() {
        return Err(TranspileError::new(
            "E_R2N_ONLY_NO_MATCH",
            0,
            format!(
                "`--only {trimmed}` matched 0 functions (available: {})",
                all_names.join(", ")
            ),
        )
        .with_hint("pass an exact function name or prefix matching at least one function"));
    }

    Ok(DevDiagnostic::new_private(
        trimmed.to_string(),
        dialect,
        matched_functions,
        skipped_functions,
    ))
}
