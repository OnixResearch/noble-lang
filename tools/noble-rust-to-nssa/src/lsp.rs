#![forbid(unsafe_code)]
//! Real JSON-RPC 2.0 Language Server Protocol (LSP) server for `tools/noble-rust-to-nssa`.
//!
//! Hexagonal FCIS architecture:
//! - Pure deterministic core ([`LspEngine`]): zero ambient I/O, zero wall-clock/RNG,
//!   bounded open-document map (`MAX_OPEN_DOCUMENTS = 256`), testable directly in-memory.
//! - Thin stdio framing shell ([`read_lsp_message`], [`write_lsp_message`], [`run_lsp_loop`],
//!   [`run_stdio_lsp`]): strict `Content-Length: N\r\n\r\n` LSP Base Protocol framing.
//!
//! **Honesty & TCB Invariant (Inv #1, #15):**
//! Every LSP diagnostic, hover tooltip, and capability response is strictly untrusted
//! authoring feedback (`execution_admitted: false`, `authority_target: "emitted_nssa_only"`).

use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

use serde_json::{json, Value};

use crate::ast::{
    AuthoringMetadata, LoweringDialect, RustFn, SourceSpan, TranspileError, TranspileOutput,
    AUTHORITY_TARGET_EMITTED_NSSA_ONLY,
};
use crate::contracts::{
    audit_loop_annotations, summarize_contracts, ContractSummary, LoopAnnotationInfo,
};
use crate::lower::lower_parsed_fn_to_nssa_with_dialect;
use crate::parser::parse_rust_subset;

pub const MAX_OPEN_DOCUMENTS: usize = 256;
pub const MAX_LSP_MESSAGE_BYTES: usize = 4 * 1024 * 1024;
const MAX_HOVER_NSSA_LINES: usize = 40;

const LSP_SEVERITY_ERROR: u64 = 1;
const LSP_SEVERITY_INFO: u64 = 3;
const LSP_SEVERITY_HINT: u64 = 4;

const JSONRPC_INVALID_REQUEST: i64 = -32600;
const JSONRPC_METHOD_NOT_FOUND: i64 = -32601;
const JSONRPC_INVALID_PARAMS: i64 = -32602;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LspDispatchResult {
    pub outgoing: Vec<Value>,
    pub should_exit: bool,
    pub exit_code: i32,
}

#[derive(Clone, Debug)]
struct AnalyzedOk {
    output: TranspileOutput,
    summary: ContractSummary,
    loops: Vec<LoopAnnotationInfo>,
}

#[derive(Clone, Debug)]
struct DocumentAnalysis {
    diagnostics: Vec<Value>,
    parsed_fn: Option<RustFn>,
    ok: Option<AnalyzedOk>,
    error: Option<TranspileError>,
}

#[derive(Clone, Debug)]
struct OpenDocument {
    uri: String,
    version: i64,
    text: String,
    analysis: DocumentAnalysis,
}

/// Pure deterministic LSP state machine (FCIS core).
#[derive(Clone, Debug)]
pub struct LspEngine {
    dialect: LoweringDialect,
    initialized: bool,
    shutdown_requested: bool,
    exit_requested: bool,
    documents: BTreeMap<String, OpenDocument>,
}

impl Default for LspEngine {
    fn default() -> Self {
        Self::new(LoweringDialect::Strict)
    }
}

impl LspEngine {
    pub fn new(dialect: LoweringDialect) -> Self {
        Self {
            dialect,
            initialized: false,
            shutdown_requested: false,
            exit_requested: false,
            documents: BTreeMap::new(),
        }
    }

    pub const fn dialect(&self) -> LoweringDialect {
        self.dialect
    }

    pub const fn is_initialized(&self) -> bool {
        self.initialized
    }

    pub const fn is_shutdown_requested(&self) -> bool {
        self.shutdown_requested
    }

    pub const fn is_exit_requested(&self) -> bool {
        self.exit_requested
    }

    pub fn open_document_count(&self) -> usize {
        self.documents.len()
    }

    /// Handles one parsed JSON-RPC 2.0 request or notification and returns outgoing
    /// JSON-RPC responses/notifications plus lifecycle exit signal.
    pub fn handle_message(&mut self, msg: &Value) -> LspDispatchResult {
        let id = msg.get("id").cloned();
        let Some(method) = msg.get("method").and_then(Value::as_str) else {
            if let Some(req_id) = id {
                return LspDispatchResult {
                    outgoing: vec![jsonrpc_error(
                        req_id,
                        JSONRPC_INVALID_REQUEST,
                        "missing JSON-RPC `method` field",
                    )],
                    should_exit: false,
                    exit_code: 0,
                };
            }
            return LspDispatchResult {
                outgoing: Vec::new(),
                should_exit: false,
                exit_code: 0,
            };
        };

        if method == "exit" {
            self.exit_requested = true;
            return LspDispatchResult {
                outgoing: Vec::new(),
                should_exit: true,
                exit_code: if self.shutdown_requested { 0 } else { 1 },
            };
        }

        if self.shutdown_requested {
            let outgoing = match id {
                Some(req_id) => vec![jsonrpc_error(
                    req_id,
                    JSONRPC_INVALID_REQUEST,
                    "server is shutting down; only `exit` notification is permitted",
                )],
                None => Vec::new(),
            };
            return LspDispatchResult {
                outgoing,
                should_exit: false,
                exit_code: 0,
            };
        }

        let params = msg.get("params");
        match method {
            "initialize" => {
                if let Some(dialect_str) = params
                    .and_then(|p| p.get("initializationOptions"))
                    .and_then(|o| o.get("dialect"))
                    .and_then(Value::as_str)
                {
                    if let Ok(parsed) = LoweringDialect::parse_cli_flag(dialect_str) {
                        self.dialect = parsed;
                    }
                }
                self.initialized = true;
                let meta = AuthoringMetadata::for_dialect(self.dialect);
                let result = json!({
                    "capabilities": {
                        "textDocumentSync": 1,
                        "hoverProvider": true,
                        "codeActionProvider": true,
                        "completionProvider": {
                            "triggerCharacters": [".", "@", "#"]
                        }
                    },
                    "serverInfo": {
                        "name": "noble-rust-to-nssa-lsp",
                        "version": env!("CARGO_PKG_VERSION"),
                        "dialect": self.dialect.as_str(),
                        "scaffolding_only": meta.scaffolding_only(),
                        "authority_target": meta.authority_target(),
                        "source_verified": meta.source_verified(),
                        "execution_admitted": meta.execution_admitted()
                    }
                });
                LspDispatchResult {
                    outgoing: id
                        .map(|req_id| jsonrpc_result(req_id, result))
                        .into_iter()
                        .collect(),
                    should_exit: false,
                    exit_code: 0,
                }
            }
            "initialized" => LspDispatchResult {
                outgoing: Vec::new(),
                should_exit: false,
                exit_code: 0,
            },
            "shutdown" => {
                self.shutdown_requested = true;
                LspDispatchResult {
                    outgoing: id
                        .map(|req_id| jsonrpc_result(req_id, Value::Null))
                        .into_iter()
                        .collect(),
                    should_exit: false,
                    exit_code: 0,
                }
            }
            "textDocument/didOpen" => {
                let outgoing = self.handle_did_open(params);
                LspDispatchResult {
                    outgoing,
                    should_exit: false,
                    exit_code: 0,
                }
            }
            "textDocument/didChange" => {
                let outgoing = self.handle_did_change(params);
                LspDispatchResult {
                    outgoing,
                    should_exit: false,
                    exit_code: 0,
                }
            }
            "textDocument/didClose" => {
                let outgoing = self.handle_did_close(params);
                LspDispatchResult {
                    outgoing,
                    should_exit: false,
                    exit_code: 0,
                }
            }
            "textDocument/hover" => {
                let outgoing = match id {
                    Some(req_id) => vec![self.handle_hover(req_id, params)],
                    None => Vec::new(),
                };
                LspDispatchResult {
                    outgoing,
                    should_exit: false,
                    exit_code: 0,
                }
            }
            "textDocument/codeAction" => {
                let outgoing = match id {
                    Some(req_id) => vec![self.handle_code_action(req_id, params)],
                    None => Vec::new(),
                };
                LspDispatchResult {
                    outgoing,
                    should_exit: false,
                    exit_code: 0,
                }
            }
            "textDocument/completion" => {
                let outgoing = match id {
                    Some(req_id) => vec![self.handle_completion(req_id, params)],
                    None => Vec::new(),
                };
                LspDispatchResult {
                    outgoing,
                    should_exit: false,
                    exit_code: 0,
                }
            }
            other => {
                let outgoing = match id {
                    Some(req_id) => vec![jsonrpc_error(
                        req_id,
                        JSONRPC_METHOD_NOT_FOUND,
                        &format!("unsupported LSP method `{other}`"),
                    )],
                    None => Vec::new(),
                };
                LspDispatchResult {
                    outgoing,
                    should_exit: false,
                    exit_code: 0,
                }
            }
        }
    }

    fn handle_did_open(&mut self, params: Option<&Value>) -> Vec<Value> {
        let Some(td) = params.and_then(|p| p.get("textDocument")) else {
            return Vec::new();
        };
        let Some(uri) = td.get("uri").and_then(Value::as_str) else {
            return Vec::new();
        };
        let Some(text) = td.get("text").and_then(Value::as_str) else {
            return Vec::new();
        };
        let version = td.get("version").and_then(Value::as_i64).unwrap_or(0);

        if !self.documents.contains_key(uri) && self.documents.len() >= MAX_OPEN_DOCUMENTS {
            if let Some(first_key) = self.documents.keys().next().cloned() {
                self.documents.remove(&first_key);
            }
        }

        let analysis = analyze_document(text, self.dialect);
        let notif = publish_diagnostics_notification(uri, version, &analysis.diagnostics);
        self.documents.insert(
            uri.to_string(),
            OpenDocument {
                uri: uri.to_string(),
                version,
                text: text.to_string(),
                analysis,
            },
        );
        vec![notif]
    }

    fn handle_did_change(&mut self, params: Option<&Value>) -> Vec<Value> {
        let Some(p) = params else {
            return Vec::new();
        };
        let Some(td) = p.get("textDocument") else {
            return Vec::new();
        };
        let Some(uri) = td.get("uri").and_then(Value::as_str) else {
            return Vec::new();
        };
        let version = td.get("version").and_then(Value::as_i64).unwrap_or(0);
        let Some(changes) = p.get("contentChanges").and_then(Value::as_array) else {
            return Vec::new();
        };

        if !self.documents.contains_key(uri) && self.documents.len() >= MAX_OPEN_DOCUMENTS {
            if let Some(first_key) = self.documents.keys().next().cloned() {
                self.documents.remove(&first_key);
            }
        }

        let mut text = self
            .documents
            .get(uri)
            .map(|d| d.text.clone())
            .unwrap_or_default();
        for ch in changes {
            let Some(new_text) = ch.get("text").and_then(Value::as_str) else {
                continue;
            };
            if let Some(range) = ch.get("range") {
                if let Some(updated) = apply_incremental_change(&text, range, new_text) {
                    text = updated;
                }
            } else {
                text = new_text.to_string();
            }
        }

        let analysis = analyze_document(&text, self.dialect);
        let notif = publish_diagnostics_notification(uri, version, &analysis.diagnostics);
        self.documents.insert(
            uri.to_string(),
            OpenDocument {
                uri: uri.to_string(),
                version,
                text,
                analysis,
            },
        );
        vec![notif]
    }

    fn handle_did_close(&mut self, params: Option<&Value>) -> Vec<Value> {
        let Some(uri) = params
            .and_then(|p| p.get("textDocument"))
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
        else {
            return Vec::new();
        };
        let version = self
            .documents
            .remove(uri)
            .map(|d| d.version)
            .unwrap_or(0);
        vec![publish_diagnostics_notification(uri, version, &[])]
    }

    fn handle_hover(&self, req_id: Value, params: Option<&Value>) -> Value {
        let Some(uri) = params
            .and_then(|p| p.get("textDocument"))
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
        else {
            return jsonrpc_error(req_id, JSONRPC_INVALID_PARAMS, "missing textDocument.uri");
        };
        let Some(doc) = self.documents.get(uri) else {
            return jsonrpc_result(req_id, Value::Null);
        };

        let markdown = if let Some(ok) = &doc.analysis.ok {
            render_ok_hover(ok)
        } else if let Some(err) = &doc.analysis.error {
            render_error_hover(err, doc.analysis.parsed_fn.as_ref())
        } else {
            return jsonrpc_result(req_id, Value::Null);
        };

        jsonrpc_result(
            req_id,
            json!({
                "contents": {
                    "kind": "markdown",
                    "value": markdown
                }
            }),
        )
    }

    fn handle_code_action(&self, req_id: Value, params: Option<&Value>) -> Value {
        let Some(p) = params else {
            return jsonrpc_error(req_id, JSONRPC_INVALID_PARAMS, "missing codeAction params");
        };
        let Some(uri) = p
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str)
        else {
            return jsonrpc_error(req_id, JSONRPC_INVALID_PARAMS, "missing textDocument.uri");
        };
        let Some(doc) = self.documents.get(uri) else {
            return jsonrpc_result(req_id, json!([]));
        };

        let req_start_line = p
            .get("range")
            .and_then(|r| r.get("start"))
            .and_then(|s| s.get("line"))
            .and_then(Value::as_u64)
            .map(|l| l as usize);
        let req_end_line = p
            .get("range")
            .and_then(|r| r.get("end"))
            .and_then(|e| e.get("line"))
            .and_then(Value::as_u64)
            .map(|l| l as usize);

        let actions = build_code_actions(doc, req_start_line, req_end_line);
        jsonrpc_result(req_id, Value::Array(actions))
    }

    fn handle_completion(&self, req_id: Value, params: Option<&Value>) -> Value {
        let Some(p) = params else {
            return jsonrpc_error(req_id, JSONRPC_INVALID_PARAMS, "missing completion params");
        };
        let uri = p
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(Value::as_str);
        let line = p
            .get("position")
            .and_then(|pos| pos.get("line"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let character = p
            .get("position")
            .and_then(|pos| pos.get("character"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;

        let doc = uri.and_then(|u| self.documents.get(u));
        let items = build_completions(doc, line, character);
        jsonrpc_result(
            req_id,
            json!({
                "isIncomplete": false,
                "items": items
            }),
        )
    }
}

/* =========================================================================
 * Document Analysis & Diagnostic Construction
 * ========================================================================= */

fn analyze_document(text: &str, dialect: LoweringDialect) -> DocumentAnalysis {
    let parsed_fn = match parse_rust_subset(text) {
        Ok(func) => func,
        Err(err) => {
            let diag = error_to_diagnostic(text, &err);
            return DocumentAnalysis {
                diagnostics: vec![diag],
                parsed_fn: None,
                ok: None,
                error: Some(err),
            };
        }
    };

    let summary = summarize_contracts(&parsed_fn);
    let loops = audit_loop_annotations(&parsed_fn);
    let fn_line = parsed_fn.line;
    let fn_col = parsed_fn.column;

    match lower_parsed_fn_to_nssa_with_dialect(parsed_fn.clone(), dialect) {
        Ok(output) => {
            let mut diagnostics = Vec::new();
            let info_range = span_to_lsp_range(text, SourceSpan::new(fn_line, fn_col));
            diagnostics.push(json!({
                "range": info_range,
                "severity": LSP_SEVERITY_INFO,
                "code": "NSSA_READY",
                "source": "noble-rust-to-nssa",
                "message": format!(
                    "Lowered `{}` to canonical .nssa (ssa_blake3={}, slots={}, frame={}B, hoisted_bounds={}, precheck_vectors={}; execution_admitted=false, authority_target={})",
                    output.fn_name,
                    output.ssa_blake3,
                    output.num_slots,
                    output.frame_bytes,
                    output.hoisted_bounds_count,
                    output.precheck_vectors_run,
                    AUTHORITY_TARGET_EMITTED_NSSA_ONLY
                ),
                "data": {
                    "fn_name": output.fn_name,
                    "ssa_blake3": output.ssa_blake3.as_str(),
                    "hoisted_bounds_count": output.hoisted_bounds_count,
                    "execution_admitted": false,
                    "authority_target": AUTHORITY_TARGET_EMITTED_NSSA_ONLY
                }
            }));

            for lp in &loops {
                if !lp.has_cut {
                    let cut_pred = format_default_cut_predicate(&lp.iter, &lp.end_source);
                    diagnostics.push(json!({
                        "range": span_to_lsp_range(text, lp.span),
                        "severity": LSP_SEVERITY_HINT,
                        "code": "NSSA_LOOP_CUT_HINT",
                        "source": "noble-rust-to-nssa",
                        "message": format!(
                            "Loop `for {} in 0..{}` has no `// @cut` solver hint; consider adding `// @cut {cut_pred}` (erased from .nssa)",
                            lp.iter,
                            if lp.end_source.is_empty() { "N" } else { lp.end_source.as_str() }
                        ),
                        "data": {
                            "iter": lp.iter,
                            "end_source": lp.end_source,
                            "execution_admitted": false
                        }
                    }));
                }
            }

            DocumentAnalysis {
                diagnostics,
                parsed_fn: Some(parsed_fn),
                ok: Some(AnalyzedOk {
                    output,
                    summary,
                    loops,
                }),
                error: None,
            }
        }
        Err(err) => {
            let diag = error_to_diagnostic(text, &err);
            DocumentAnalysis {
                diagnostics: vec![diag],
                parsed_fn: Some(parsed_fn),
                ok: None,
                error: Some(err),
            }
        }
    }
}

fn error_to_diagnostic(text: &str, err: &TranspileError) -> Value {
    let range = span_to_lsp_range(text, err.span());
    let mut msg = err.message.clone();
    if let Some(cex) = &err.counterexample {
        msg.push_str(&format!("\ncounterexample: {cex}"));
    }
    if let Some(hint) = &err.hint {
        msg.push_str(&format!("\nhint: {hint}"));
    }
    json!({
        "range": range,
        "severity": LSP_SEVERITY_ERROR,
        "code": err.code,
        "source": "noble-rust-to-nssa",
        "message": msg,
        "data": {
            "code": err.code,
            "line": err.line,
            "column": err.column,
            "counterexample": err.counterexample,
            "hint": err.hint,
            "execution_admitted": false,
            "authority_target": AUTHORITY_TARGET_EMITTED_NSSA_ONLY
        }
    })
}

fn span_to_lsp_range(text: &str, span: SourceSpan) -> Value {
    let zero_line = span.line.saturating_sub(1);
    let zero_col = span.column.saturating_sub(1);
    let line_str = text.lines().nth(zero_line).unwrap_or("");
    let line_utf16_len = line_str.encode_utf16().count();
    let start_char = zero_col.min(line_utf16_len);
    let end_char = if line_utf16_len > start_char {
        line_utf16_len
    } else {
        start_char.saturating_add(1)
    };
    json!({
        "start": { "line": zero_line, "character": start_char },
        "end": { "line": zero_line, "character": end_char }
    })
}

fn render_ok_hover(ok: &AnalyzedOk) -> String {
    let all_lines: Vec<&str> = ok.output.nssa_source.lines().collect();
    let excerpt = if all_lines.len() > MAX_HOVER_NSSA_LINES {
        format!(
            "{}\n// ... ({} more lines)",
            all_lines[..MAX_HOVER_NSSA_LINES].join("\n"),
            all_lines.len().saturating_sub(MAX_HOVER_NSSA_LINES)
        )
    } else {
        all_lines.join("\n")
    };
    format!(
        "### Noble SSA (`{}`)\n\
         - **Canonical `ssa_blake3`:** `{}`\n\
         - **Dialect:** `{}` | **Slots:** `{}` | **Frame:** `{} B` | **Hoisted loop bounds:** `{}`\n\
         - **Trust:** untrusted authoring preflight (`execution_admitted: false`, `authority_target: {}`)\n\n\
         #### Contract Summary\n\
         {}\n\n\
         #### Lowered `.nssa` Excerpt\n\
         ```nssa\n\
         {}\n\
         ```",
        ok.output.fn_name,
        ok.output.ssa_blake3,
        ok.output.dialect.as_str(),
        ok.output.num_slots,
        ok.output.frame_bytes,
        ok.output.hoisted_bounds_count,
        AUTHORITY_TARGET_EMITTED_NSSA_ONLY,
        ok.summary.render_markdown(),
        excerpt
    )
}

fn render_error_hover(err: &TranspileError, parsed_fn: Option<&RustFn>) -> String {
    let mut out = format!(
        "### Noble SSA Preflight Error (`{}`)\n\
         - **Message:** {}\n\
         - **Trust:** untrusted authoring preflight (`execution_admitted: false`)",
        err.code, err.message
    );
    if let Some(cex) = &err.counterexample {
        out.push_str(&format!("\n- **Counterexample:** `{cex}`"));
    }
    if let Some(hint) = &err.hint {
        out.push_str(&format!("\n- **Hint:** {hint}"));
    }
    if let Some(func) = parsed_fn {
        let summary = summarize_contracts(func);
        out.push_str(&format!(
            "\n\n#### Declared Contracts (`{}`)\n{}",
            func.name,
            summary.render_markdown()
        ));
    }
    out
}

/* =========================================================================
 * CodeAction Quick-Fixes
 * ========================================================================= */

fn line_leading_indent(text: &str, zero_based_line: usize) -> String {
    text.lines()
        .nth(zero_based_line)
        .map(|l| {
            l.chars()
                .take_while(|c| *c == ' ' || *c == '\t')
                .collect::<String>()
        })
        .unwrap_or_else(|| "    ".to_string())
}

fn format_default_cut_predicate(iter: &str, end_source: &str) -> String {
    let bound = if end_source.trim().is_empty() {
        "len"
    } else {
        end_source.trim()
    };
    format!("{iter} < {bound}")
}

fn extract_oob_extent(msg: &str) -> Option<u64> {
    let marker = "declared extent ";
    let idx = msg.find(marker)?;
    let rest = &msg[idx.saturating_add(marker.len())..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse::<u64>().ok()
}

fn extract_index_expr_on_line(line: &str) -> Option<String> {
    let open = line.find('[')?;
    let after = &line[open.saturating_add(1)..];
    let close = after.find(']')?;
    let inner = after[..close].trim();
    if inner.is_empty() {
        None
    } else {
        Some(inner.to_string())
    }
}

fn extract_uninit_decl_line(msg: &str) -> Option<usize> {
    let marker = "declared at line ";
    let idx = msg.find(marker)?;
    let rest = &msg[idx.saturating_add(marker.len())..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse::<usize>().ok()
}

fn build_code_actions(
    doc: &OpenDocument,
    req_start_line: Option<usize>,
    req_end_line: Option<usize>,
) -> Vec<Value> {
    let mut actions = Vec::new();
    let uri = doc.uri.as_str();

    if let Some(err) = &doc.analysis.error {
        let err_zero_line = err.line.saturating_sub(1);
        let in_range = match (req_start_line, req_end_line) {
            (Some(s), Some(e)) => err_zero_line >= s.saturating_sub(2) && err_zero_line <= e.saturating_add(2),
            _ => true,
        };
        if in_range {
            match err.code.as_str() {
                "E_R2N_OOB_BOUNDARY" => {
                    let extent = extract_oob_extent(&err.message).unwrap_or(64);
                    let line_text = doc.text.lines().nth(err_zero_line).unwrap_or("");
                    let idx_expr =
                        extract_index_expr_on_line(line_text).unwrap_or_else(|| "idx".to_string());
                    let indent = line_leading_indent(&doc.text, err_zero_line);
                    let guard_line = format!("{indent}if ({idx_expr}) >= {extent}u64 {{ return -1i64; }}\n");
                    actions.push(json!({
                        "title": format!("Insert pre-wrap bounds guard `if ({idx_expr}) >= {extent}u64 {{ return -1i64; }}`"),
                        "kind": "quickfix",
                        "isPreferred": true,
                        "edit": {
                            "changes": {
                                uri: [{
                                    "range": {
                                        "start": { "line": err_zero_line, "character": 0 },
                                        "end": { "line": err_zero_line, "character": 0 }
                                    },
                                    "newText": guard_line
                                }]
                            }
                        }
                    }));

                    if let Some(func) = &doc.analysis.parsed_fn {
                        let fn_zero_line = func.line.saturating_sub(1);
                        if let Some(scalar_param) = func.params.iter().find(|p| !p.ty.is_buf()) {
                            let req_line =
                                format!("#[requires({} <= {extent})]\n", scalar_param.name);
                            actions.push(json!({
                                "title": format!("Add pre-wrap contract `#[requires({} <= {extent})]`", scalar_param.name),
                                "kind": "quickfix",
                                "edit": {
                                    "changes": {
                                        uri: [{
                                            "range": {
                                                "start": { "line": fn_zero_line, "character": 0 },
                                                "end": { "line": fn_zero_line, "character": 0 }
                                            },
                                            "newText": req_line
                                        }]
                                    }
                                }
                            }));
                        }
                    }
                }
                "E_R2N_CHECKED_MISSING_BUF_BOUND" => {
                    let fn_zero_line = doc
                        .analysis
                        .parsed_fn
                        .as_ref()
                        .map(|f| f.line.saturating_sub(1))
                        .unwrap_or(0);
                    actions.push(json!({
                        "title": "Add `@pre readable_const 0 64` buffer extent precondition",
                        "kind": "quickfix",
                        "isPreferred": true,
                        "edit": {
                            "changes": {
                                uri: [{
                                    "range": {
                                        "start": { "line": fn_zero_line, "character": 0 },
                                        "end": { "line": fn_zero_line, "character": 0 }
                                    },
                                    "newText": "/// @pre readable_const 0 64\n"
                                }]
                            }
                        }
                    }));
                }
                "E_R2N_OVERFLOW_BOUNDARY" => {
                    let indent = line_leading_indent(&doc.text, err_zero_line);
                    let comment = format!(
                        "{indent}// TODO: add pre-wrap guard or switch to `.wrapping_add`/`.wrapping_sub`\n"
                    );
                    actions.push(json!({
                        "title": "Insert pre-wrap overflow guard placeholder before failing arithmetic",
                        "kind": "quickfix",
                        "edit": {
                            "changes": {
                                uri: [{
                                    "range": {
                                        "start": { "line": err_zero_line, "character": 0 },
                                        "end": { "line": err_zero_line, "character": 0 }
                                    },
                                    "newText": comment
                                }]
                            }
                        }
                    }));
                }
                "E_R2N_UNINIT_VAR" => {
                    let decl_line = extract_uninit_decl_line(&err.message)
                        .unwrap_or(err.line)
                        .saturating_sub(1);
                    if let Some(raw_line) = doc.text.lines().nth(decl_line) {
                        if let Some(semi_byte) = raw_line.rfind(';') {
                            let semi_col = raw_line[..semi_byte].encode_utf16().count();
                            actions.push(json!({
                                "title": "Initialize variable with default `= 0u64` at declaration",
                                "kind": "quickfix",
                                "isPreferred": true,
                                "edit": {
                                    "changes": {
                                        uri: [{
                                            "range": {
                                                "start": { "line": decl_line, "character": semi_col },
                                                "end": { "line": decl_line, "character": semi_col.saturating_add(1) }
                                            },
                                            "newText": " = 0u64;"
                                        }]
                                    }
                                }
                            }));
                        }
                    }
                }
                "E_R2N_MATCH_NON_EXHAUSTIVE" => {
                    let indent = line_leading_indent(&doc.text, err_zero_line);
                    actions.push(json!({
                        "title": "Insert catch-all wildcard arm `_ => { ... }`",
                        "kind": "quickfix",
                        "edit": {
                            "changes": {
                                uri: [{
                                    "range": {
                                        "start": { "line": err_zero_line.saturating_add(1), "character": 0 },
                                        "end": { "line": err_zero_line.saturating_add(1), "character": 0 }
                                    },
                                    "newText": format!("{indent}    _ => 0u64,\n")
                                }]
                            }
                        }
                    }));
                }
                _ => {}
            }
        }
    }

    // Propose `// @cut` and `#[invariant(...)]` quick-fixes for any parsed `for` loops lacking them
    let loops = if let Some(ok) = &doc.analysis.ok {
        ok.loops.clone()
    } else if let Some(func) = &doc.analysis.parsed_fn {
        audit_loop_annotations(func)
    } else {
        Vec::new()
    };

    for lp in loops {
        let loop_zero_line = lp.span.line.saturating_sub(1);
        let loop_end_zero = lp.end_line.saturating_sub(1);
        let overlaps = match (req_start_line, req_end_line) {
            (Some(s), Some(e)) => e >= loop_zero_line && s <= loop_end_zero,
            _ => true,
        };
        if !overlaps {
            continue;
        }
        let indent = line_leading_indent(&doc.text, loop_zero_line);
        let cut_pred = format_default_cut_predicate(&lp.iter, &lp.end_source);
        if !lp.has_cut {
            let insert_line = loop_zero_line.saturating_add(1);
            actions.push(json!({
                "title": format!("Insert `// @cut {cut_pred}` loop annotation"),
                "kind": "quickfix",
                "edit": {
                    "changes": {
                        uri: [{
                            "range": {
                                "start": { "line": insert_line, "character": 0 },
                                "end": { "line": insert_line, "character": 0 }
                            },
                            "newText": format!("{indent}    // @cut {cut_pred}\n")
                        }]
                    }
                }
            }));
        }
        if !lp.has_invariant {
            let inv_pred = format!(
                "{} <= {}",
                lp.iter,
                if lp.end_source.trim().is_empty() {
                    "len"
                } else {
                    lp.end_source.trim()
                }
            );
            actions.push(json!({
                "title": format!("Insert `#[invariant({inv_pred})]` on `for` loop"),
                "kind": "quickfix",
                "edit": {
                    "changes": {
                        uri: [{
                            "range": {
                                "start": { "line": loop_zero_line, "character": 0 },
                                "end": { "line": loop_zero_line, "character": 0 }
                            },
                            "newText": format!("{indent}#[invariant({inv_pred})]\n")
                        }]
                    }
                }
            }));
        }
    }

    actions
}

/* =========================================================================
 * Context-Aware Completions
 * ========================================================================= */

fn build_completions(doc: Option<&OpenDocument>, line: usize, character: usize) -> Vec<Value> {
    let mut items = Vec::new();
    let prefix = doc
        .and_then(|d| d.text.lines().nth(line))
        .map(|l| {
            let end = utf16_col_to_byte_offset(l, character);
            &l[..end]
        })
        .unwrap_or("");

    // After `.`, offer POD struct fields (if base matches a struct var/type) + safe arithmetic methods
    if prefix.trim_end().ends_with('.') {
        if let Some(func) = doc.and_then(|d| d.analysis.parsed_fn.as_ref()) {
            for s in &func.structs {
                for f in &s.fields {
                    items.push(json!({
                        "label": f.name,
                        "kind": 5,
                        "detail": format!("{}.{}: {:?} (POD struct field)", s.name, f.name, f.ty),
                        "insertText": f.name
                    }));
                }
            }
        }
        for (method, detail) in [
            ("wrapping_add", "fn wrapping_add(rhs) -> Self (total modular add)"),
            ("wrapping_sub", "fn wrapping_sub(rhs) -> Self (total modular sub)"),
            ("wrapping_mul", "fn wrapping_mul(rhs) -> Self (total modular mul)"),
            ("wrapping_neg", "fn wrapping_neg() -> Self (two's complement neg)"),
            ("rotate_left", "fn rotate_left(k) -> Self (width-exact bit rotate)"),
            ("rotate_right", "fn rotate_right(k) -> Self (width-exact bit rotate)"),
        ] {
            items.push(json!({
                "label": method,
                "kind": 2,
                "detail": detail,
                "insertText": format!("{method}()")
            }));
        }
        return items;
    }

    // Contract attributes & annotations
    for (label, insert, detail) in [
        ("#[requires(...)]", "#[requires(len <= 64)]", "Function precondition contract"),
        ("#[ensures(...)]", "#[ensures(ret >= 0)]", "Function postcondition contract"),
        ("#[invariant(...)]", "#[invariant(i <= len)]", "Loop invariant annotation"),
        ("// @cut", "// @cut i < len", "Erased untrusted solver proof-cut hint"),
        ("// @model", "// @model ret == acc", "Erased untrusted mathematical model hint"),
        ("/// @pre readable_const", "/// @pre readable_const 0 64", "Constant readable slice byte extent"),
        ("/// @pre readable_slice", "/// @pre readable_slice 0 1 64", "Parameterized readable slice extent"),
        ("/// @pre arg_bounds", "/// @pre arg_bounds 1 0 64", "Scalar argument range bounds"),
        ("/// @ct", "/// @ct public(len) secret(key)", "Constant-time secret-taint policy"),
    ] {
        items.push(json!({
            "label": label,
            "kind": 15,
            "detail": detail,
            "insertText": insert
        }));
    }

    // Builtin memory helpers & language constructs
    for (label, kind, detail) in [
        ("struct", 14, "Declare a POD struct (lowered to scalar SSA values)"),
        ("match", 14, "Exhaustive integer tag match (requires final `_` arm)"),
        ("for", 14, "Bounded `for i in 0..len` loop with pre-wrap bounds hoisting"),
        ("read_u8", 3, "read_u8(buf, off) -> u8"),
        ("read_u16_le", 3, "read_u16_le(buf, off) -> u64"),
        ("read_u32_le", 3, "read_u32_le(buf, off) -> u32"),
        ("read_u64_le", 3, "read_u64_le(buf, off) -> u64"),
        ("write_u8", 3, "write_u8(buf, off, val)"),
        ("write_u32_le", 3, "write_u32_le(buf, off, val)"),
        ("write_u64_le", 3, "write_u64_le(buf, off, val)"),
        ("rotl32", 3, "rotl32(val, k) -> u32"),
        ("rotr32", 3, "rotr32(val, k) -> u32"),
        ("rotl64", 3, "rotl64(val, k) -> u64"),
        ("rotr64", 3, "rotr64(val, k) -> u64"),
    ] {
        items.push(json!({
            "label": label,
            "kind": kind,
            "detail": detail,
            "insertText": label
        }));
    }

    // In-scope parameters and POD struct types
    if let Some(func) = doc.and_then(|d| d.analysis.parsed_fn.as_ref()) {
        for p in &func.params {
            items.push(json!({
                "label": p.name,
                "kind": 6,
                "detail": format!("param {}: {:?}", p.name, p.ty),
                "insertText": p.name
            }));
        }
        for s in &func.structs {
            items.push(json!({
                "label": s.name,
                "kind": 22,
                "detail": format!("POD struct {} ({} fields)", s.name, s.fields.len()),
                "insertText": s.name
            }));
        }
    }

    items
}

/* =========================================================================
 * Incremental Text Edit & JSON-RPC Helpers
 * ========================================================================= */

/// Converts a 0-based LSP UTF-16 character column within a single line into a guaranteed-valid
/// UTF-8 byte boundary inside `line` (never panics on multi-byte UTF-8 or surrogate pairs).
fn utf16_col_to_byte_offset(line: &str, target_utf16_col: usize) -> usize {
    let mut utf16_pos = 0usize;
    for (byte_idx, ch) in line.char_indices() {
        if utf16_pos >= target_utf16_col {
            return byte_idx;
        }
        let next_utf16 = utf16_pos.saturating_add(ch.len_utf16());
        if next_utf16 > target_utf16_col {
            // Target lands mid-surrogate-pair: snap cleanly to the start of this char.
            return byte_idx;
        }
        utf16_pos = next_utf16;
    }
    line.len()
}

fn line_col_to_byte_offset(text: &str, target_line: usize, target_col: usize) -> usize {
    let mut cur_line = 0usize;
    let mut line_start = 0usize;
    for (idx, b) in text.bytes().enumerate() {
        if cur_line == target_line {
            let line_end = text[line_start..]
                .find('\n')
                .map(|rel| line_start.saturating_add(rel))
                .unwrap_or(text.len());
            let line_slice = &text[line_start..line_end];
            return line_start.saturating_add(utf16_col_to_byte_offset(line_slice, target_col));
        }
        if b == b'\n' {
            cur_line = cur_line.saturating_add(1);
            line_start = idx.saturating_add(1);
        }
    }
    if cur_line == target_line {
        let line_slice = &text[line_start..];
        line_start.saturating_add(utf16_col_to_byte_offset(line_slice, target_col))
    } else {
        text.len()
    }
}

fn apply_incremental_change(text: &str, range: &Value, replacement: &str) -> Option<String> {
    let s_line = range.get("start")?.get("line")?.as_u64()? as usize;
    let s_col = range.get("start")?.get("character")?.as_u64()? as usize;
    let e_line = range.get("end")?.get("line")?.as_u64()? as usize;
    let e_col = range.get("end")?.get("character")?.as_u64()? as usize;
    let start_off = line_col_to_byte_offset(text, s_line, s_col);
    let end_off = line_col_to_byte_offset(text, e_line, e_col);
    if start_off > end_off || end_off > text.len() {
        return None;
    }
    let mut out = String::with_capacity(
        text.len()
            .saturating_sub(end_off.saturating_sub(start_off))
            .saturating_add(replacement.len()),
    );
    out.push_str(&text[..start_off]);
    out.push_str(replacement);
    out.push_str(&text[end_off..]);
    Some(out)
}

fn publish_diagnostics_notification(uri: &str, version: i64, diagnostics: &[Value]) -> Value {
    json!({
        "jsonrpc": "2.0",
        "method": "textDocument/publishDiagnostics",
        "params": {
            "uri": uri,
            "version": version,
            "diagnostics": diagnostics
        }
    })
}

fn jsonrpc_result(id: Value, result: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result
    })
}

fn jsonrpc_error(id: Value, code: i64, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": message
        }
    })
}

/* =========================================================================
 * Stdio Framing Shell (`Content-Length: N\r\n\r\n`)
 * ========================================================================= */

/// Encodes one JSON-RPC message with LSP `Content-Length: N\r\n\r\n` framing.
pub fn encode_lsp_frame(msg: &Value) -> Result<Vec<u8>, String> {
    let body = serde_json::to_vec(msg).map_err(|e| format!("serialize LSP JSON: {e}"))?;
    let header = format!("Content-Length: {}\r\n\r\n", body.len());
    let mut out = Vec::with_capacity(header.len().saturating_add(body.len()));
    out.extend_from_slice(header.as_bytes());
    out.extend_from_slice(&body);
    Ok(out)
}

/// Writes one JSON-RPC message with `Content-Length: N\r\n\r\n` framing and flushes.
pub fn write_lsp_message<W: Write>(writer: &mut W, msg: &Value) -> Result<(), String> {
    let frame = encode_lsp_frame(msg)?;
    writer
        .write_all(&frame)
        .map_err(|e| format!("write LSP frame: {e}"))?;
    writer
        .flush()
        .map_err(|e| format!("flush LSP frame: {e}"))
}

/// Reads one `Content-Length: N\r\n\r\n` framed JSON-RPC message. Returns `Ok(None)` on clean EOF.
pub fn read_lsp_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>, String> {
    let mut content_length: Option<usize> = None;
    let mut saw_header = false;
    loop {
        let mut line = String::new();
        let n = reader
            .read_line(&mut line)
            .map_err(|e| format!("read LSP header: {e}"))?;
        if n == 0 {
            if !saw_header {
                return Ok(None);
            }
            return Err("unexpected EOF inside LSP headers".to_string());
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            if saw_header {
                break;
            }
            continue;
        }
        saw_header = true;
        if let Some((name, val)) = trimmed.split_once(':') {
            if name.trim().eq_ignore_ascii_case("Content-Length") {
                let len = val
                    .trim()
                    .parse::<usize>()
                    .map_err(|e| format!("invalid Content-Length `{val}`: {e}"))?;
                if len > MAX_LSP_MESSAGE_BYTES {
                    return Err(format!(
                        "LSP Content-Length {len} exceeds maximum {MAX_LSP_MESSAGE_BYTES}"
                    ));
                }
                content_length = Some(len);
            }
        }
    }

    let len = content_length
        .ok_or_else(|| "missing Content-Length header in LSP frame".to_string())?;
    let mut buf = vec![0u8; len];
    reader
        .read_exact(&mut buf)
        .map_err(|e| format!("read LSP body ({len} bytes): {e}"))?;
    let parsed: Value =
        serde_json::from_slice(&buf).map_err(|e| format!("parse LSP JSON body: {e}"))?;
    Ok(Some(parsed))
}

/// Drives an [`LspEngine`] over arbitrary `BufRead` / `Write` streams until `exit` or EOF.
pub fn run_lsp_loop<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    engine: &mut LspEngine,
) -> Result<i32, String> {
    while let Some(msg) = read_lsp_message(reader)? {
        let res = engine.handle_message(&msg);
        for out_msg in &res.outgoing {
            write_lsp_message(writer, out_msg)?;
        }
        if res.should_exit {
            return Ok(res.exit_code);
        }
    }
    Ok(0)
}

/// Runs the JSON-RPC 2.0 LSP server over process stdin/stdout.
pub fn run_stdio_lsp(dialect: LoweringDialect) -> Result<i32, String> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();
    let mut engine = LspEngine::new(dialect);
    run_lsp_loop(&mut reader, &mut writer, &mut engine)
}
