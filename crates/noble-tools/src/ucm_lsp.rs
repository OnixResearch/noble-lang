#![forbid(unsafe_code)]
//! Lightweight stdio JSON-RPC 2.0 Language Server Protocol daemon for `noble ucm lsp`.
//!
//! Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`,
//! zero lint suppressions, zero inline unit tests, zero struct wildcards).
//!
//! Honest boundary: `noble ucm lsp` provides live `.nssa` diagnostics, content-addressed
//! `#hash` / UCM path hover (including reverse-dependency callers and Pareto multi-ISA
//! frontier entries), jump-to-definition (`noble-ucm:///`), `workspace/symbol` search,
//! live multi-syntax CAS projection (`noble/virtualDocument`), inline `textDocument/inlayHint`
//! annotations, and declarative `textDocument/codeAction` commands.
//! It always reports `execution_admitted: false`; executable RX sealing remains strictly
//! gated by typed Gate 17 `.npkg` v3 admission.

use core::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use noble_lower::structured_frontend::{
    lower_structured_unit_to_nssa, LoweredStructuredProgram, StructuredContractKind,
};
use noble_ssa_ast::ast::MemRegionClass;
use noble_store_core::core::{reject_duplicate_json_keys, Blake3Hex32, CoreError};
use noble_store_core::flat_dag_store::{get_flat_dag, get_store_world_prog_dag};
use noble_store_core::fs_slot::{reject_symlink_in_path, resolve_out_dir_path};
use noble_store_core::local_disk::{
    read_proof_cache_root_file, AtomicWorldRootRef, LocalOfflineStore, ShardedDiskBlobStore,
};
use noble_store_core::merkle_world::{
    hamt_get, load_pareto_frontier, load_world_root, pareto_frontier_key, ParetoCandidate,
    MAX_HAMT_DEPTH, MAX_HAMT_REACHABLE_BLOBS,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_store_core::ucm_effects::{
    derive_nfd1_effect_profile, EffectMask, EFFECT_CALL_SW, EFFECT_MEM_READ, EFFECT_MEM_WRITE,
    EFFECT_WORLD_TOKEN,
};
use noble_store_core::ucm_namespace::{
    find_terms, preview_update_frontier, NamespaceSnapshot, TermBinding, TermMatch, TermQuery,
    UcmPath, MAX_UCM_PATH_BYTES,
};
use noble_store_core::ucm_proof_cache::{
    cache_hamt_key, decode_proof_cache_hamt_node, validate_hamt_leaf_path_prefix, ProofCacheEntry,
    ProofCacheHamtNode, ProofCachePayload,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_ext::flat_ssa_dag::{DagDigest, FlatDagArena, FlatDagNode};
use serde_json::{json, Map, Value};

use crate::nfd1_view::{render_store_world_prog_view, DagViewStyle};
use crate::ucm_cache_cli::map_npc1_store_err;
use crate::ucm_cli::{
    derive_view_fn_name, has_structured_nsrc_header, is_nsrc_path_or_uri, load_branch_snapshot,
    map_flat_err, map_store_err, open_existing_store_if_present, parse_and_lower_nssa_bytes,
    resolve_term_selector, ucm_usage_err, BranchName, UcmCliError, DEFAULT_UCM_BRANCH,
    E_NUCM_AMBIGUOUS_HASH, E_NUCM_BRANCH_NOT_FOUND, E_NUCM_IO, E_NUCM_JSON_ENCODE, E_NUCM_STORE,
};
use crate::z3_contract_oracle::{
    parse_contract_spec_block, run_z3_contract_oracle, Z3OracleConfig, Z3OracleVerdict,
};

/// Maximum accepted LSP JSON-RPC payload size (`1 MiB`).
pub const MAX_LSP_MESSAGE_BYTES: usize = 1024 * 1024;
/// Maximum byte length of a single LSP header line (`4 KiB`).
pub const MAX_LSP_HEADER_LINE_BYTES: usize = 4096;
/// Maximum number of header lines accepted per LSP frame.
pub const MAX_LSP_HEADER_COUNT: usize = 16;
/// Maximum number of simultaneously open documents tracked in memory.
pub const MAX_LSP_OPEN_DOCS: usize = 128;
/// Maximum UTF-8 byte length tracked for a single open document (`512 KiB`).
pub const MAX_LSP_DOC_BYTES: usize = 512 * 1024;
/// Maximum JSON-RPC messages handled in a single LSP session.
pub const MAX_LSP_MESSAGES_PER_SESSION: usize = 100_000;
/// Maximum symbols returned by a single `workspace/symbol` request.
pub const MAX_LSP_SYMBOLS: usize = 200;
/// Maximum inlay hints returned by a single `textDocument/inlayHint` request.
pub const MAX_LSP_INLAY_HINTS: usize = 256;
/// Maximum hash-prefix tokens scanned per `textDocument/inlayHint` request.
pub const MAX_LSP_INLAY_HASH_SCANS: usize = 1024;
/// Maximum code actions returned by a single `textDocument/codeAction` request.
pub const MAX_LSP_CODE_ACTIONS: usize = 32;
/// Maximum `params.context.only` kind entries accepted per `textDocument/codeAction` request.
pub const MAX_LSP_CODE_ACTION_ONLY_KINDS: usize = 64;
/// Maximum UTF-8 byte length accepted for each `params.context.only` kind string.
pub const MAX_LSP_CODE_ACTION_KIND_BYTES: usize = 128;
/// Maximum UTF-8 byte length accepted for `workspace/symbol` query strings.
pub const MAX_LSP_QUERY_BYTES: usize = 256;
/// Maximum UTF-8 byte length accepted for document URIs.
pub const MAX_LSP_URI_BYTES: usize = 4096;
/// Maximum token length extracted during hover / go-to-definition.
const MAX_LSP_TOKEN_BYTES: usize = 256;
/// Maximum reverse-dependency callers rendered inline in hover markdown.
const MAX_HOVER_CALLERS: usize = 32;

/// Server name advertised in LSP `initialize` response.
pub const LSP_SERVER_NAME: &str = "noble-ucm-lsp";
/// Diagnostic source label emitted in `textDocument/publishDiagnostics`.
pub const LSP_DIAGNOSTIC_SOURCE: &str = "noble-ucm-lsp";

/// Fail-closed error code: malformed LSP header framing or protocol violation.
pub const E_NUCM_LSP_PROTOCOL: &str = "E_NUCM_LSP_PROTOCOL";
/// Fail-closed error code: `Content-Length` exceeds [`MAX_LSP_MESSAGE_BYTES`].
pub const E_NUCM_LSP_FRAME_TOO_LARGE: &str = "E_NUCM_LSP_FRAME_TOO_LARGE";
/// Fail-closed error code: LSP `exit` notification received prior to `shutdown`.
pub const E_NUCM_LSP_UNCLEAN_EXIT: &str = "E_NUCM_LSP_UNCLEAN_EXIT";
/// Fail-closed error code: open-document capacity or document size limit exceeded.
pub const E_NUCM_LSP_CAPACITY: &str = "E_NUCM_LSP_CAPACITY";
/// Diagnostic code emitted when the untrusted live Z3 `QF_BV` oracle refutes a contract clause.
pub const E_Z3_COUNTEREXAMPLE: &str = "E_Z3_COUNTEREXAMPLE";
/// Bounded Z3 solver timeout in seconds for interactive LSP checks.
const LSP_Z3_TIMEOUT_SECS: u64 = 3;

const RPC_PARSE_ERROR: i64 = -32700;
const RPC_INVALID_REQUEST: i64 = -32600;
const RPC_METHOD_NOT_FOUND: i64 = -32601;
const RPC_INVALID_PARAMS: i64 = -32602;
const RPC_INTERNAL_ERROR: i64 = -32603;
const RPC_SERVER_NOT_INITIALIZED: i64 = -32002;

const CANONICAL_ISA_PROFILES: [NpkgCoreIsaProfile; 6] = [
    NpkgCoreIsaProfile::X86_64Avx512Vl,
    NpkgCoreIsaProfile::X86_64Avx2,
    NpkgCoreIsaProfile::X86_64Baseline,
    NpkgCoreIsaProfile::Aarch64Neon,
    NpkgCoreIsaProfile::Wasm32,
    NpkgCoreIsaProfile::Riscv64,
];

/// Usage text for `noble ucm lsp`.
pub const UCM_LSP_USAGE: &str = "\
usage: noble ucm lsp --store <dir> [--branch main]
  Start the bounded stdio JSON-RPC 2.0 Language Server Protocol daemon over a Noble UCM store.";

/// CLI entrypoint for `noble ucm lsp`.
pub fn run_ucm_lsp_cli(args: &[String]) -> Result<(), UcmCliError> {
    let parsed = parse_lsp_cli_args(args)?;
    if parsed.help {
        println!("{UCM_LSP_USAGE}");
        return Ok(());
    }
    let raw_store = parsed
        .store
        .ok_or_else(|| ucm_usage_err("missing required `--store <dir>` for `noble ucm lsp`"))?;
    let resolved_store = validate_store_dir_path(&raw_store)?;
    let raw_branch = match parsed.branch.as_deref() {
        Some(name) => name,
        None => DEFAULT_UCM_BRANCH,
    };
    let branch = BranchName::parse(raw_branch)?;

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();
    run_lsp_session(&mut reader, &mut writer, &resolved_store, branch.as_str())
}

/// Run a bounded JSON-RPC 2.0 LSP session over any [`BufRead`] / [`Write`] pair.
pub fn run_lsp_session<R: BufRead, W: Write>(
    reader: &mut R,
    writer: &mut W,
    store_dir: &Path,
    branch: &str,
) -> Result<(), UcmCliError> {
    let resolved_store = validate_store_dir_path(store_dir)?;
    let parsed_branch = BranchName::parse(branch)?;
    let mut server = UcmLspServer::new(resolved_store, parsed_branch);
    let mut messages_handled = 0usize;

    loop {
        if messages_handled >= MAX_LSP_MESSAGES_PER_SESSION {
            return Err(UcmCliError::fail(
                E_NUCM_LSP_PROTOCOL,
                format!("exceeded MAX_LSP_MESSAGES_PER_SESSION ({MAX_LSP_MESSAGES_PER_SESSION})"),
            ));
        }
        match read_lsp_frame(reader)? {
            FrameReadOutcome::Eof => return Ok(()),
            FrameReadOutcome::FrameError {
                rpc_code,
                error_code,
                message,
            } => {
                let err_resp = make_rpc_error(Value::Null, rpc_code, error_code, &message);
                write_lsp_frame(writer, &err_resp)?;
                return Err(UcmCliError::fail(error_code, message));
            }
            FrameReadOutcome::Payload(payload) => {
                messages_handled = messages_handled.saturating_add(1);
                let action = server.handle_raw_payload(&payload, writer)?;
                match action {
                    SessionAction::Continue => {}
                    SessionAction::ExitClean => return Ok(()),
                    SessionAction::ExitUnclean => {
                        return Err(UcmCliError::fail(
                            E_NUCM_LSP_UNCLEAN_EXIT,
                            "LSP `exit` notification received before `shutdown` request",
                        ));
                    }
                }
            }
        }
    }
}

struct ParsedLspCliArgs {
    store: Option<PathBuf>,
    branch: Option<String>,
    help: bool,
}

fn parse_lsp_cli_args(args: &[String]) -> Result<ParsedLspCliArgs, UcmCliError> {
    let mut store: Option<PathBuf> = None;
    let mut branch: Option<String> = None;
    let mut help = false;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                help = true;
                i = i.saturating_add(1);
            }
            "--store" => {
                let val = next_flag_val(args, i, "--store")?;
                set_once_path(&mut store, val, "--store")?;
                i = i.saturating_add(2);
            }
            "--branch" => {
                let val = next_flag_val(args, i, "--branch")?;
                set_once_str(&mut branch, val, "--branch")?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some(val) = other.strip_prefix("--store=") {
                    set_once_path(&mut store, val, "--store")?;
                } else if let Some(val) = other.strip_prefix("--branch=") {
                    set_once_str(&mut branch, val, "--branch")?;
                } else {
                    return Err(ucm_usage_err(format!(
                        "unexpected argument `{other}` for `noble ucm lsp`"
                    )));
                }
                i = i.saturating_add(1);
            }
        }
    }
    Ok(ParsedLspCliArgs {
        store,
        branch,
        help,
    })
}

fn next_flag_val<'a>(args: &'a [String], idx: usize, flag: &str) -> Result<&'a str, UcmCliError> {
    let val = args
        .get(idx.saturating_add(1))
        .ok_or_else(|| ucm_usage_err(format!("{flag} requires a value for `noble ucm lsp`")))?;
    if val.is_empty() || val.starts_with("--") {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `noble ucm lsp`"
        )));
    }
    Ok(val.as_str())
}

fn set_once_path(slot: &mut Option<PathBuf>, val: &str, flag: &str) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `noble ucm lsp`"
        )));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!(
            "duplicate {flag} for `noble ucm lsp`"
        )));
    }
    *slot = Some(PathBuf::from(val));
    Ok(())
}

fn set_once_str(slot: &mut Option<String>, val: &str, flag: &str) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `noble ucm lsp`"
        )));
    }
    if slot.is_some() {
        return Err(ucm_usage_err(format!(
            "duplicate {flag} for `noble ucm lsp`"
        )));
    }
    *slot = Some(val.to_string());
    Ok(())
}

fn validate_store_dir_path(store_dir: &Path) -> Result<PathBuf, UcmCliError> {
    let resolved = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    reject_symlink_in_path(&resolved, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink in store path: {e}")))?;
    Ok(resolved)
}

enum HeaderLine {
    Eof,
    Truncated,
    TooLong,
    Line(Vec<u8>),
}

enum FrameReadOutcome {
    Eof,
    Payload(Vec<u8>),
    FrameError {
        rpc_code: i64,
        error_code: &'static str,
        message: String,
    },
}

fn read_bounded_header_line<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<HeaderLine, UcmCliError> {
    let mut buf: Vec<u8> = Vec::new();
    loop {
        let available = match reader.fill_buf() {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => {
                return Err(UcmCliError::fail(
                    E_NUCM_IO,
                    format!("read LSP header: {e}"),
                ));
            }
        };
        if available.is_empty() {
            if buf.is_empty() {
                return Ok(HeaderLine::Eof);
            }
            return Ok(HeaderLine::Truncated);
        }
        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
            let chunk = &available[..nl_pos];
            let next_len = buf.len().saturating_add(chunk.len());
            if next_len > max_bytes {
                reader.consume(nl_pos.saturating_add(1));
                return Ok(HeaderLine::TooLong);
            }
            buf.extend_from_slice(chunk);
            reader.consume(nl_pos.saturating_add(1));
            if buf.last() == Some(&b'\r') {
                let _ = buf.pop();
            }
            return Ok(HeaderLine::Line(buf));
        }
        let avail_len = available.len();
        let next_len = buf.len().saturating_add(avail_len);
        if next_len > max_bytes {
            reader.consume(avail_len);
            return Ok(HeaderLine::TooLong);
        }
        buf.extend_from_slice(available);
        reader.consume(avail_len);
    }
}

fn trim_ascii_http_ws(raw: &str) -> &str {
    raw.trim_matches(|c| c == ' ' || c == '\t')
}

enum ContentLengthParse {
    Invalid,
    Zero,
    TooLarge(String),
    Valid(usize),
}

fn parse_strict_content_length(raw: &str) -> ContentLengthParse {
    let trimmed = trim_ascii_http_ws(raw);
    if trimmed.is_empty() || !trimmed.bytes().all(|b| b.is_ascii_digit()) {
        return ContentLengthParse::Invalid;
    }
    match trimmed.parse::<usize>() {
        Ok(0) => ContentLengthParse::Zero,
        Ok(n) if n > MAX_LSP_MESSAGE_BYTES => ContentLengthParse::TooLarge(format!(
            "Content-Length {n} exceeds MAX_LSP_MESSAGE_BYTES ({MAX_LSP_MESSAGE_BYTES})"
        )),
        Ok(n) => ContentLengthParse::Valid(n),
        Err(_) => ContentLengthParse::TooLarge(format!(
            "Content-Length exceeds MAX_LSP_MESSAGE_BYTES ({MAX_LSP_MESSAGE_BYTES})"
        )),
    }
}

fn frame_protocol_err(message: impl Into<String>) -> FrameReadOutcome {
    FrameReadOutcome::FrameError {
        rpc_code: RPC_INVALID_REQUEST,
        error_code: E_NUCM_LSP_PROTOCOL,
        message: message.into(),
    }
}

fn parse_lsp_header_line(
    bytes: &[u8],
    content_length: &mut Option<usize>,
) -> Option<FrameReadOutcome> {
    let Ok(line_str) = core::str::from_utf8(bytes) else {
        return Some(frame_protocol_err("non-UTF-8 LSP header line"));
    };
    let Some((name, val)) = line_str.split_once(':') else {
        return Some(frame_protocol_err(
            "malformed LSP header missing `:` separator",
        ));
    };
    if !trim_ascii_http_ws(name).eq_ignore_ascii_case("content-length") {
        return None;
    }
    if content_length.is_some() {
        return Some(frame_protocol_err("duplicate Content-Length header"));
    }
    match parse_strict_content_length(val) {
        ContentLengthParse::Invalid => Some(frame_protocol_err(
            "invalid non-decimal Content-Length value",
        )),
        ContentLengthParse::Zero => Some(frame_protocol_err(
            "Content-Length must be greater than zero",
        )),
        ContentLengthParse::TooLarge(message) => Some(FrameReadOutcome::FrameError {
            rpc_code: RPC_INVALID_REQUEST,
            error_code: E_NUCM_LSP_FRAME_TOO_LARGE,
            message,
        }),
        ContentLengthParse::Valid(parsed_len) => {
            *content_length = Some(parsed_len);
            None
        }
    }
}

fn read_lsp_frame<R: BufRead>(reader: &mut R) -> Result<FrameReadOutcome, UcmCliError> {
    let mut content_length: Option<usize> = None;
    let mut header_count = 0usize;

    loop {
        match read_bounded_header_line(reader, MAX_LSP_HEADER_LINE_BYTES)? {
            HeaderLine::Eof if header_count == 0 => return Ok(FrameReadOutcome::Eof),
            HeaderLine::Eof => return Ok(frame_protocol_err("unexpected EOF inside LSP headers")),
            HeaderLine::Truncated => {
                return Ok(frame_protocol_err(
                    "truncated LSP header line without newline",
                ));
            }
            HeaderLine::TooLong => {
                return Ok(frame_protocol_err(format!(
                    "LSP header line exceeds {MAX_LSP_HEADER_LINE_BYTES} bytes"
                )));
            }
            HeaderLine::Line(bytes) if bytes.is_empty() => {
                if header_count == 0 {
                    return Ok(frame_protocol_err("missing required Content-Length header"));
                }
                break;
            }
            HeaderLine::Line(bytes) => {
                header_count = header_count.saturating_add(1);
                if header_count > MAX_LSP_HEADER_COUNT {
                    return Ok(frame_protocol_err(format!(
                        "LSP header count exceeds maximum ({MAX_LSP_HEADER_COUNT})"
                    )));
                }
                if let Some(err) = parse_lsp_header_line(&bytes, &mut content_length) {
                    return Ok(err);
                }
            }
        }
    }

    let Some(body_len) = content_length else {
        return Ok(frame_protocol_err("missing required Content-Length header"));
    };

    let mut body = vec![0u8; body_len];
    if let Err(err) = reader.read_exact(&mut body) {
        return Ok(frame_protocol_err(format!(
            "failed reading {body_len}-byte LSP body: {err}"
        )));
    }
    Ok(FrameReadOutcome::Payload(body))
}

fn write_lsp_frame<W: Write>(writer: &mut W, payload: &Value) -> Result<(), UcmCliError> {
    let body = serde_json::to_vec(payload)
        .map_err(|e| UcmCliError::fail(E_NUCM_JSON_ENCODE, format!("encode LSP JSON: {e}")))?;
    let header = format!("Content-Length: {}\r\n\r\n", body.len());
    writer
        .write_all(header.as_bytes())
        .and_then(|()| writer.write_all(&body))
        .and_then(|()| writer.flush())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write LSP frame: {e}")))
}

fn make_rpc_result(id: Value, result: Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result,
    })
}

fn make_rpc_error(id: Value, code: i64, error_code: &str, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": message,
            "data": {
                "error_code": error_code,
            }
        }
    })
}

fn is_valid_rpc_id(val: &Value) -> bool {
    val.is_string() || val.is_number() || val.is_null()
}

fn hex_prefix8(digest: &Blake3Hex32) -> String {
    let full = digest.to_hex();
    match full.get(..8) {
        Some(prefix) => prefix.to_string(),
        None => full,
    }
}

fn hex_prefix16(digest: &Blake3Hex32) -> String {
    let full = digest.to_hex();
    match full.get(..16) {
        Some(prefix) => prefix.to_string(),
        None => full,
    }
}

fn make_ucm_uri(branch: &BranchName, path: &str, dag_root: &Blake3Hex32) -> String {
    format!(
        "noble-ucm:///{}/{}#{}",
        branch.as_str(),
        path,
        hex_prefix16(dag_root)
    )
}

fn make_ucm_style_uri(
    branch: &BranchName,
    path: &str,
    dag_root: &Blake3Hex32,
    style: DagViewStyle,
) -> String {
    format!(
        "noble-ucm:///{}/{}#{}?style={}",
        branch.as_str(),
        path,
        hex_prefix16(dag_root),
        style.as_str()
    )
}

fn zero_range_json() -> Value {
    json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": 0, "character": 0 },
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DocAnalysisTrigger {
    DidOpen,
    DidChange,
    DidSave,
}

impl DocAnalysisTrigger {
    const fn run_live_z3(self) -> bool {
        match self {
            Self::DidOpen | Self::DidSave => true,
            Self::DidChange => false,
        }
    }

    const fn refresh_live_cache(self) -> bool {
        match self {
            Self::DidSave => true,
            Self::DidOpen | Self::DidChange => false,
        }
    }
}

enum SessionAction {
    Continue,
    ExitClean,
    ExitUnclean,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StaticEffectTag {
    Pure,
    MemRead,
    MemWrite,
    World,
}

impl StaticEffectTag {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Pure => "PURE",
            Self::MemRead => "MEM_R",
            Self::MemWrite => "MEM_W",
            Self::World => "WORLD",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProofCacheBadge {
    ProofAdmitted,
    OptionBProofCached,
    PureTestCached,
    Unproved,
}

impl ProofCacheBadge {
    const fn as_str(self) -> &'static str {
        match self {
            Self::ProofAdmitted => "[ProofAdmitted]",
            Self::OptionBProofCached => "[OptionBProof Cached]",
            Self::PureTestCached => "[PureTest Cached]",
            Self::Unproved => "[Unproved]",
        }
    }
}

struct Npc1ProofMetric {
    isa_tag: String,
    proven_step_bound: u64,
    proven_stack_bytes: u64,
    checker_id: String,
}

struct LiveNpc1Summary {
    option_b_proofs: Vec<Npc1ProofMetric>,
    pure_test_passed: usize,
    pure_test_failed: usize,
    silicon_fuzz_count: usize,
}

impl LiveNpc1Summary {
    const fn empty() -> Self {
        Self {
            option_b_proofs: Vec::new(),
            pure_test_passed: 0,
            pure_test_failed: 0,
            silicon_fuzz_count: 0,
        }
    }

    fn badge(&self, has_pareto_proof_admitted: bool) -> ProofCacheBadge {
        if has_pareto_proof_admitted {
            ProofCacheBadge::ProofAdmitted
        } else if !self.option_b_proofs.is_empty() {
            ProofCacheBadge::OptionBProofCached
        } else if self.pure_test_passed > 0 {
            ProofCacheBadge::PureTestCached
        } else {
            ProofCacheBadge::Unproved
        }
    }
}

struct AnalyzedDocument {
    fn_name: String,
    arity: usize,
    dag_nodes: usize,
    dag_root: Blake3Hex32,
    dag_blob: Blake3Hex32,
    signature_digest: Blake3Hex32,
    ssa_blake3: String,
    static_stack_bytes: usize,
    static_effect: StaticEffectTag,
    body_effect_mask: EffectMask,
    has_world_token: bool,
    static_ct_level: u8,
}

enum Z3HoverSummary {
    Counterexample {
        failing_clause: String,
        bindings: BTreeMap<String, u64>,
    },
    UnsatHintOnly {
        checked_clauses: usize,
    },
    SolverUnavailable {
        searched: &'static str,
    },
    Unknown {
        reason: String,
    },
}

struct OpenDocument {
    version: Option<i64>,
    text: String,
    is_nsrc: bool,
    analyzed: Option<AnalyzedDocument>,
    z3_summary: Option<Z3HoverSummary>,
}

struct UcmLspServer {
    store_dir: PathBuf,
    branch: BranchName,
    initialize_received: bool,
    shutdown_requested: bool,
    docs: BTreeMap<String, OpenDocument>,
}

struct ParsedRpcEnvelope {
    id: Option<Value>,
    method: String,
    params: Option<Value>,
}

fn parse_rpc_json_value(payload: &[u8]) -> Result<Value, Value> {
    if let Err(core_err) = reject_duplicate_json_keys(payload) {
        let rpc_code = if matches!(core_err, CoreError::DuplicateJsonKey(_)) {
            RPC_INVALID_REQUEST
        } else {
            RPC_PARSE_ERROR
        };
        return Err(make_rpc_error(
            Value::Null,
            rpc_code,
            E_NUCM_LSP_PROTOCOL,
            &format!("JSON validation failed: {core_err}"),
        ));
    }
    serde_json::from_slice(payload).map_err(|err| {
        make_rpc_error(
            Value::Null,
            RPC_PARSE_ERROR,
            E_NUCM_LSP_PROTOCOL,
            &format!("JSON parse error: {err}"),
        )
    })
}

fn parse_rpc_envelope(payload: &[u8]) -> Result<ParsedRpcEnvelope, Value> {
    let msg = parse_rpc_json_value(payload)?;
    let Some(obj) = msg.as_object() else {
        return Err(make_rpc_error(
            Value::Null,
            RPC_INVALID_REQUEST,
            E_NUCM_LSP_PROTOCOL,
            "JSON-RPC message must be a JSON object",
        ));
    };

    let id = match obj.get("id") {
        None => None,
        Some(id_val) if is_valid_rpc_id(id_val) => Some(id_val.clone()),
        Some(_) => {
            return Err(make_rpc_error(
                Value::Null,
                RPC_INVALID_REQUEST,
                E_NUCM_LSP_PROTOCOL,
                "JSON-RPC `id` must be string, number, or null",
            ));
        }
    };
    let resp_id = match id {
        Some(ref v) => v.clone(),
        None => Value::Null,
    };

    if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return Err(make_rpc_error(
            resp_id,
            RPC_INVALID_REQUEST,
            E_NUCM_LSP_PROTOCOL,
            "JSON-RPC `jsonrpc` field must equal \"2.0\"",
        ));
    }

    let Some(method) = obj
        .get("method")
        .and_then(Value::as_str)
        .filter(|m| !m.trim().is_empty())
    else {
        return Err(make_rpc_error(
            resp_id,
            RPC_INVALID_REQUEST,
            E_NUCM_LSP_PROTOCOL,
            "JSON-RPC `method` must be a non-empty string",
        ));
    };

    Ok(ParsedRpcEnvelope {
        id,
        method: method.to_string(),
        params: obj.get("params").cloned(),
    })
}

impl UcmLspServer {
    fn new(store_dir: PathBuf, branch: BranchName) -> Self {
        Self {
            store_dir,
            branch,
            initialize_received: false,
            shutdown_requested: false,
            docs: BTreeMap::new(),
        }
    }

    fn handle_raw_payload<W: Write>(
        &mut self,
        payload: &[u8],
        writer: &mut W,
    ) -> Result<SessionAction, UcmCliError> {
        let envelope = match parse_rpc_envelope(payload) {
            Ok(env) => env,
            Err(err_resp) => {
                write_lsp_frame(writer, &err_resp)?;
                return Ok(SessionAction::Continue);
            }
        };

        if envelope.method == "exit" {
            if self.shutdown_requested {
                return Ok(SessionAction::ExitClean);
            }
            return Ok(SessionAction::ExitUnclean);
        }

        if self.shutdown_requested {
            if let Some(id) = envelope.id {
                let resp = make_rpc_error(
                    id,
                    RPC_INVALID_REQUEST,
                    E_NUCM_LSP_PROTOCOL,
                    "server is shutting down; only `exit` is accepted",
                );
                write_lsp_frame(writer, &resp)?;
            }
            return Ok(SessionAction::Continue);
        }

        if !self.initialize_received {
            if let Some(id) = envelope.id {
                if envelope.method == "initialize" {
                    self.initialize_received = true;
                    let resp = make_rpc_result(id, build_initialize_result());
                    write_lsp_frame(writer, &resp)?;
                } else {
                    let resp = make_rpc_error(
                        id,
                        RPC_SERVER_NOT_INITIALIZED,
                        E_NUCM_LSP_PROTOCOL,
                        "server not initialized; send `initialize` request first",
                    );
                    write_lsp_frame(writer, &resp)?;
                }
            }
            return Ok(SessionAction::Continue);
        }

        match envelope.id {
            Some(id) => {
                self.dispatch_request(id, &envelope.method, envelope.params.as_ref(), writer)
            }
            None => self.dispatch_notification(&envelope.method, envelope.params.as_ref(), writer),
        }
    }

    fn dispatch_request<W: Write>(
        &mut self,
        id: Value,
        method: &str,
        params: Option<&Value>,
        writer: &mut W,
    ) -> Result<SessionAction, UcmCliError> {
        let response = match method {
            "initialize" => make_rpc_error(
                id,
                RPC_INVALID_REQUEST,
                E_NUCM_LSP_PROTOCOL,
                "duplicate `initialize` request: server is already initialized",
            ),
            "shutdown" => {
                self.shutdown_requested = true;
                make_rpc_result(id, Value::Null)
            }
            "textDocument/hover" => match self.handle_hover(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            "textDocument/definition" => match self.handle_definition(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            "workspace/symbol" => match self.handle_workspace_symbol(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            "noble/virtualDocument" => match self.handle_virtual_document(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            "textDocument/inlayHint" => match self.handle_inlay_hint(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            "textDocument/codeAction" => match self.handle_code_action(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            "textDocument/prepareRename" => match self.handle_prepare_rename(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            "textDocument/rename" => match self.handle_rename(params) {
                Ok(val) => make_rpc_result(id, val),
                Err((code, err_code, msg)) => make_rpc_error(id, code, err_code, &msg),
            },
            other => make_rpc_error(
                id,
                RPC_METHOD_NOT_FOUND,
                E_NUCM_LSP_PROTOCOL,
                &format!("unknown LSP method `{other}`"),
            ),
        };
        write_lsp_frame(writer, &response)?;
        Ok(SessionAction::Continue)
    }

    fn dispatch_notification<W: Write>(
        &mut self,
        method: &str,
        params: Option<&Value>,
        writer: &mut W,
    ) -> Result<SessionAction, UcmCliError> {
        match method {
            "initialized" => Ok(SessionAction::Continue),
            "textDocument/didOpen" => {
                self.handle_did_open(params, writer)?;
                Ok(SessionAction::Continue)
            }
            "textDocument/didChange" => {
                self.handle_did_change(params, writer)?;
                Ok(SessionAction::Continue)
            }
            "textDocument/didSave" => {
                self.handle_did_save(params, writer)?;
                Ok(SessionAction::Continue)
            }
            "textDocument/didClose" => {
                self.handle_did_close(params, writer)?;
                Ok(SessionAction::Continue)
            }
            _ => Ok(SessionAction::Continue),
        }
    }

    fn handle_did_open<W: Write>(
        &mut self,
        params: Option<&Value>,
        writer: &mut W,
    ) -> Result<(), UcmCliError> {
        let Some(td) = params
            .and_then(Value::as_object)
            .and_then(|p| p.get("textDocument"))
            .and_then(Value::as_object)
        else {
            return Ok(());
        };
        let Some(uri) = extract_bounded_uri(td) else {
            return Ok(());
        };
        let Some(text) = td.get("text").and_then(Value::as_str) else {
            return Ok(());
        };
        let version = td.get("version").and_then(Value::as_i64);
        self.upsert_and_publish_doc(uri, version, text, DocAnalysisTrigger::DidOpen, writer)
    }

    fn handle_did_change<W: Write>(
        &mut self,
        params: Option<&Value>,
        writer: &mut W,
    ) -> Result<(), UcmCliError> {
        let Some(p_obj) = params.and_then(Value::as_object) else {
            return Ok(());
        };
        let Some(td) = p_obj.get("textDocument").and_then(Value::as_object) else {
            return Ok(());
        };
        let Some(uri) = extract_bounded_uri(td) else {
            return Ok(());
        };
        let version = td.get("version").and_then(Value::as_i64);
        let Some(changes) = p_obj.get("contentChanges").and_then(Value::as_array) else {
            return Ok(());
        };
        let mut latest_text: Option<&str> = None;
        for change in changes {
            let Some(change_obj) = change.as_object() else {
                continue;
            };
            if change_obj.get("range").is_some_and(|v| !v.is_null()) {
                let diag = make_single_error_diagnostic(
                    E_NUCM_LSP_PROTOCOL,
                    "incremental `textDocument/didChange` with `range` is unsupported; \
                     server advertises full-document sync (`change: 1`)",
                    0,
                    0,
                    0,
                );
                return publish_diagnostics(writer, &uri, version, &[diag]);
            }
            if let Some(t) = change_obj.get("text").and_then(Value::as_str) {
                latest_text = Some(t);
            }
        }
        let Some(text) = latest_text else {
            return Ok(());
        };
        self.upsert_and_publish_doc(uri, version, text, DocAnalysisTrigger::DidChange, writer)
    }

    fn handle_did_save<W: Write>(
        &mut self,
        params: Option<&Value>,
        writer: &mut W,
    ) -> Result<(), UcmCliError> {
        let Some(p_obj) = params.and_then(Value::as_object) else {
            return Ok(());
        };
        let Some(td) = p_obj.get("textDocument").and_then(Value::as_object) else {
            return Ok(());
        };
        let Some(uri) = extract_bounded_uri(td) else {
            return Ok(());
        };
        let (version, text_owned) = if let Some(text) = p_obj.get("text").and_then(Value::as_str) {
            (
                self.docs.get(&uri).and_then(|d| d.version),
                text.to_string(),
            )
        } else if let Some(existing) = self.docs.get(&uri) {
            (existing.version, existing.text.clone())
        } else {
            return Ok(());
        };
        self.upsert_and_publish_doc(
            uri,
            version,
            &text_owned,
            DocAnalysisTrigger::DidSave,
            writer,
        )
    }

    fn handle_did_close<W: Write>(
        &mut self,
        params: Option<&Value>,
        writer: &mut W,
    ) -> Result<(), UcmCliError> {
        let Some(td) = params
            .and_then(Value::as_object)
            .and_then(|p| p.get("textDocument"))
            .and_then(Value::as_object)
        else {
            return Ok(());
        };
        let Some(uri) = extract_bounded_uri(td) else {
            return Ok(());
        };
        let _ = self.docs.remove(&uri);
        publish_diagnostics(writer, &uri, None, &[])
    }

    fn upsert_and_publish_doc<W: Write>(
        &mut self,
        uri: String,
        version: Option<i64>,
        text: &str,
        trigger: DocAnalysisTrigger,
        writer: &mut W,
    ) -> Result<(), UcmCliError> {
        if text.len() > MAX_LSP_DOC_BYTES {
            let _ = self.docs.remove(&uri);
            let diag = make_single_error_diagnostic(
                E_NUCM_LSP_CAPACITY,
                &format!(
                    "document byte length {} exceeds MAX_LSP_DOC_BYTES ({MAX_LSP_DOC_BYTES})",
                    text.len()
                ),
                0,
                0,
                0,
            );
            return publish_diagnostics(writer, &uri, version, &[diag]);
        }
        if !self.docs.contains_key(&uri) && self.docs.len() >= MAX_LSP_OPEN_DOCS {
            let diag = make_single_error_diagnostic(
                E_NUCM_LSP_CAPACITY,
                &format!("open document limit MAX_LSP_OPEN_DOCS ({MAX_LSP_OPEN_DOCS}) exceeded"),
                0,
                0,
                0,
            );
            return publish_diagnostics(writer, &uri, version, &[diag]);
        }
        let (analyzed, mut diagnostics, is_nsrc, z3_summary) =
            analyze_nssa_document(&uri, text, trigger.run_live_z3());
        if trigger.refresh_live_cache() && diagnostics.is_empty() {
            if let Some(ref doc_info) = analyzed {
                match self.refresh_saved_doc_cache_diagnostics(doc_info) {
                    Ok(Some((_badge, hint_diag))) => {
                        diagnostics.push(hint_diag);
                    }
                    Ok(None) => {}
                    Err((_rpc, err_code, err_msg)) => {
                        diagnostics.push(make_single_error_diagnostic(err_code, &err_msg, 0, 0, 0));
                    }
                }
            }
        }
        self.docs.insert(
            uri.clone(),
            OpenDocument {
                version,
                text: text.to_string(),
                is_nsrc,
                analyzed,
                z3_summary,
            },
        );
        publish_diagnostics(writer, &uri, version, &diagnostics)
    }

    fn refresh_saved_doc_cache_diagnostics(
        &self,
        analyzed: &AnalyzedDocument,
    ) -> Result<Option<(ProofCacheBadge, Value)>, RpcErr> {
        let Some((store, snap)) = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
        else {
            return Ok(None);
        };
        let npc1 = lookup_live_npc1_summary(&self.store_dir, &analyzed.dag_root)?;
        let (stored_path, has_proof_admitted) = match find_matching_term_for_buffer(&snap, analyzed)
        {
            Some(BufferTermMatch::ExactHash { path, binding }) => {
                let pareto = match binding.spec_id {
                    Some(ref sid) => lookup_pareto_summaries(&store, &self.store_dir, sid)?,
                    None => Vec::new(),
                };
                let admitted = pareto.iter().any(|p| p.has_proof_admitted);
                (Some(path), admitted)
            }
            Some(BufferTermMatch::NameMatchDivergentHash {
                path: _,
                stored_dag_root: _,
            })
            | None => (None, false),
        };
        let badge = npc1.badge(has_proof_admitted);
        let path_part = match stored_path {
            Some(p) => format!("term `{p}` "),
            None => String::new(),
        };
        let message = format!(
            "{} {path_part}#{} | effects={} | world={} | pure_tests={} | option_b_proofs={} | execution_admitted=false",
            badge.as_str(),
            hex_prefix8(&analyzed.dag_root),
            analyzed.body_effect_mask,
            format_world_ownership(analyzed.has_world_token),
            npc1.pure_test_passed,
            npc1.option_b_proofs.len(),
        );
        let diag = make_single_hint_diagnostic("noble.ucm.cacheStatus", &message, 0, 0, 0);
        Ok(Some((badge, diag)))
    }

    fn load_live_store_snapshot(
        &self,
    ) -> Result<Option<(LocalOfflineStore, NamespaceSnapshot)>, UcmCliError> {
        let Some(store) = open_existing_store_if_present(&self.store_dir)? else {
            return Ok(None);
        };
        match load_branch_snapshot(&store, &self.store_dir, &self.branch) {
            Ok((_head, snap)) => Ok(Some((store, snap))),
            Err(err) if err.code == E_NUCM_BRANCH_NOT_FOUND => Ok(None),
            Err(err) => Err(err),
        }
    }

    fn resolve_selector_hover(
        &self,
        live_opt: Option<&(LocalOfflineStore, NamespaceSnapshot)>,
        selector: &str,
        open_analyzed: Option<&AnalyzedDocument>,
    ) -> Result<Option<String>, (i64, &'static str, String)> {
        let Some((store, snap)) = live_opt else {
            return Ok(None);
        };
        let Ok((path, binding, aliases)) = resolve_term_selector(snap, selector) else {
            return Ok(None);
        };
        let ctx = HoverContext {
            store,
            store_dir: &self.store_dir,
            branch: &self.branch,
            snap,
        };
        let md = render_ucm_term_hover(&ctx, &path, binding, &aliases, open_analyzed)?;
        Ok(Some(md))
    }

    fn resolve_hash_hover(
        &self,
        live_opt: Option<&(LocalOfflineStore, NamespaceSnapshot)>,
        raw_hash_prefix: &str,
        open_analyzed: Option<&AnalyzedDocument>,
    ) -> Result<Option<String>, (i64, &'static str, String)> {
        if raw_hash_prefix.is_empty() {
            return Ok(None);
        }
        let lower_hp = raw_hash_prefix.to_ascii_lowercase();
        let normalized_selector = format!("#{lower_hp}");

        if let Some((store, snap)) = live_opt {
            match resolve_term_selector(snap, &normalized_selector) {
                Ok((path, binding, aliases)) => {
                    let ctx = HoverContext {
                        store,
                        store_dir: &self.store_dir,
                        branch: &self.branch,
                        snap,
                    };
                    let md = render_ucm_term_hover(&ctx, &path, binding, &aliases, open_analyzed)?;
                    return Ok(Some(md));
                }
                Err(err) => {
                    if err.code == E_NUCM_AMBIGUOUS_HASH {
                        let md = render_ambiguous_hash_hover(snap, &self.branch, &lower_hp)?;
                        return Ok(Some(md));
                    }
                }
            }
        }

        let Some(analyzed) = open_analyzed else {
            return Ok(None);
        };
        if !analyzed.dag_root.to_hex().starts_with(&lower_hp) {
            return Ok(None);
        }
        let md = render_open_doc_hover(live_opt, &self.store_dir, &self.branch, analyzed)?;
        Ok(Some(md))
    }

    fn handle_hover(&self, params: Option<&Value>) -> Result<Value, (i64, &'static str, String)> {
        let (uri, line, character) = parse_text_doc_position(params)?;
        let Some(doc) = self.docs.get(&uri) else {
            return Ok(Value::Null);
        };
        let Some(line_text) = nth_line_stripped(&doc.text, line) else {
            return Ok(Value::Null);
        };
        if character > utf16_len(line_text) {
            return Ok(Value::Null);
        }

        let Some(tok) = extract_token_at_utf16(line_text, character) else {
            return Ok(Value::Null);
        };
        let live_opt = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;

        if let Some(hash_prefix) = tok.strip_prefix('#') {
            return match self.resolve_hash_hover(
                live_opt.as_ref(),
                hash_prefix,
                doc.analyzed.as_ref(),
            )? {
                Some(md) => Ok(make_hover_response(&md)),
                None => Ok(Value::Null),
            };
        }

        if let Some(md) =
            self.resolve_selector_hover(live_opt.as_ref(), &tok, doc.analyzed.as_ref())?
        {
            return Ok(make_hover_response(&md));
        }

        if let Some(ref analyzed) = doc.analyzed {
            let mut md =
                render_open_doc_hover(live_opt.as_ref(), &self.store_dir, &self.branch, analyzed)?;
            if let Some(ref z3) = doc.z3_summary {
                append_z3_hover_markdown(&mut md, z3);
            }
            return Ok(make_hover_response(&md));
        }

        if let Some(ref z3) = doc.z3_summary {
            let mut md = String::new();
            append_z3_hover_markdown(&mut md, z3);
            return Ok(make_hover_response(&md));
        }

        Ok(Value::Null)
    }

    fn handle_definition(
        &self,
        params: Option<&Value>,
    ) -> Result<Value, (i64, &'static str, String)> {
        let (uri, line, character) = parse_text_doc_position(params)?;
        let Some(doc) = self.docs.get(&uri) else {
            return Ok(Value::Null);
        };
        let Some(line_text) = nth_line_stripped(&doc.text, line) else {
            return Ok(Value::Null);
        };
        let Some(tok) = extract_token_at_utf16(line_text, character) else {
            return Ok(Value::Null);
        };
        let Some((_store, snap)) = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
        else {
            return Ok(Value::Null);
        };
        let selector = match tok.strip_prefix('#') {
            Some(hp) => format!("#{}", hp.to_ascii_lowercase()),
            None => tok,
        };
        let (path, binding, _aliases) = match resolve_term_selector(&snap, &selector) {
            Ok(found) => found,
            Err(err) if err.code == E_NUCM_AMBIGUOUS_HASH => {
                return Err((RPC_INVALID_PARAMS, E_NUCM_AMBIGUOUS_HASH, err.message));
            }
            Err(_) => return Ok(Value::Null),
        };
        Ok(json!({
            "uri": make_ucm_uri(&self.branch, &path, &binding.dag_root),
            "range": zero_range_json(),
        }))
    }

    fn handle_workspace_symbol(
        &self,
        params: Option<&Value>,
    ) -> Result<Value, (i64, &'static str, String)> {
        let raw_query = match params {
            None | Some(Value::Null) => "",
            Some(Value::Object(obj)) => match obj.get("query") {
                None | Some(Value::Null) => "",
                Some(v) => v.as_str().ok_or_else(|| {
                    (
                        RPC_INVALID_PARAMS,
                        E_NUCM_LSP_PROTOCOL,
                        "`workspace/symbol` params.query must be a string".to_string(),
                    )
                })?,
            },
            Some(Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Array(_)) => {
                return Err((
                    RPC_INVALID_PARAMS,
                    E_NUCM_LSP_PROTOCOL,
                    "`workspace/symbol` params must be a JSON object or null".to_string(),
                ));
            }
        };
        if raw_query.len() > MAX_LSP_QUERY_BYTES {
            return Err((
                RPC_INVALID_PARAMS,
                E_NUCM_LSP_PROTOCOL,
                format!(
                    "`workspace/symbol` query exceeds MAX_LSP_QUERY_BYTES ({MAX_LSP_QUERY_BYTES})"
                ),
            ));
        }

        let Some((_store, snap)) = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
        else {
            return Ok(Value::Array(Vec::new()));
        };

        let matched = search_snapshot_symbols(&snap, raw_query.trim())
            .map_err(|e| (RPC_INVALID_PARAMS, e.code, e.message))?;
        let mut symbols: Vec<Value> = Vec::with_capacity(matched.len());
        for item in matched {
            let container = match item.path.rsplit_once('.') {
                Some((parent, _leaf)) => parent.to_string(),
                None => self.branch.as_str().to_string(),
            };
            symbols.push(json!({
                "name": item.path,
                "kind": 12,
                "location": {
                    "uri": make_ucm_uri(&self.branch, &item.path, &item.binding.dag_root),
                    "range": zero_range_json(),
                },
                "containerName": container,
            }));
        }
        Ok(Value::Array(symbols))
    }

    fn handle_virtual_document(
        &self,
        params: Option<&Value>,
    ) -> Result<Value, (i64, &'static str, String)> {
        let raw_uri = parse_virtual_doc_params(params)?;
        let parsed = parse_virtual_doc_uri(&raw_uri)?;
        let Some(store) = open_existing_store_if_present(&self.store_dir)
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
        else {
            return Err((
                RPC_INVALID_PARAMS,
                E_NUCM_BRANCH_NOT_FOUND,
                format!(
                    "branch `{}` not initialized in store",
                    parsed.branch.as_str()
                ),
            ));
        };
        let (_head, snap) =
            load_branch_snapshot(&store, &self.store_dir, &parsed.branch).map_err(|e| {
                let rpc = if e.code == E_NUCM_BRANCH_NOT_FOUND {
                    RPC_INVALID_PARAMS
                } else {
                    RPC_INTERNAL_ERROR
                };
                (rpc, e.code, e.message)
            })?;
        project_virtual_document(&store, &snap, &parsed)
    }

    fn handle_inlay_hint(
        &self,
        params: Option<&Value>,
    ) -> Result<Value, (i64, &'static str, String)> {
        let (uri, range) = parse_text_doc_range(params)?;
        let live_opt = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
        let Some(doc) = self.docs.get(&uri) else {
            return Ok(Value::Array(Vec::new()));
        };

        let lines: Vec<&str> = doc.text.split('\n').map(strip_trailing_cr).collect();
        if lines.is_empty() || range.start.line >= lines.len() {
            return Ok(Value::Array(Vec::new()));
        }
        let end_line = range.end.line.min(lines.len().saturating_sub(1));
        let mut hints: Vec<Value> = Vec::new();
        let mut emitted_fn_header = doc.analyzed.is_none();
        let mut scans_remaining = MAX_LSP_INLAY_HASH_SCANS;

        for (line_idx, line_text) in lines
            .iter()
            .enumerate()
            .take(end_line.saturating_add(1))
            .skip(range.start.line)
        {
            if hints.len() >= MAX_LSP_INLAY_HINTS || (emitted_fn_header && scans_remaining == 0) {
                break;
            }
            if !emitted_fn_header && is_nssa_fn_header_line(line_text) {
                emitted_fn_header = true;
                if pos_in_range(line_idx, utf16_len(line_text), range) {
                    if let Some(ref analyzed) = doc.analyzed {
                        let hint = build_fn_header_inlay_hint(
                            live_opt.as_ref(),
                            &self.store_dir,
                            analyzed,
                            line_idx,
                            line_text,
                        )?;
                        hints.push(hint);
                    }
                }
            }
            if hints.len() >= MAX_LSP_INLAY_HINTS {
                break;
            }
            if scans_remaining > 0 {
                if let Some((_, ref snap)) = live_opt {
                    collect_line_hash_inlay_hints(
                        snap,
                        line_idx,
                        line_text,
                        range,
                        &mut scans_remaining,
                        &mut hints,
                    );
                }
            }
        }
        Ok(Value::Array(hints))
    }

    fn handle_code_action(
        &self,
        params: Option<&Value>,
    ) -> Result<Value, (i64, &'static str, String)> {
        let parsed = parse_code_action_params(params)?;
        let live_opt = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
        let Some(doc) = self.docs.get(&parsed.uri) else {
            return Ok(Value::Array(Vec::new()));
        };

        let mut actions: Vec<Value> = Vec::new();
        if let Some(ref analyzed) = doc.analyzed {
            match live_opt {
                Some((_store, ref snap)) => match find_matching_term_for_buffer(snap, analyzed) {
                    Some(BufferTermMatch::ExactHash { path, binding }) => {
                        build_exact_match_code_actions(
                            snap,
                            &self.branch,
                            &path,
                            binding,
                            &mut actions,
                        );
                    }
                    Some(BufferTermMatch::NameMatchDivergentHash {
                        path,
                        stored_dag_root,
                    }) => {
                        build_divergent_code_actions(
                            snap,
                            &self.branch,
                            &path,
                            &stored_dag_root,
                            &analyzed.dag_root,
                            &mut actions,
                        );
                    }
                    None => {
                        actions.push(build_uncommitted_code_action(&self.branch, analyzed));
                    }
                },
                None => {
                    actions.push(build_uncommitted_code_action(&self.branch, analyzed));
                }
            }
        }

        if doc.is_nsrc {
            build_nsrc_quick_code_actions(
                &parsed.uri,
                &self.branch,
                doc.analyzed.as_ref(),
                &mut actions,
            );
        }

        if let Some(ref only_kinds) = parsed.only_kinds {
            actions.retain(|act| matches_code_action_filter(act, only_kinds));
        }
        actions.truncate(MAX_LSP_CODE_ACTIONS);
        Ok(Value::Array(actions))
    }

    fn resolve_rename_target<'a>(
        &self,
        snap: &'a NamespaceSnapshot,
        doc: &OpenDocument,
        tok: &str,
    ) -> Result<Option<(String, &'a TermBinding)>, RpcErr> {
        if let Some(hp) = tok.strip_prefix('#') {
            let selector = format!("#{}", hp.to_ascii_lowercase());
            return match resolve_term_selector(snap, &selector) {
                Ok((path, binding, _aliases)) => Ok(Some((path, binding))),
                Err(err) if err.code == E_NUCM_AMBIGUOUS_HASH => {
                    Err((RPC_INVALID_PARAMS, E_NUCM_AMBIGUOUS_HASH, err.message))
                }
                Err(_) => Ok(None),
            };
        }
        if let Ok((path, binding, _aliases)) = resolve_term_selector(snap, tok) {
            return Ok(Some((path, binding)));
        }
        let Some(ref analyzed) = doc.analyzed else {
            return Ok(None);
        };
        if tok != analyzed.fn_name {
            return Ok(None);
        }
        match find_matching_term_for_buffer(snap, analyzed) {
            Some(BufferTermMatch::ExactHash { path, binding }) => Ok(Some((path, binding))),
            Some(BufferTermMatch::NameMatchDivergentHash {
                path,
                stored_dag_root: _,
            }) => Ok(snap.terms.get(&path).map(|b| (path, b))),
            None => Ok(None),
        }
    }

    fn handle_prepare_rename(&self, params: Option<&Value>) -> Result<Value, RpcErr> {
        let (uri, line, character) = parse_text_doc_position(params)?;
        let Some(doc) = self.docs.get(&uri) else {
            return Ok(Value::Null);
        };
        let Some(line_text) = nth_line_stripped(&doc.text, line) else {
            return Ok(Value::Null);
        };
        let Some((tok, start_u16, end_u16)) =
            extract_token_with_range_at_utf16(line_text, character)
        else {
            return Ok(Value::Null);
        };
        let Some((_store, snap)) = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
        else {
            return Ok(Value::Null);
        };
        let Some((path, _binding)) = self.resolve_rename_target(&snap, doc, &tok)? else {
            return Ok(Value::Null);
        };
        Ok(json!({
            "range": {
                "start": { "line": saturating_u32(line), "character": saturating_u32(start_u16) },
                "end": { "line": saturating_u32(line), "character": saturating_u32(end_u16) },
            },
            "placeholder": path,
        }))
    }

    fn handle_rename(&self, params: Option<&Value>) -> Result<Value, RpcErr> {
        let (uri, line, character, raw_new_name) = parse_rename_params(params)?;
        let parsed_new = UcmPath::parse(&raw_new_name)
            .map_err(map_store_err)
            .map_err(|e| (RPC_INVALID_PARAMS, e.code, e.message))?;
        let new_path = parsed_new.as_str().to_string();
        let Some(doc) = self.docs.get(&uri) else {
            return Err(invalid_params(format!(
                "document `{uri}` is not open for `textDocument/rename`"
            )));
        };
        let Some(line_text) = nth_line_stripped(&doc.text, line) else {
            return Err(invalid_params("rename position line out of bounds"));
        };
        let Some((tok, _start_u16, _end_u16)) =
            extract_token_with_range_at_utf16(line_text, character)
        else {
            return Err(invalid_params(
                "no renameable UCM symbol at cursor position",
            ));
        };
        let Some((_store, snap)) = self
            .load_live_store_snapshot()
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
        else {
            return Err((
                RPC_INVALID_PARAMS,
                E_NUCM_BRANCH_NOT_FOUND,
                format!("branch `{}` not initialized in store", self.branch.as_str()),
            ));
        };
        let Some((old_path, binding)) = self.resolve_rename_target(&snap, doc, &tok)? else {
            return Err(invalid_params(format!(
                "token `{tok}` does not resolve to a stored UCM term"
            )));
        };
        build_rename_preview_response(
            &self.branch,
            &snap,
            &uri,
            doc,
            &old_path,
            &new_path,
            binding,
        )
    }
}

fn build_initialize_result() -> Value {
    json!({
        "capabilities": {
            "textDocumentSync": {
                "openClose": true,
                "change": 1,
                "save": {
                    "includeText": true
                }
            },
            "hoverProvider": true,
            "definitionProvider": true,
            "workspaceSymbolProvider": true,
            "inlayHintProvider": true,
            "codeActionProvider": true,
            "renameProvider": {
                "prepareProvider": true
            },
            "experimental": {
                "nobleVirtualDocument": true
            }
        },
        "serverInfo": {
            "name": LSP_SERVER_NAME,
            "version": env!("CARGO_PKG_VERSION")
        }
    })
}

fn extract_bounded_uri(td: &Map<String, Value>) -> Option<String> {
    let uri = td.get("uri").and_then(Value::as_str)?;
    if uri.is_empty() || uri.len() > MAX_LSP_URI_BYTES {
        return None;
    }
    Some(uri.to_string())
}

fn parse_text_doc_position(
    params: Option<&Value>,
) -> Result<(String, usize, usize), (i64, &'static str, String)> {
    let obj = params.and_then(Value::as_object).ok_or_else(|| {
        (
            RPC_INVALID_PARAMS,
            E_NUCM_LSP_PROTOCOL,
            "LSP request params must be a JSON object".to_string(),
        )
    })?;
    let td = obj
        .get("textDocument")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            (
                RPC_INVALID_PARAMS,
                E_NUCM_LSP_PROTOCOL,
                "missing `params.textDocument` object".to_string(),
            )
        })?;
    let uri = extract_bounded_uri(td).ok_or_else(|| {
        (
            RPC_INVALID_PARAMS,
            E_NUCM_LSP_PROTOCOL,
            "missing or oversized `params.textDocument.uri`".to_string(),
        )
    })?;
    let pos = obj
        .get("position")
        .and_then(Value::as_object)
        .ok_or_else(|| {
            (
                RPC_INVALID_PARAMS,
                E_NUCM_LSP_PROTOCOL,
                "missing `params.position` object".to_string(),
            )
        })?;
    let line_u64 = pos.get("line").and_then(Value::as_u64).ok_or_else(|| {
        (
            RPC_INVALID_PARAMS,
            E_NUCM_LSP_PROTOCOL,
            "`params.position.line` must be a non-negative integer".to_string(),
        )
    })?;
    let char_u64 = pos
        .get("character")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            (
                RPC_INVALID_PARAMS,
                E_NUCM_LSP_PROTOCOL,
                "`params.position.character` must be a non-negative integer".to_string(),
            )
        })?;
    let line = match usize::try_from(line_u64) {
        Ok(v) => v,
        Err(_) => usize::MAX,
    };
    let character = match usize::try_from(char_u64) {
        Ok(v) => v,
        Err(_) => usize::MAX,
    };
    Ok((uri, line, character))
}

fn publish_diagnostics<W: Write>(
    writer: &mut W,
    uri: &str,
    version: Option<i64>,
    diagnostics: &[Value],
) -> Result<(), UcmCliError> {
    let mut params = Map::new();
    params.insert("uri".to_string(), json!(uri));
    if let Some(v) = version {
        params.insert("version".to_string(), json!(v));
    }
    params.insert(
        "diagnostics".to_string(),
        Value::Array(diagnostics.to_vec()),
    );
    let notif = json!({
        "jsonrpc": "2.0",
        "method": "textDocument/publishDiagnostics",
        "params": Value::Object(params),
    });
    write_lsp_frame(writer, &notif)
}

fn make_single_error_diagnostic(
    code: &str,
    message: &str,
    line: u32,
    start_char: u32,
    end_char: u32,
) -> Value {
    json!({
        "range": {
            "start": { "line": line, "character": start_char },
            "end": { "line": line, "character": end_char },
        },
        "severity": 1,
        "code": code,
        "source": LSP_DIAGNOSTIC_SOURCE,
        "message": message,
    })
}

fn make_single_hint_diagnostic(
    code: &str,
    message: &str,
    line: u32,
    start_char: u32,
    end_char: u32,
) -> Value {
    json!({
        "range": {
            "start": { "line": line, "character": start_char },
            "end": { "line": line, "character": end_char },
        },
        "severity": 4,
        "code": code,
        "source": LSP_DIAGNOSTIC_SOURCE,
        "message": message,
    })
}

fn exact_line_col_range(
    text: &str,
    one_based_line: usize,
    one_based_col: usize,
) -> (u32, u32, u32) {
    let lines: Vec<&str> = text.split('\n').collect();
    let max_line_idx = lines.len().saturating_sub(1);
    let zero_based_line = one_based_line.saturating_sub(1).min(max_line_idx);
    let line_str = match lines.get(zero_based_line) {
        Some(s) => strip_trailing_cr(s),
        None => "",
    };
    let total_utf16 = utf16_len(line_str);
    let start_col = one_based_col.saturating_sub(1).min(total_utf16);
    let end_col = total_utf16.max(start_col);
    (
        saturating_u32(zero_based_line),
        saturating_u32(start_col),
        saturating_u32(end_col),
    )
}

fn rewrite_nsrc_clause_for_z3(clause: &str, param_names: &[String]) -> String {
    let bytes = clause.as_bytes();
    let mut out = String::with_capacity(clause.len().saturating_add(16));
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_digit() {
            let start = i;
            if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
                i += 2;
                while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') {
                    i += 1;
                }
            } else {
                while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') {
                    i += 1;
                }
            }
            if let Some(seg) = clause.get(start..i) {
                out.push_str(seg);
            }
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let prev_is_pct = i > 0 && bytes[i - 1] == b'%';
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if let Some(ident) = clause.get(start..i) {
                if !prev_is_pct && param_names.iter().any(|p| p == ident) {
                    out.push('%');
                }
                out.push_str(ident);
            }
            continue;
        }
        if let Some(ch) = clause.get(i..).and_then(|s| s.chars().next()) {
            out.push(ch);
            i = i.saturating_add(ch.len_utf8());
        } else {
            break;
        }
    }
    out
}

fn format_z3_bindings(bindings: &BTreeMap<String, u64>) -> String {
    if bindings.is_empty() {
        return "none".to_string();
    }
    bindings
        .iter()
        .map(|(k, v)| format!("{k} = {v}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn find_contract_clause_line(text: &str, failing_clause: &str) -> usize {
    let normalized_fail = failing_clause.replace('%', "");
    let mut first_post_line: Option<usize> = None;
    for (idx, raw) in text.lines().enumerate() {
        let trimmed = raw.trim();
        let is_post = trimmed.starts_with("@post") || trimmed.starts_with("@ensures");
        if is_post {
            let one_based = idx.saturating_add(1);
            if first_post_line.is_none() {
                first_post_line = Some(one_based);
            }
            if trimmed.contains(failing_clause) || trimmed.contains(&normalized_fail) {
                return one_based;
            }
        }
    }
    first_post_line.unwrap_or(1)
}

fn run_z3_oracle_for_spec_text(
    original_text: &str,
    z3_annotated_nssa: &str,
    fallback_post_line: Option<usize>,
) -> (Option<Z3HoverSummary>, Option<Value>) {
    let Ok(spec) = parse_contract_spec_block(z3_annotated_nssa) else {
        return (None, None);
    };
    if spec.ensures.is_empty() {
        return (None, None);
    }
    let cfg = Z3OracleConfig::new().with_timeout_secs(LSP_Z3_TIMEOUT_SECS);
    let Ok(report) = run_z3_contract_oracle(&spec, &cfg) else {
        return (None, None);
    };
    match report.verdict() {
        Z3OracleVerdict::Counterexample {
            bindings,
            failing_clause,
        } => {
            let one_based_line = fallback_post_line
                .unwrap_or_else(|| find_contract_clause_line(original_text, failing_clause));
            let (line_u32, start_u32, end_u32) =
                exact_line_col_range(original_text, one_based_line, 1);
            let inputs = format_z3_bindings(bindings);
            let msg = format!(
                "Z3 QF_BV counterexample refuted `{failing_clause}`: {inputs} \
                 [untrusted oracle; execution_admitted=false]"
            );
            let diag = make_single_error_diagnostic(
                E_Z3_COUNTEREXAMPLE,
                &msg,
                line_u32,
                start_u32,
                end_u32,
            );
            let summary = Z3HoverSummary::Counterexample {
                failing_clause: failing_clause.clone(),
                bindings: bindings.clone(),
            };
            (Some(summary), Some(diag))
        }
        Z3OracleVerdict::UnsatHintOnly {
            checked_clauses,
            lean_hint_skeleton: _,
        } => (
            Some(Z3HoverSummary::UnsatHintOnly {
                checked_clauses: *checked_clauses,
            }),
            None,
        ),
        Z3OracleVerdict::SolverUnavailable { searched } => {
            (Some(Z3HoverSummary::SolverUnavailable { searched }), None)
        }
        Z3OracleVerdict::Unknown { reason } => (
            Some(Z3HoverSummary::Unknown {
                reason: reason.clone(),
            }),
            None,
        ),
    }
}

fn run_live_z3_on_nsrc_entry(
    original_text: &str,
    entry: &LoweredStructuredProgram,
) -> (Option<Z3HoverSummary>, Option<Value>) {
    let has_post = entry
        .contract_clauses()
        .iter()
        .any(|c| c.kind == StructuredContractKind::Post);
    if !has_post {
        return (None, None);
    }

    let mut z3_lines: Vec<String> = Vec::new();
    let mut first_post_line: Option<usize> = None;

    // Lift `@pre arg_bounds <idx> <lo> <hi>` into `@requires` bounds for Z3.
    for line in entry.nssa_source().lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("@pre arg_bounds ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            if parts.len() == 3 {
                if let Ok(idx) = parts[0].parse::<usize>() {
                    if let Some(pname) = entry.param_names().get(idx) {
                        z3_lines.push(format!(
                            "@requires %{pname} >= {} && %{pname} <= {}",
                            parts[1], parts[2]
                        ));
                    }
                }
            }
        }
    }

    for clause in entry.contract_clauses() {
        let rewritten = rewrite_nsrc_clause_for_z3(&clause.clause, entry.param_names());
        match clause.kind {
            StructuredContractKind::Pre => {
                z3_lines.push(format!("@requires {rewritten}"));
            }
            StructuredContractKind::Post => {
                if first_post_line.is_none() {
                    first_post_line = Some(clause.src_line);
                }
                z3_lines.push(format!("@ensures {rewritten}"));
            }
        }
    }

    for line in entry.nssa_source().lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("@pre ") {
            continue;
        }
        z3_lines.push(line.to_string());
    }
    let z3_src = format!("{}\n", z3_lines.join("\n"));
    run_z3_oracle_for_spec_text(original_text, &z3_src, first_post_line)
}

fn has_z3_contract_directives(text: &str) -> bool {
    text.lines().any(|line| {
        let t = line.trim();
        t.starts_with("@requires ")
            || t.starts_with("@req ")
            || t.starts_with("@ensures ")
            || t.starts_with("@post ")
            || t.starts_with("@invariant ")
            || t.starts_with("@inv ")
    })
}

fn build_analyzed_from_nssa_bytes(
    uri: &str,
    nssa_bytes: &[u8],
) -> Result<AnalyzedDocument, (u32, u32, u32, &'static str, String)> {
    match parse_and_lower_nssa_bytes(Path::new(uri), nssa_bytes) {
        Ok(lowered) => {
            let (body_effect_mask, has_world_token, static_ct_level) =
                match derive_arena_effect_summary(&lowered.arena) {
                    Ok(summary) => summary,
                    Err(err) => {
                        return Err((0, 0, 0, E_NUCM_STORE, err.to_string()));
                    }
                };
            let static_effect = classify_static_effect_from_mask(body_effect_mask);
            Ok(AnalyzedDocument {
                fn_name: lowered.prog.fn_name().to_string(),
                arity: lowered.prog.arity(),
                dag_nodes: lowered.arena.node_count(),
                dag_root: lowered.dag_root,
                dag_blob: lowered.wire_blob_blake3,
                signature_digest: lowered.signature_digest,
                ssa_blake3: lowered.prog.ssa_blake3().to_string(),
                static_stack_bytes: lowered.prog.static_stack_bound_bytes(),
                static_effect,
                body_effect_mask,
                has_world_token,
                static_ct_level,
            })
        }
        Err(err) => {
            let text = core::str::from_utf8(nssa_bytes).unwrap_or("");
            let (line_u32, start_u32, end_u32) = best_effort_error_range(text, &err.message);
            Err((line_u32, start_u32, end_u32, err.code, err.message))
        }
    }
}

fn analyze_nssa_document(
    uri: &str,
    text: &str,
    run_live_z3: bool,
) -> (
    Option<AnalyzedDocument>,
    Vec<Value>,
    bool,
    Option<Z3HoverSummary>,
) {
    let is_nsrc = is_nsrc_path_or_uri(Path::new(uri)) || has_structured_nsrc_header(text);
    if is_nsrc {
        match lower_structured_unit_to_nssa(text) {
            Ok(unit) => {
                let Some(entry) = unit.entrypoint_program() else {
                    return (None, Vec::new(), true, None);
                };
                let analyzed =
                    build_analyzed_from_nssa_bytes("entry.nssa", entry.nssa_source().as_bytes())
                        .ok();
                let mut diagnostics = Vec::new();
                let z3_summary = if run_live_z3 {
                    let (summary, z3_diag) = run_live_z3_on_nsrc_entry(text, entry);
                    if let Some(diag) = z3_diag {
                        diagnostics.push(diag);
                    }
                    summary
                } else {
                    None
                };
                return (analyzed, diagnostics, true, z3_summary);
            }
            Err(err) => {
                let (line_u32, start_u32, end_u32) =
                    exact_line_col_range(text, err.line(), err.col());
                let diag = make_single_error_diagnostic(
                    err.code(),
                    &err.to_string(),
                    line_u32,
                    start_u32,
                    end_u32,
                );
                return (None, vec![diag], true, None);
            }
        }
    }

    if has_z3_contract_directives(text) {
        if let Ok(spec) = parse_contract_spec_block(text) {
            let analyzed =
                build_analyzed_from_nssa_bytes(uri, spec.clean_nssa_source.as_bytes()).ok();
            let mut diagnostics = Vec::new();
            let z3_summary = if run_live_z3 {
                let (summary, z3_diag) = run_z3_oracle_for_spec_text(text, text, None);
                if let Some(diag) = z3_diag {
                    diagnostics.push(diag);
                }
                summary
            } else {
                None
            };
            return (analyzed, diagnostics, false, z3_summary);
        }
    }

    match build_analyzed_from_nssa_bytes(uri, text.as_bytes()) {
        Ok(analyzed) => (Some(analyzed), Vec::new(), false, None),
        Err((line_u32, start_u32, end_u32, code, msg)) => {
            let diag = make_single_error_diagnostic(code, &msg, line_u32, start_u32, end_u32);
            (None, vec![diag], false, None)
        }
    }
}

fn extract_one_based_line_from_error(msg: &str) -> Option<usize> {
    let marker = "as StoreWorld .nssa: ";
    let after_marker = msg
        .rfind(marker)
        .and_then(|pos| msg.get(pos.saturating_add(marker.len())..))?;
    let rest = if let Some(stripped) = after_marker.strip_prefix("line ") {
        stripped
    } else {
        let idx = after_marker.rfind("line ")?;
        after_marker.get(idx.saturating_add(5)..)?
    };
    let digit_len = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if digit_len == 0 {
        return None;
    }
    let digits = rest.get(..digit_len)?;
    digits.parse::<usize>().ok().filter(|&n| n > 0)
}

fn best_effort_error_range(text: &str, err_msg: &str) -> (u32, u32, u32) {
    let lines: Vec<&str> = text.split('\n').collect();
    let max_line_idx = lines.len().saturating_sub(1);
    let zero_based_line = match extract_one_based_line_from_error(err_msg) {
        Some(one_based) => one_based.saturating_sub(1).min(max_line_idx),
        None => 0,
    };
    let line_str = match lines.get(zero_based_line) {
        Some(s) => strip_trailing_cr(s),
        None => "",
    };
    let leading_ws_utf16: usize = line_str
        .chars()
        .take_while(|c| c.is_whitespace())
        .map(char::len_utf16)
        .sum();
    let total_utf16 = utf16_len(line_str);
    let start_col = leading_ws_utf16.min(total_utf16);
    let end_col = total_utf16.max(start_col);
    let line_u32 = match u32::try_from(zero_based_line) {
        Ok(v) => v,
        Err(_) => u32::MAX,
    };
    let start_u32 = match u32::try_from(start_col) {
        Ok(v) => v,
        Err(_) => u32::MAX,
    };
    let end_u32 = match u32::try_from(end_col) {
        Ok(v) => v,
        Err(_) => u32::MAX,
    };
    (line_u32, start_u32, end_u32)
}

fn strip_trailing_cr(line: &str) -> &str {
    match line.strip_suffix('\r') {
        Some(s) => s,
        None => line,
    }
}

fn nth_line_stripped(text: &str, target_line: usize) -> Option<&str> {
    text.split('\n').nth(target_line).map(strip_trailing_cr)
}

fn utf16_len(line: &str) -> usize {
    line.chars().map(char::len_utf16).sum()
}

fn utf16_col_to_char_byte(line: &str, utf16_col: usize) -> Option<usize> {
    let mut units = 0usize;
    for (byte_idx, ch) in line.char_indices() {
        let next_units = units.saturating_add(ch.len_utf16());
        if utf16_col < next_units {
            return Some(byte_idx);
        }
        units = next_units;
    }
    None
}

fn is_ucm_token_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || matches!(ch, '_' | '.' | '#')
}

fn find_ucm_token_anchor(line: &str, chars: &[(usize, char)], utf16_col: usize) -> Option<usize> {
    if let Some(byte_pos) = utf16_col_to_char_byte(line, utf16_col) {
        let pos = chars.iter().position(|&(b, _)| b == byte_pos)?;
        if is_ucm_token_char(chars[pos].1) {
            Some(pos)
        } else if pos > 0 && is_ucm_token_char(chars[pos.saturating_sub(1)].1) {
            Some(pos.saturating_sub(1))
        } else {
            None
        }
    } else {
        let last_idx = chars.len().saturating_sub(1);
        is_ucm_token_char(chars[last_idx].1).then_some(last_idx)
    }
}

fn extract_token_with_range_at_utf16(
    line: &str,
    utf16_col: usize,
) -> Option<(String, usize, usize)> {
    if utf16_col > utf16_len(line) || line.is_empty() {
        return None;
    }
    let chars: Vec<(usize, char)> = line.char_indices().collect();
    if chars.is_empty() {
        return None;
    }
    let anchor_idx = find_ucm_token_anchor(line, &chars, utf16_col)?;
    let mut left = anchor_idx;
    while left > 0 && is_ucm_token_char(chars[left.saturating_sub(1)].1) {
        left = left.saturating_sub(1);
    }
    let mut right = anchor_idx.saturating_add(1);
    while right < chars.len() && is_ucm_token_char(chars[right].1) {
        right = right.saturating_add(1);
    }
    let start_byte = chars[left].0;
    let end_byte = match chars.get(right) {
        Some(&(b, _)) => b,
        None => line.len(),
    };
    let raw = line.get(start_byte..end_byte)?;
    let anchor_rel = chars[anchor_idx].0.saturating_sub(start_byte);
    let prefix_end = anchor_rel.saturating_add(1).min(raw.len());
    let scoped_start = raw
        .get(..prefix_end)
        .and_then(|h| h.rfind('#'))
        .unwrap_or(0);
    let scoped_end = raw
        .get(prefix_end..)
        .and_then(|t| t.find('#'))
        .map_or(raw.len(), |off| prefix_end.saturating_add(off));
    let scoped = raw.get(scoped_start..scoped_end)?;
    let leading_dots = scoped.bytes().take_while(|&b| b == b'.').count();
    let trimmed = scoped.trim_matches('.');
    if trimmed.is_empty() || trimmed == "#" || trimmed.len() > MAX_LSP_TOKEN_BYTES {
        return None;
    }
    let tok_start = start_byte
        .saturating_add(scoped_start)
        .saturating_add(leading_dots);
    let tok_end = tok_start.saturating_add(trimmed.len());
    Some((
        trimmed.to_string(),
        utf16_len(line.get(..tok_start)?),
        utf16_len(line.get(..tok_end)?),
    ))
}

fn extract_token_at_utf16(line: &str, utf16_col: usize) -> Option<String> {
    extract_token_with_range_at_utf16(line, utf16_col).map(|(tok, _, _)| tok)
}

fn search_symbols_by_hash(
    snap: &NamespaceSnapshot,
    raw_hp: &str,
) -> Result<Vec<TermMatch>, UcmCliError> {
    let lower_hp = raw_hp.to_ascii_lowercase();
    if lower_hp.is_empty()
        || lower_hp.len() > 64
        || !lower_hp
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Ok(Vec::new());
    }
    let q = TermQuery {
        prefix: None,
        hash_prefix: Some(lower_hp),
        signature_digest: None,
        spec_id: None,
    };
    let mut matches = find_terms(snap, &q).map_err(map_store_err)?;
    matches.truncate(MAX_LSP_SYMBOLS);
    Ok(matches)
}

fn search_symbols_by_text(
    snap: &NamespaceSnapshot,
    lower_query: &str,
) -> Result<Vec<TermMatch>, UcmCliError> {
    let mut results: Vec<TermMatch> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();

    let is_valid_prefix = lower_query.len() <= MAX_UCM_PATH_BYTES
        && lower_query
            .bytes()
            .all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'_' | b'.'));
    if is_valid_prefix {
        let prefix_q = TermQuery {
            prefix: Some(lower_query.to_string()),
            hash_prefix: None,
            signature_digest: None,
            spec_id: None,
        };
        for item in find_terms(snap, &prefix_q).map_err(map_store_err)? {
            if results.len() >= MAX_LSP_SYMBOLS {
                break;
            }
            if seen.insert(item.path.clone()) {
                results.push(item);
            }
        }
    }

    if results.len() < MAX_LSP_SYMBOLS {
        for item in find_terms(snap, &TermQuery::all()).map_err(map_store_err)? {
            if results.len() >= MAX_LSP_SYMBOLS {
                break;
            }
            let path_match = item.path.to_ascii_lowercase().contains(lower_query);
            let doc_match = item
                .binding
                .doc_summary
                .to_ascii_lowercase()
                .contains(lower_query);
            if (path_match || doc_match) && seen.insert(item.path.clone()) {
                results.push(item);
            }
        }
    }
    Ok(results)
}

fn search_snapshot_symbols(
    snap: &NamespaceSnapshot,
    query: &str,
) -> Result<Vec<TermMatch>, UcmCliError> {
    if query.is_empty() {
        let mut all = find_terms(snap, &TermQuery::all()).map_err(map_store_err)?;
        all.truncate(MAX_LSP_SYMBOLS);
        return Ok(all);
    }
    if let Some(raw_hp) = query.strip_prefix('#') {
        return search_symbols_by_hash(snap, raw_hp);
    }
    let lower_query = query.to_ascii_lowercase();
    search_symbols_by_text(snap, &lower_query)
}

fn compute_reverse_dep_callers(
    snap: &NamespaceSnapshot,
    self_path: Option<&str>,
    dag_root: &Blake3Hex32,
) -> Vec<String> {
    if let Some(path_str) = self_path {
        if let Ok(parsed_path) = UcmPath::parse(path_str) {
            let mut perturbed = *dag_root.as_bytes();
            perturbed[0] ^= 0xff;
            let other_root = Blake3Hex32::from_bytes(perturbed);
            if let Ok(Some(preview)) = preview_update_frontier(snap, &parsed_path, &other_root) {
                return preview.affected_dependents;
            }
        }
    }
    let mut callers: BTreeSet<String> = BTreeSet::new();
    for (term_path, binding) in &snap.terms {
        if Some(term_path.as_str()) == self_path {
            continue;
        }
        if binding.callee_roots.iter().any(|r| r == dag_root) {
            callers.insert(term_path.clone());
        }
    }
    callers.into_iter().collect()
}

struct ParetoHoverSummary {
    isa_tag: String,
    has_proof_admitted: bool,
    detail: String,
}

fn format_pareto_isa_display(isa_tag: &str) -> String {
    if isa_tag == "riscv64" {
        "`riscv64` (`riscv64-lp64`)".to_string()
    } else {
        format!("`{isa_tag}`")
    }
}

fn format_world_ownership(has_world_token: bool) -> &'static str {
    if has_world_token {
        "linear-world"
    } else {
        "pure-no-world"
    }
}

fn append_effect_signature_markdown(
    md: &mut String,
    body_mask: EffectMask,
    has_world_token: bool,
    static_ct_level: u8,
) {
    let world = format_world_ownership(has_world_token);
    md.push_str(&format!(
        "- **effects**: `{body_mask}` (world_ownership=`{world}`, static_ct=`ct{static_ct_level}`)\n"
    ));
}

fn derive_arena_effect_summary(
    arena: &FlatDagArena,
) -> Result<(EffectMask, bool, u8), noble_store_core::storage_port::StoreError> {
    let prof = derive_nfd1_effect_profile(arena)?;
    let has_world_token = (prof.direct_effects().raw() & EFFECT_WORLD_TOKEN) != 0;
    let mut body_bits: u32 = 0;
    for node in arena.nodes() {
        match node {
            FlatDagNode::SwLoad {
                rc,
                width: _,
                dst: _,
                base: _,
                idx: _,
            }
            | FlatDagNode::SwLoadBE {
                rc,
                width: _,
                dst: _,
                base: _,
                idx: _,
            } => {
                body_bits |= EFFECT_MEM_READ;
                if matches!(rc, MemRegionClass::MmioVolatile) {
                    body_bits |= EFFECT_WORLD_TOKEN;
                }
            }
            FlatDagNode::SwStore {
                rc,
                width: _,
                base: _,
                idx: _,
                val: _,
            }
            | FlatDagNode::SwStoreBE {
                rc,
                width: _,
                base: _,
                idx: _,
                val: _,
            } => {
                body_bits |= EFFECT_MEM_WRITE;
                if matches!(rc, MemRegionClass::MmioVolatile) {
                    body_bits |= EFFECT_WORLD_TOKEN;
                }
            }
            FlatDagNode::SwCall {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            }
            | FlatDagNode::SwCallSW {
                dst: _,
                callee_idx: _,
                callee_hash: _,
                args: _,
            } => {
                body_bits |= EFFECT_CALL_SW;
            }
            _ => {}
        }
    }
    let body_mask = EffectMask::from_raw_checked(body_bits)?;
    Ok((body_mask, has_world_token, prof.static_ct_level()))
}

fn verify_and_decode_npc1_leaf(
    sharded: &ShardedDiskBlobStore,
    leaf_key: &Blake3Hex32,
    leaf_val: &Blake3Hex32,
) -> Result<ProofCacheEntry, RpcErr> {
    let raw = sharded
        .get_blob(leaf_val)
        .map_err(map_npc1_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
        .ok_or_else(|| {
            (
                RPC_INTERNAL_ERROR,
                E_NUCM_STORE,
                format!("NPC1 leaf blob `{}` missing from CAS", leaf_val.to_hex()),
            )
        })?;
    if Blake3Hex32::of_bytes(&raw) != *leaf_val {
        return Err((
            RPC_INTERNAL_ERROR,
            crate::ucm_cli::E_NUCM_REMOTE_TAMPER,
            format!("NPC1 leaf blob `{}` digest mismatch", leaf_val.to_hex()),
        ));
    }
    let entry = ProofCacheEntry::decode_npc1(&raw)
        .map_err(map_npc1_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
    let expected_key = cache_hamt_key(entry.key())
        .map_err(map_npc1_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
    if &expected_key != leaf_key {
        return Err((
            RPC_INTERNAL_ERROR,
            crate::ucm_cli::E_NUCM_REMOTE_TAMPER,
            format!(
                "NPC1 leaf key `{}` disagrees with decoded key `{}`",
                leaf_key.to_hex(),
                expected_key.to_hex()
            ),
        ));
    }
    Ok(entry)
}

fn record_npc1_entry_for_root(
    entry: &ProofCacheEntry,
    target_dag_root: &Blake3Hex32,
    out: &mut LiveNpc1Summary,
) {
    if &entry.key().dag_root != target_dag_root {
        return;
    }
    match entry.payload() {
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: _,
            proof_nld1_blob: _,
            semantics_blake3: _,
            nanoda_stack_bytes: _,
            con_ron_verified: _,
            leanchecker_verified: _,
            proven_step_bound,
            proven_stack_bytes,
        } => {
            out.option_b_proofs.push(Npc1ProofMetric {
                isa_tag: entry.key().isa_tag.clone(),
                proven_step_bound: *proven_step_bound,
                proven_stack_bytes: *proven_stack_bytes,
                checker_id: entry.key().checker_id.clone(),
            });
        }
        ProofCachePayload::PureTest {
            input_digest: _,
            output_digest: _,
            passed,
            step_count: _,
        } => {
            if *passed {
                out.pure_test_passed = out.pure_test_passed.saturating_add(1);
            } else {
                out.pure_test_failed = out.pure_test_failed.saturating_add(1);
            }
        }
        ProofCachePayload::SiliconFuzz {
            calls_executed: _,
            guard_page_prot_none: _,
            stack_poison_pattern: _,
            mismatches: _,
        } => {
            out.silicon_fuzz_count = out.silicon_fuzz_count.saturating_add(1);
        }
    }
}

fn push_npc1_internal_children(
    bitmap: u16,
    children: &[Blake3Hex32],
    path: [u8; MAX_HAMT_DEPTH],
    depth: usize,
    stack: &mut Vec<(Blake3Hex32, [u8; MAX_HAMT_DEPTH], usize)>,
) -> Result<(), RpcErr> {
    if depth >= MAX_HAMT_DEPTH {
        return Err((
            RPC_INTERNAL_ERROR,
            E_NUCM_STORE,
            format!("NPC1 HAMT internal node at MAX_HAMT_DEPTH ({MAX_HAMT_DEPTH})"),
        ));
    }
    let mut child_idx = 0usize;
    let mut pairs: Vec<(u8, Blake3Hex32)> = Vec::with_capacity(children.len());
    for nib in 0u8..16u8 {
        if (bitmap & (1u16 << u32::from(nib))) != 0 {
            if let Some(child) = children.get(child_idx) {
                pairs.push((nib, child.clone()));
            }
            child_idx = child_idx.saturating_add(1);
        }
    }
    for (nib, child) in pairs.into_iter().rev() {
        let mut next_path = path;
        next_path[depth] = nib;
        stack.push((child, next_path, depth.saturating_add(1)));
    }
    Ok(())
}

fn lookup_live_npc1_summary(
    store_dir: &Path,
    target_dag_root: &Blake3Hex32,
) -> Result<LiveNpc1Summary, RpcErr> {
    let Some(root) = read_proof_cache_root_file(store_dir)
        .map_err(|e| (RPC_INTERNAL_ERROR, E_NUCM_STORE, e.to_string()))?
    else {
        return Ok(LiveNpc1Summary::empty());
    };
    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs"))
        .map_err(|e| (RPC_INTERNAL_ERROR, E_NUCM_STORE, e.to_string()))?;
    let mut summary = LiveNpc1Summary::empty();
    let mut visited: BTreeSet<Blake3Hex32> = BTreeSet::new();
    let mut stack: Vec<(Blake3Hex32, [u8; MAX_HAMT_DEPTH], usize)> =
        vec![(root, [0u8; MAX_HAMT_DEPTH], 0)];
    while let Some((node_digest, path, depth)) = stack.pop() {
        if depth > MAX_HAMT_DEPTH || visited.len() >= MAX_HAMT_REACHABLE_BLOBS {
            return Err((
                RPC_INTERNAL_ERROR,
                E_NUCM_STORE,
                "NPC1 HAMT traversal exceeded bounded depth or node limit".to_string(),
            ));
        }
        if !visited.insert(node_digest.clone()) {
            return Err((
                RPC_INTERNAL_ERROR,
                crate::ucm_cli::E_NUCM_REMOTE_TAMPER,
                format!(
                    "NPC1 HAMT diamond-DAG node `{}` forbidden",
                    node_digest.to_hex()
                ),
            ));
        }
        let raw = sharded
            .get_blob(&node_digest)
            .map_err(map_npc1_store_err)
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
            .ok_or_else(|| {
                (
                    RPC_INTERNAL_ERROR,
                    E_NUCM_STORE,
                    format!("NPC1 HAMT node `{}` missing", node_digest.to_hex()),
                )
            })?;
        if Blake3Hex32::of_bytes(&raw) != node_digest {
            return Err((
                RPC_INTERNAL_ERROR,
                crate::ucm_cli::E_NUCM_REMOTE_TAMPER,
                format!("NPC1 HAMT node `{}` digest mismatch", node_digest.to_hex()),
            ));
        }
        let node = decode_proof_cache_hamt_node(&raw)
            .map_err(map_npc1_store_err)
            .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
        match node {
            ProofCacheHamtNode::Leaf { key, val } => {
                validate_hamt_leaf_path_prefix(&key, &path[..depth])
                    .map_err(map_npc1_store_err)
                    .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
                let entry = verify_and_decode_npc1_leaf(&sharded, &key, &val)?;
                record_npc1_entry_for_root(&entry, target_dag_root, &mut summary);
            }
            ProofCacheHamtNode::Internal { bitmap, children } => {
                push_npc1_internal_children(bitmap, &children, path, depth, &mut stack)?;
            }
        }
    }
    Ok(summary)
}

fn append_proof_cache_badge_markdown(
    md: &mut String,
    npc1: &LiveNpc1Summary,
    has_pareto_proof_admitted: bool,
) {
    let badge = npc1.badge(has_pareto_proof_admitted);
    let mut extras: Vec<String> = vec![
        format!("option_b_proofs={}", npc1.option_b_proofs.len()),
        format!("pure_tests={}", npc1.pure_test_passed),
    ];
    if npc1.silicon_fuzz_count > 0 {
        extras.push(format!("silicon_fuzz={}", npc1.silicon_fuzz_count));
    }
    if has_pareto_proof_admitted && npc1.pure_test_passed > 0 {
        extras.push("[PureTest Cached]".to_string());
    }
    md.push_str(&format!(
        "- **proof_cache_badge**: `{}` ({})\n",
        badge.as_str(),
        extras.join(", ")
    ));
    for proof in npc1.option_b_proofs.iter().take(6) {
        md.push_str(&format!(
            "  - `npc1`: isa=`{}`, steps=`{}`, stack=`{}B`, checker=`{}`\n",
            proof.isa_tag, proof.proven_step_bound, proof.proven_stack_bytes, proof.checker_id
        ));
    }
}

fn derive_stored_term_effects(
    store: &LocalOfflineStore,
    binding: &TermBinding,
) -> Result<(EffectMask, bool, u8), RpcErr> {
    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex())
        .map_err(map_flat_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
    let arena = get_flat_dag(store, &binding.dag_blob, expected_root)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
    derive_arena_effect_summary(&arena)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))
}

fn collect_sibling_aliases(
    snap: &NamespaceSnapshot,
    self_path: &str,
    dag_root: &Blake3Hex32,
) -> Vec<String> {
    snap.terms
        .iter()
        .filter(|(p, b)| p.as_str() != self_path && &b.dag_root == dag_root)
        .map(|(p, _)| p.clone())
        .collect()
}

fn cmp_pareto_candidates(a: &ParetoCandidate, b: &ParetoCandidate) -> core::cmp::Ordering {
    (
        a.step_bound(),
        a.code_bytes(),
        a.stack_bytes(),
        Reverse(a.ct_level()),
        a.npkg_blob_blake3(),
        a.proof_blob_blake3(),
        a.dep_cut_mask(),
    )
        .cmp(&(
            b.step_bound(),
            b.code_bytes(),
            b.stack_bytes(),
            Reverse(b.ct_level()),
            b.npkg_blob_blake3(),
            b.proof_blob_blake3(),
            b.dep_cut_mask(),
        ))
}

fn lookup_pareto_summary_for_isa(
    store: &LocalOfflineStore,
    pareto_root: &Blake3Hex32,
    spec_id: &Blake3Hex32,
    isa_tag: &str,
) -> Result<Option<ParetoHoverSummary>, (i64, &'static str, String)> {
    let key = pareto_frontier_key(spec_id, isa_tag);
    let Some(frontier_blob) = hamt_get(store, Some(pareto_root), &key)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?
    else {
        return Ok(None);
    };
    let frontier = load_pareto_frontier(store, Some(pareto_root), spec_id, isa_tag)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
    let best_admitted = frontier
        .iter()
        .filter(|c| c.is_proof_admitted())
        .min_by(|a, b| cmp_pareto_candidates(a, b));
    let (has_proof_admitted, detail) = match best_admitted {
        Some(cand) => (
            true,
            format!(
                "tier=`{}`, steps=`{}`, stack=`{}B`, code=`{}B`, ct=`{}`, npkg=`{}`",
                cand.admission_tier().as_str(),
                cand.step_bound(),
                cand.stack_bytes(),
                cand.code_bytes(),
                cand.ct_level(),
                hex_prefix16(cand.npkg_blob_blake3()),
            ),
        ),
        None => {
            let unadmitted_note = match frontier.iter().min_by(|a, b| cmp_pareto_candidates(a, b)) {
                Some(cand) => format!(
                    "; best unadmitted steps=`{}`, stack=`{}B`",
                    cand.step_bound(),
                    cand.stack_bytes()
                ),
                None => String::new(),
            };
            (
                false,
                format!(
                    "frontier_blob=`{}` (structural_unadmitted only{unadmitted_note})",
                    hex_prefix16(&frontier_blob)
                ),
            )
        }
    };
    Ok(Some(ParetoHoverSummary {
        isa_tag: isa_tag.to_string(),
        has_proof_admitted,
        detail,
    }))
}

fn lookup_pareto_summaries(
    store: &LocalOfflineStore,
    store_dir: &Path,
    spec_id: &Blake3Hex32,
) -> Result<Vec<ParetoHoverSummary>, (i64, &'static str, String)> {
    let world_ref = AtomicWorldRootRef::open_existing(store_dir.to_path_buf()).map_err(|e| {
        (
            RPC_INTERNAL_ERROR,
            E_NUCM_STORE,
            format!("open world_root.hex ref failed: {e}"),
        )
    })?;
    let Some(world_digest) = world_ref.read_current().map_err(|e| {
        (
            RPC_INTERNAL_ERROR,
            E_NUCM_STORE,
            format!("read world_root.hex failed: {e}"),
        )
    })?
    else {
        return Ok(Vec::new());
    };
    let world = load_world_root(store, &world_digest)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
    let Some(pareto_root) = world.pareto_egraph_root() else {
        return Ok(Vec::new());
    };

    let mut entries: Vec<ParetoHoverSummary> = Vec::with_capacity(CANONICAL_ISA_PROFILES.len());
    for isa in CANONICAL_ISA_PROFILES {
        if let Some(summary) =
            lookup_pareto_summary_for_isa(store, pareto_root, spec_id, isa.as_str())?
        {
            entries.push(summary);
        }
    }
    Ok(entries)
}

fn append_callers_markdown(md: &mut String, callers: &[String]) {
    if callers.is_empty() {
        md.push_str("- **reverse_dep_callers**: `none`\n");
        return;
    }
    let shown = callers.len().min(MAX_HOVER_CALLERS);
    let listed = callers[..shown].join("`, `");
    if callers.len() > shown {
        let extra = callers.len().saturating_sub(shown);
        md.push_str(&format!(
            "- **reverse_dep_callers** ({}): `{listed}` (+{extra} more)\n",
            callers.len()
        ));
    } else {
        md.push_str(&format!(
            "- **reverse_dep_callers** ({}): `{listed}`\n",
            callers.len()
        ));
    }
}

fn append_pareto_markdown(md: &mut String, entries: &[ParetoHoverSummary]) {
    if entries.is_empty() {
        return;
    }
    md.push_str("\n### Pareto Multi-ISA Frontier\n");
    for entry in entries {
        let display_isa = format_pareto_isa_display(&entry.isa_tag);
        md.push_str(&format!("- {display_isa}: {}\n", entry.detail));
    }
}

fn format_npkg_status(npkg_v3_blob: Option<&Blake3Hex32>) -> String {
    match npkg_v3_blob {
        Some(blob) => format!("present (`{}`) [execution_admitted: false]", blob.to_hex()),
        None => "absent [execution_admitted: false]".to_string(),
    }
}

struct HoverContext<'a> {
    store: &'a LocalOfflineStore,
    store_dir: &'a Path,
    branch: &'a BranchName,
    snap: &'a NamespaceSnapshot,
}

fn render_ambiguous_hash_hover(
    snap: &NamespaceSnapshot,
    branch: &BranchName,
    lower_hash_prefix: &str,
) -> Result<String, (i64, &'static str, String)> {
    let query = TermQuery {
        prefix: None,
        hash_prefix: Some(lower_hash_prefix.to_string()),
        signature_digest: None,
        spec_id: None,
    };
    let matches = find_terms(snap, &query)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;

    let mut md = String::new();
    md.push_str(&format!(
        "### Ambiguous Noble UCM Hash Prefix `#{lower_hash_prefix}`\n"
    ));
    md.push_str(&format!("- **branch**: `{}`\n", branch.as_str()));
    md.push_str(&format!(
        "- **status**: `{E_NUCM_AMBIGUOUS_HASH}` — `#{lower_hash_prefix}` matches {} stored terms \
         with distinct DAG roots; provide a longer prefix to disambiguate.\n",
        matches.len()
    ));
    let shown = matches.len().min(MAX_HOVER_CALLERS);
    for item in &matches[..shown] {
        md.push_str(&format!(
            "- `{}` -> `#{}`\n",
            item.path,
            hex_prefix16(&item.binding.dag_root)
        ));
    }
    if matches.len() > shown {
        let extra = matches.len().saturating_sub(shown);
        md.push_str(&format!("- (+{extra} more matching terms)\n"));
    }
    md.push_str("- **execution_admitted**: `false`\n");
    Ok(md)
}

fn append_ucm_term_identity_markdown(
    md: &mut String,
    branch: &BranchName,
    path: &str,
    binding: &TermBinding,
    aliases: &[String],
    open_analyzed: Option<&AnalyzedDocument>,
) {
    let TermBinding {
        dag_blob,
        dag_root,
        signature_digest,
        spec_id,
        npkg_v3_blob: _,
        callee_roots,
        doc_summary,
    } = binding;
    md.push_str(&format!("### Noble UCM Term `{path}`\n"));
    md.push_str(&format!("- **branch**: `{}`\n", branch.as_str()));
    md.push_str(&format!("- **dag_root**: `#{}`\n", dag_root.to_hex()));
    md.push_str(&format!("- **dag_blob**: `{}`\n", dag_blob.to_hex()));
    md.push_str(&format!(
        "- **signature_digest**: `{}`\n",
        signature_digest.to_hex()
    ));
    let spec_display = match spec_id {
        Some(sid) => format!("`{}`", sid.to_hex()),
        None => "`none`".to_string(),
    };
    md.push_str(&format!("- **spec_id**: {spec_display}\n"));
    if !doc_summary.is_empty() {
        md.push_str(&format!("- **doc**: {doc_summary}\n"));
    }
    if !aliases.is_empty() {
        md.push_str(&format!("- **aliases**: `{}`\n", aliases.join("`, `")));
    }
    if let Some(analyzed) = open_analyzed {
        if &analyzed.dag_root == dag_root {
            md.push_str(&format!(
                "- **buffer**: `fn {}` (arity=`{}`, dag_nodes=`{}`, stack=`{}B`)\n",
                analyzed.fn_name, analyzed.arity, analyzed.dag_nodes, analyzed.static_stack_bytes
            ));
        }
    }
    if !callee_roots.is_empty() {
        let prefixes: Vec<String> = callee_roots.iter().take(8).map(hex_prefix16).collect();
        md.push_str(&format!(
            "- **callee_roots** ({}): `#{}`\n",
            callee_roots.len(),
            prefixes.join("`, `#")
        ));
    }
}

fn render_ucm_term_hover(
    ctx: &HoverContext<'_>,
    path: &str,
    binding: &TermBinding,
    aliases: &[String],
    open_analyzed: Option<&AnalyzedDocument>,
) -> Result<String, (i64, &'static str, String)> {
    let mut md = String::new();
    append_ucm_term_identity_markdown(&mut md, ctx.branch, path, binding, aliases, open_analyzed);

    let (body_effect_mask, has_world_token, static_ct_level) =
        derive_stored_term_effects(ctx.store, binding)?;
    append_effect_signature_markdown(&mut md, body_effect_mask, has_world_token, static_ct_level);

    let pareto = match &binding.spec_id {
        Some(sid) => lookup_pareto_summaries(ctx.store, ctx.store_dir, sid)?,
        None => Vec::new(),
    };
    let has_proof_admitted = pareto.iter().any(|p| p.has_proof_admitted);
    let npc1 = lookup_live_npc1_summary(ctx.store_dir, &binding.dag_root)?;
    append_proof_cache_badge_markdown(&mut md, &npc1, has_proof_admitted);

    let callers = compute_reverse_dep_callers(ctx.snap, Some(path), &binding.dag_root);
    append_callers_markdown(&mut md, &callers);
    md.push_str(&format!(
        "- **npkg_v3**: {}\n",
        format_npkg_status(binding.npkg_v3_blob.as_ref())
    ));
    md.push_str("- **execution_admitted**: `false`\n");
    append_pareto_markdown(&mut md, &pareto);
    Ok(md)
}

enum BufferTermMatch<'a> {
    ExactHash {
        path: String,
        binding: &'a TermBinding,
    },
    NameMatchDivergentHash {
        path: String,
        stored_dag_root: Blake3Hex32,
    },
}

fn find_matching_term_for_buffer<'a>(
    snap: &'a NamespaceSnapshot,
    analyzed: &AnalyzedDocument,
) -> Option<BufferTermMatch<'a>> {
    for (path, binding) in &snap.terms {
        if binding.dag_root == analyzed.dag_root {
            return Some(BufferTermMatch::ExactHash {
                path: path.clone(),
                binding,
            });
        }
    }
    for (path, binding) in &snap.terms {
        let leaf = match path.rsplit('.').next() {
            Some(seg) => seg,
            None => path.as_str(),
        };
        if leaf == analyzed.fn_name {
            return Some(BufferTermMatch::NameMatchDivergentHash {
                path: path.clone(),
                stored_dag_root: binding.dag_root.clone(),
            });
        }
    }
    None
}

fn append_exact_buffer_match_hover(
    md: &mut String,
    ctx: &HoverContext<'_>,
    path: &str,
    binding: &TermBinding,
) -> Result<(), (i64, &'static str, String)> {
    md.push_str(&format!(
        "- **ucm_path**: `{path}` (branch `{}`)\n",
        ctx.branch.as_str()
    ));
    let aliases = collect_sibling_aliases(ctx.snap, path, &binding.dag_root);
    if !aliases.is_empty() {
        md.push_str(&format!("- **aliases**: `{}`\n", aliases.join("`, `")));
    }
    let spec_display = match &binding.spec_id {
        Some(sid) => format!("`{}`", sid.to_hex()),
        None => "`none`".to_string(),
    };
    md.push_str(&format!("- **spec_id**: {spec_display}\n"));
    let pareto = match &binding.spec_id {
        Some(sid) => lookup_pareto_summaries(ctx.store, ctx.store_dir, sid)?,
        None => Vec::new(),
    };
    let has_proof_admitted = pareto.iter().any(|p| p.has_proof_admitted);
    let npc1 = lookup_live_npc1_summary(ctx.store_dir, &binding.dag_root)?;
    append_proof_cache_badge_markdown(md, &npc1, has_proof_admitted);

    let callers = compute_reverse_dep_callers(ctx.snap, Some(path), &binding.dag_root);
    append_callers_markdown(md, &callers);
    md.push_str(&format!(
        "- **npkg_v3**: {}\n",
        format_npkg_status(binding.npkg_v3_blob.as_ref())
    ));
    md.push_str("- **execution_admitted**: `false`\n");
    append_pareto_markdown(md, &pareto);
    Ok(())
}

fn append_open_doc_header_markdown(md: &mut String, analyzed: &AnalyzedDocument) {
    md.push_str(&format!("### Noble SSA Buffer `fn {}`\n", analyzed.fn_name));
    md.push_str(&format!("- **arity**: `{}`\n", analyzed.arity));
    md.push_str(&format!("- **dag_nodes**: `{}`\n", analyzed.dag_nodes));
    md.push_str(&format!(
        "- **static_stack_bytes**: `{}`\n",
        analyzed.static_stack_bytes
    ));
    append_effect_signature_markdown(
        md,
        analyzed.body_effect_mask,
        analyzed.has_world_token,
        analyzed.static_ct_level,
    );
    md.push_str(&format!(
        "- **dag_root**: `#{}`\n",
        analyzed.dag_root.to_hex()
    ));
    md.push_str(&format!(
        "- **dag_blob**: `{}`\n",
        analyzed.dag_blob.to_hex()
    ));
    md.push_str(&format!(
        "- **signature_digest**: `{}`\n",
        analyzed.signature_digest.to_hex()
    ));
    md.push_str(&format!("- **ssa_blake3**: `{}`\n", analyzed.ssa_blake3));
}

fn render_open_doc_hover(
    live_opt: Option<&(LocalOfflineStore, NamespaceSnapshot)>,
    store_dir: &Path,
    branch: &BranchName,
    analyzed: &AnalyzedDocument,
) -> Result<String, (i64, &'static str, String)> {
    let mut md = String::new();
    append_open_doc_header_markdown(&mut md, analyzed);

    if let Some((store, snap)) = live_opt {
        match find_matching_term_for_buffer(snap, analyzed) {
            Some(BufferTermMatch::ExactHash { path, binding }) => {
                let ctx = HoverContext {
                    store,
                    store_dir,
                    branch,
                    snap,
                };
                append_exact_buffer_match_hover(&mut md, &ctx, &path, binding)?;
                return Ok(md);
            }
            Some(BufferTermMatch::NameMatchDivergentHash {
                path,
                stored_dag_root,
            }) => {
                md.push_str(&format!(
                    "- **status**: `uncommitted_edit_diverges_from_stored_term` \
                     (stored `{path}` on branch `{}` has `stored_dag_root` `#{}` != \
                     `buffer_dag_root` `#{}`)\n",
                    branch.as_str(),
                    stored_dag_root.to_hex(),
                    analyzed.dag_root.to_hex(),
                ));
                let callers = compute_reverse_dep_callers(snap, None, &analyzed.dag_root);
                append_callers_markdown(&mut md, &callers);
            }
            None => {
                let callers = compute_reverse_dep_callers(snap, None, &analyzed.dag_root);
                append_callers_markdown(&mut md, &callers);
            }
        }
    }

    md.push_str("- **proof_cache_badge**: `[Unproved]` (uncommitted buffer)\n");
    md.push_str("- **spec_id**: `none`\n");
    md.push_str("- **npkg_v3**: absent [execution_admitted: false]\n");
    md.push_str("- **execution_admitted**: `false`\n");
    Ok(md)
}

fn append_z3_hover_markdown(md: &mut String, z3: &Z3HoverSummary) {
    md.push_str("\n### Live Z3 QF_BV Contract Check\n");
    match z3 {
        Z3HoverSummary::Counterexample {
            failing_clause,
            bindings,
        } => {
            md.push_str(&format!("- **verdict**: `{E_Z3_COUNTEREXAMPLE}`\n"));
            md.push_str(&format!("- **failing_clause**: `{failing_clause}`\n"));
            md.push_str(&format!(
                "- **counterexample_inputs**: `{}`\n",
                format_z3_bindings(bindings)
            ));
        }
        Z3HoverSummary::UnsatHintOnly { checked_clauses } => {
            md.push_str(&format!(
                "- **verdict**: `unsat_hint_only` (checked_clauses=`{checked_clauses}`; Lean 4.35 required for admission)\n"
            ));
        }
        Z3HoverSummary::SolverUnavailable { searched } => {
            md.push_str(&format!(
                "- **verdict**: `solver_unavailable` (searched: {searched})\n"
            ));
        }
        Z3HoverSummary::Unknown { reason } => {
            md.push_str(&format!("- **verdict**: `unknown` ({reason})\n"));
        }
    }
    md.push_str("- **trusted**: `false` | **execution_admitted**: `false`\n");
}

fn make_hover_response(markdown: &str) -> Value {
    json!({
        "contents": {
            "kind": "markdown",
            "value": markdown,
        }
    })
}

type RpcErr = (i64, &'static str, String);

fn invalid_params(msg: impl Into<String>) -> RpcErr {
    (RPC_INVALID_PARAMS, E_NUCM_LSP_PROTOCOL, msg.into())
}

fn saturating_u32(val: usize) -> u32 {
    match u32::try_from(val) {
        Ok(v) => v,
        Err(_) => u32::MAX,
    }
}

const fn classify_static_effect_from_mask(mask: EffectMask) -> StaticEffectTag {
    let bits = mask.raw();
    if (bits & (EFFECT_WORLD_TOKEN | EFFECT_CALL_SW)) != 0 {
        StaticEffectTag::World
    } else if (bits & EFFECT_MEM_WRITE) != 0 {
        StaticEffectTag::MemWrite
    } else if (bits & EFFECT_MEM_READ) != 0 {
        StaticEffectTag::MemRead
    } else {
        StaticEffectTag::Pure
    }
}

fn project_virtual_document(
    store: &LocalOfflineStore,
    snap: &NamespaceSnapshot,
    parsed: &ParsedVirtualDocUri,
) -> Result<Value, RpcErr> {
    let (resolved_path, binding, _aliases) = resolve_term_selector(snap, &parsed.selector)
        .map_err(|e| (RPC_INVALID_PARAMS, e.code, e.message))?;

    if let Some(ref hp) = parsed.expected_hash_prefix {
        if !binding.dag_root.to_hex().starts_with(hp) {
            return Err(invalid_params(format!(
                "virtualDocument hash prefix `#{hp}` does not match `{resolved_path}` \
                 dag_root `#{}`",
                hex_prefix16(&binding.dag_root)
            )));
        }
    }

    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex())
        .map_err(map_flat_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;
    let reconstructed = get_store_world_prog_dag(store, &binding.dag_blob, expected_root)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INTERNAL_ERROR, e.code, e.message))?;

    let fn_name = derive_view_fn_name(&resolved_path);
    let projected = render_store_world_prog_view(&reconstructed, parsed.style, &fn_name)
        .map_err(|msg| (RPC_INTERNAL_ERROR, E_NUCM_STORE, msg))?;

    let canonical_uri = make_ucm_style_uri(
        &parsed.branch,
        &resolved_path,
        &binding.dag_root,
        parsed.style,
    );
    Ok(json!({
        "uri": canonical_uri,
        "branch": parsed.branch.as_str(),
        "path": resolved_path,
        "dag_root": binding.dag_root.to_hex(),
        "dag_blob": binding.dag_blob.to_hex(),
        "style": parsed.style.as_str(),
        "languageId": dag_view_language_id(parsed.style),
        "text": projected,
        "readOnly": true,
        "nonAuthoritativeView": true,
        "execution_admitted": false,
    }))
}

fn dag_view_language_id(style: DagViewStyle) -> &'static str {
    match style {
        DagViewStyle::Nssa | DagViewStyle::NssaAnnotated => "nssa",
        DagViewStyle::Rust => "rust",
        DagViewStyle::C => "c",
    }
}

struct ParsedVirtualDocUri {
    branch: BranchName,
    selector: String,
    expected_hash_prefix: Option<String>,
    style: DagViewStyle,
}

fn parse_virtual_doc_params(params: Option<&Value>) -> Result<String, RpcErr> {
    let obj = params
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("`noble/virtualDocument` params must be a JSON object"))?;
    let uri = obj
        .get("uri")
        .and_then(Value::as_str)
        .ok_or_else(|| invalid_params("missing string `params.uri` for `noble/virtualDocument`"))?;
    if uri.is_empty() || uri.len() > MAX_LSP_URI_BYTES {
        return Err(invalid_params(format!(
            "`params.uri` length outside 1..={MAX_LSP_URI_BYTES}"
        )));
    }
    Ok(uri.to_string())
}

fn validate_hex_prefix(raw: &str) -> Result<String, RpcErr> {
    if raw.is_empty() || raw.len() > 64 || !raw.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(invalid_params(format!(
            "invalid hash prefix `#{raw}` (expected 1..=64 ASCII hex digits)"
        )));
    }
    Ok(raw.to_ascii_lowercase())
}

fn parse_virtual_doc_query(query: &str) -> Result<DagViewStyle, RpcErr> {
    if query.is_empty() {
        return Err(invalid_params(
            "empty query string in `noble/virtualDocument` URI",
        ));
    }
    let mut style_opt: Option<DagViewStyle> = None;
    for pair in query.split('&') {
        let Some((key, val)) = pair.split_once('=') else {
            return Err(invalid_params(format!(
                "malformed query parameter `{pair}` in `noble/virtualDocument` URI"
            )));
        };
        if key != "style" {
            return Err(invalid_params(format!(
                "unsupported query parameter `{key}` in `noble/virtualDocument` URI"
            )));
        }
        if style_opt.is_some() {
            return Err(invalid_params(
                "duplicate `style` query parameter in `noble/virtualDocument` URI",
            ));
        }
        let parsed = DagViewStyle::parse(val).map_err(invalid_params)?;
        style_opt = Some(parsed);
    }
    match style_opt {
        Some(style) => Ok(style),
        None => Ok(DagViewStyle::Nssa),
    }
}

fn split_virtual_doc_tail(tail: &str) -> Result<(&str, Option<&str>, Option<&str>), RpcErr> {
    let hash_count = tail.bytes().filter(|&b| b == b'#').count();
    let query_count = tail.bytes().filter(|&b| b == b'?').count();
    if hash_count > 1 || query_count > 1 {
        return Err(invalid_params(
            "`noble/virtualDocument` URI may contain at most one `#` and one `?`",
        ));
    }
    let hash_pos = tail.find('#');
    let query_pos = tail.find('?');
    match (hash_pos, query_pos) {
        (None, None) => Ok((tail, None, None)),
        (Some(hp), None) => Ok((&tail[..hp], Some(&tail[hp + 1..]), None)),
        (None, Some(qp)) => Ok((&tail[..qp], None, Some(&tail[qp + 1..]))),
        (Some(hp), Some(qp)) if hp < qp => {
            Ok((&tail[..hp], Some(&tail[hp + 1..qp]), Some(&tail[qp + 1..])))
        }
        (Some(hp), Some(qp)) => Ok((&tail[..qp], Some(&tail[hp + 1..]), Some(&tail[qp + 1..hp]))),
    }
}

fn parse_virtual_doc_uri(raw_uri: &str) -> Result<ParsedVirtualDocUri, RpcErr> {
    let Some(rest) = raw_uri.strip_prefix("noble-ucm:///") else {
        return Err(invalid_params(
            "`noble/virtualDocument` URI must use `noble-ucm:///` scheme",
        ));
    };
    if rest
        .bytes()
        .any(|b| b.is_ascii_control() || b.is_ascii_whitespace() || b == b'\\')
    {
        return Err(invalid_params(
            "`noble/virtualDocument` URI contains forbidden whitespace, control, or backslash characters",
        ));
    }
    let Some((raw_branch, tail)) = rest.split_once('/') else {
        return Err(invalid_params(
            "`noble/virtualDocument` URI must have format `noble-ucm:///<branch>/<path>`",
        ));
    };
    let branch =
        BranchName::parse(raw_branch).map_err(|e| (RPC_INVALID_PARAMS, e.code, e.message))?;

    let (raw_path, raw_hash, raw_query) = split_virtual_doc_tail(tail)?;
    let style = match raw_query {
        Some(q) => parse_virtual_doc_query(q)?,
        None => DagViewStyle::Nssa,
    };

    if raw_path.is_empty() {
        let Some(hp_raw) = raw_hash else {
            return Err(invalid_params(
                "`noble/virtualDocument` URI requires a UCM path or `#<hash_prefix>`",
            ));
        };
        let hp = validate_hex_prefix(hp_raw)?;
        return Ok(ParsedVirtualDocUri {
            branch,
            selector: format!("#{hp}"),
            expected_hash_prefix: None,
            style,
        });
    }

    let path = UcmPath::parse(raw_path)
        .map_err(map_store_err)
        .map_err(|e| (RPC_INVALID_PARAMS, e.code, e.message))?;
    let expected_hash_prefix = match raw_hash {
        Some(hp_raw) => Some(validate_hex_prefix(hp_raw)?),
        None => None,
    };
    Ok(ParsedVirtualDocUri {
        branch,
        selector: path.as_str().to_string(),
        expected_hash_prefix,
        style,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LspPosition {
    line: usize,
    character: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LspRange {
    start: LspPosition,
    end: LspPosition,
}

fn pos_in_range(line: usize, ch: usize, range: LspRange) -> bool {
    (line, ch) >= (range.start.line, range.start.character)
        && (line, ch) <= (range.end.line, range.end.character)
}

fn parse_lsp_u32_pos(obj: &Map<String, Value>, label: &str) -> Result<LspPosition, RpcErr> {
    let line_u64 = obj
        .get("line")
        .and_then(Value::as_u64)
        .ok_or_else(|| invalid_params(format!("`{label}.line` must be a non-negative integer")))?;
    let char_u64 = obj
        .get("character")
        .and_then(Value::as_u64)
        .ok_or_else(|| {
            invalid_params(format!(
                "`{label}.character` must be a non-negative integer"
            ))
        })?;
    let line_u32 = u32::try_from(line_u64)
        .map_err(|_| invalid_params(format!("`{label}.line` exceeds u32::MAX")))?;
    let char_u32 = u32::try_from(char_u64)
        .map_err(|_| invalid_params(format!("`{label}.character` exceeds u32::MAX")))?;
    let line = match usize::try_from(line_u32) {
        Ok(v) => v,
        Err(_) => usize::MAX,
    };
    let character = match usize::try_from(char_u32) {
        Ok(v) => v,
        Err(_) => usize::MAX,
    };
    Ok(LspPosition { line, character })
}

fn parse_lsp_range_field(obj: &Map<String, Value>) -> Result<LspRange, RpcErr> {
    let range_obj = obj
        .get("range")
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("missing `params.range` object"))?;
    let start_obj = range_obj
        .get("start")
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("missing `params.range.start` object"))?;
    let end_obj = range_obj
        .get("end")
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("missing `params.range.end` object"))?;
    let start = parse_lsp_u32_pos(start_obj, "params.range.start")?;
    let end = parse_lsp_u32_pos(end_obj, "params.range.end")?;
    if start.line > end.line || (start.line == end.line && start.character > end.character) {
        return Err(invalid_params(
            "`params.range.start` must not be after `params.range.end`",
        ));
    }
    Ok(LspRange { start, end })
}

fn parse_text_doc_range(params: Option<&Value>) -> Result<(String, LspRange), RpcErr> {
    let obj = params
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("LSP request params must be a JSON object"))?;
    let td = obj
        .get("textDocument")
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("missing `params.textDocument` object"))?;
    let uri = extract_bounded_uri(td)
        .ok_or_else(|| invalid_params("missing or oversized `params.textDocument.uri`"))?;
    let range = parse_lsp_range_field(obj)?;
    Ok((uri, range))
}

struct ParsedCodeActionParams {
    uri: String,
    only_kinds: Option<Vec<String>>,
}

fn parse_code_action_params(params: Option<&Value>) -> Result<ParsedCodeActionParams, RpcErr> {
    let obj = params
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("`textDocument/codeAction` params must be a JSON object"))?;
    let td = obj
        .get("textDocument")
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("missing `params.textDocument` object"))?;
    let uri = extract_bounded_uri(td)
        .ok_or_else(|| invalid_params("missing or oversized `params.textDocument.uri`"))?;
    let _range = parse_lsp_range_field(obj)?;
    let ctx = obj
        .get("context")
        .and_then(Value::as_object)
        .ok_or_else(|| invalid_params("missing `params.context` object"))?;
    if let Some(diags) = ctx.get("diagnostics") {
        if !diags.is_array() {
            return Err(invalid_params(
                "`params.context.diagnostics` must be a JSON array",
            ));
        }
    }
    let only_kinds = match ctx.get("only") {
        None | Some(Value::Null) => None,
        Some(Value::Array(items)) => {
            if items.len() > MAX_LSP_CODE_ACTION_ONLY_KINDS {
                return Err(invalid_params(format!(
                    "`params.context.only` length {} exceeds MAX_LSP_CODE_ACTION_ONLY_KINDS \
                     ({MAX_LSP_CODE_ACTION_ONLY_KINDS})",
                    items.len()
                )));
            }
            let mut kinds: Vec<String> = Vec::with_capacity(items.len());
            for item in items {
                let s = item.as_str().ok_or_else(|| {
                    invalid_params("`params.context.only` entries must be strings")
                })?;
                if s.len() > MAX_LSP_CODE_ACTION_KIND_BYTES {
                    return Err(invalid_params(format!(
                        "`params.context.only` entry byte length {} exceeds \
                         MAX_LSP_CODE_ACTION_KIND_BYTES ({MAX_LSP_CODE_ACTION_KIND_BYTES})",
                        s.len()
                    )));
                }
                kinds.push(s.to_string());
            }
            Some(kinds)
        }
        Some(Value::Bool(_) | Value::Number(_) | Value::String(_) | Value::Object(_)) => {
            return Err(invalid_params(
                "`params.context.only` must be an array of strings",
            ));
        }
    };
    Ok(ParsedCodeActionParams { uri, only_kinds })
}

fn is_nssa_fn_header_line(line: &str) -> bool {
    let trimmed = line.trim_start();
    trimmed.starts_with("fn ") || trimmed.starts_with("fn\t")
}

fn append_fn_header_store_context(
    live_opt: Option<&(LocalOfflineStore, NamespaceSnapshot)>,
    store_dir: &Path,
    analyzed: &AnalyzedDocument,
    parts: &mut Vec<String>,
) -> Result<(), RpcErr> {
    let Some((store, snap)) = live_opt else {
        parts.push("uncommitted".to_string());
        return Ok(());
    };
    match find_matching_term_for_buffer(snap, analyzed) {
        Some(BufferTermMatch::ExactHash { path, binding }) => {
            parts.push(path);
            let Some(ref sid) = binding.spec_id else {
                return Ok(());
            };
            let pareto = lookup_pareto_summaries(store, store_dir, sid)?;
            if !pareto.is_empty() {
                let isas: Vec<&str> = pareto.iter().map(|p| p.isa_tag.as_str()).collect();
                parts.push(format!("pareto=[{}]", isas.join(",")));
            }
        }
        Some(BufferTermMatch::NameMatchDivergentHash {
            path,
            stored_dag_root: _,
        }) => {
            parts.push(format!("uncommitted (diverges from {path})"));
        }
        None => {
            parts.push("uncommitted".to_string());
        }
    }
    Ok(())
}

fn build_fn_header_inlay_hint(
    live_opt: Option<&(LocalOfflineStore, NamespaceSnapshot)>,
    store_dir: &Path,
    analyzed: &AnalyzedDocument,
    line_idx: usize,
    line_text: &str,
) -> Result<Value, RpcErr> {
    let root8 = hex_prefix8(&analyzed.dag_root);
    let mut parts: Vec<String> = vec![
        format!("#{root8}"),
        format!("arity={}", analyzed.arity),
        format!("effect={}", analyzed.static_effect.as_str()),
    ];
    append_fn_header_store_context(live_opt, store_dir, analyzed, &mut parts)?;

    let label = format!("  /* {} */", parts.join(" | "));
    Ok(json!({
        "position": {
            "line": saturating_u32(line_idx),
            "character": saturating_u32(utf16_len(line_text)),
        },
        "label": label,
        "kind": 1,
        "paddingLeft": true,
    }))
}

enum HashPrefixLookup<'a> {
    Unique {
        path: &'a str,
        binding: &'a TermBinding,
    },
    Ambiguous,
    NotFound,
}

fn lookup_hash_prefix_in_snapshot<'a>(
    snap: &'a NamespaceSnapshot,
    lower_hex: &str,
) -> HashPrefixLookup<'a> {
    if lower_hex.is_empty()
        || lower_hex.len() > 64
        || !lower_hex
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return HashPrefixLookup::NotFound;
    }
    let mut found: Option<(&'a str, &'a TermBinding)> = None;
    for (path, binding) in &snap.terms {
        let root_hex = binding.dag_root.to_hex();
        let blob_hex = binding.dag_blob.to_hex();
        if !root_hex.starts_with(lower_hex) && !blob_hex.starts_with(lower_hex) {
            continue;
        }
        match found {
            None => {
                found = Some((path.as_str(), binding));
            }
            Some((_, first_binding)) => {
                if binding.dag_root != first_binding.dag_root
                    || binding.dag_blob != first_binding.dag_blob
                {
                    return HashPrefixLookup::Ambiguous;
                }
            }
        }
    }
    match found {
        Some((path, binding)) => HashPrefixLookup::Unique { path, binding },
        None => HashPrefixLookup::NotFound,
    }
}

fn format_hash_inlay_label(snap: &NamespaceSnapshot, lower_hex: &str) -> Option<String> {
    match lookup_hash_prefix_in_snapshot(snap, lower_hex) {
        HashPrefixLookup::Unique { path, binding } => {
            let npkg_tag = if binding.npkg_v3_blob.is_some() {
                "npkg_v3"
            } else {
                "no_npkg"
            };
            Some(format!(" /* {path} [{npkg_tag}] */"))
        }
        HashPrefixLookup::Ambiguous => Some(format!(" /* ambiguous #{lower_hex} */")),
        HashPrefixLookup::NotFound => None,
    }
}

fn collect_line_hash_inlay_hints(
    snap: &NamespaceSnapshot,
    line_idx: usize,
    line_text: &str,
    range: LspRange,
    scans_remaining: &mut usize,
    out: &mut Vec<Value>,
) {
    let mut chars = line_text.chars().peekable();
    let mut utf16_col = 0usize;
    let mut hex_buf = String::with_capacity(64);

    while *scans_remaining > 0 && out.len() < MAX_LSP_INLAY_HINTS {
        let Some(ch) = chars.next() else {
            break;
        };
        utf16_col = utf16_col.saturating_add(ch.len_utf16());
        if line_idx == range.end.line && utf16_col > range.end.character {
            break;
        }
        if ch != '#' {
            continue;
        }
        hex_buf.clear();
        let mut hex_len = 0usize;
        while let Some(&next_ch) = chars.peek() {
            if !next_ch.is_ascii_hexdigit() {
                break;
            }
            let _ = chars.next();
            utf16_col = utf16_col.saturating_add(next_ch.len_utf16());
            hex_len = hex_len.saturating_add(1);
            if hex_buf.len() < 65 {
                hex_buf.push(next_ch.to_ascii_lowercase());
            }
        }
        let trailing_ident = chars
            .peek()
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == '_');
        if trailing_ident || hex_len < 6 || hex_len > 64 {
            continue;
        }
        if !pos_in_range(line_idx, utf16_col, range) {
            continue;
        }
        *scans_remaining = scans_remaining.saturating_sub(1);
        if let Some(label) = format_hash_inlay_label(snap, &hex_buf) {
            out.push(json!({
                "position": {
                    "line": saturating_u32(line_idx),
                    "character": saturating_u32(utf16_col),
                },
                "label": label,
                "kind": 1,
                "paddingLeft": true,
            }));
        }
    }
}

fn make_command_code_action(
    title: &str,
    kind: &str,
    command: &str,
    arguments: Vec<Value>,
) -> Value {
    json!({
        "title": title,
        "kind": kind,
        "command": {
            "title": title,
            "command": command,
            "arguments": arguments,
        }
    })
}

fn make_move_term_code_action(
    branch: &BranchName,
    path: &str,
    dag_root: &Blake3Hex32,
    caller_count: usize,
) -> Value {
    let rename_title = format!("Noble UCM: Rename `{path}` in namespace (zero-cost move preview)");
    make_command_code_action(
        &rename_title,
        "refactor.rewrite",
        "noble.ucm.moveTerm",
        vec![json!({
            "branch": branch.as_str(),
            "old_path": path,
            "dag_root": dag_root.to_hex(),
            "affected_callers": caller_count,
            "zero_cost_hash_preserved": true,
            "proposal_only": true,
            "cli_command": format!("noble ucm move {path} <new.path> --branch {}", branch.as_str()),
            "execution_admitted": false,
        })],
    )
}

fn build_exact_match_code_actions(
    snap: &NamespaceSnapshot,
    branch: &BranchName,
    path: &str,
    binding: &TermBinding,
    out: &mut Vec<Value>,
) {
    let rust_uri = make_ucm_style_uri(branch, path, &binding.dag_root, DagViewStyle::Rust);
    out.push(make_command_code_action(
        "Noble UCM: Open projected Rust view",
        "source",
        "noble.ucm.openVirtualDocument",
        vec![json!(rust_uri)],
    ));

    let c_uri = make_ucm_style_uri(branch, path, &binding.dag_root, DagViewStyle::C);
    out.push(make_command_code_action(
        "Noble UCM: Open projected C view",
        "source",
        "noble.ucm.openVirtualDocument",
        vec![json!(c_uri)],
    ));

    let callers = compute_reverse_dep_callers(snap, Some(path), &binding.dag_root);
    if !callers.is_empty() {
        let title = format!("Noble UCM: Propagate to {} caller(s)", callers.len());
        out.push(make_command_code_action(
            &title,
            "refactor",
            "noble.ucm.propagateTerm",
            vec![json!({
                "branch": branch.as_str(),
                "path": path,
                "dag_root": binding.dag_root.to_hex(),
                "affected_callers": callers.len(),
                "execution_admitted": false,
            })],
        ));
    }

    if let Some(ref sid) = binding.spec_id {
        out.push(make_command_code_action(
            "Noble UCM: Resolve Pareto ISA frontier",
            "source",
            "noble.ucm.resolvePareto",
            vec![json!({
                "branch": branch.as_str(),
                "path": path,
                "spec_id": sid.to_hex(),
                "execution_admitted": false,
            })],
        ));
    }

    out.push(make_move_term_code_action(
        branch,
        path,
        &binding.dag_root,
        callers.len(),
    ));
}

fn build_divergent_code_actions(
    snap: &NamespaceSnapshot,
    branch: &BranchName,
    path: &str,
    stored_dag_root: &Blake3Hex32,
    new_dag_root: &Blake3Hex32,
    out: &mut Vec<Value>,
) {
    let title = format!("Noble UCM: Update `{path}` in store (hash diverged)");
    out.push(make_command_code_action(
        &title,
        "quickfix",
        "noble.ucm.updateTerm",
        vec![json!({
            "branch": branch.as_str(),
            "path": path,
            "old_dag_root": stored_dag_root.to_hex(),
            "new_dag_root": new_dag_root.to_hex(),
            "execution_admitted": false,
        })],
    ));

    let callers = compute_reverse_dep_callers(snap, Some(path), stored_dag_root);
    let patch_title = format!(
        "Noble UCM: Preview patch frontier for `{path}` ({} caller(s))",
        callers.len()
    );
    out.push(make_command_code_action(
        &patch_title,
        "refactor.rewrite",
        "noble.ucm.patchPreview",
        vec![json!({
            "branch": branch.as_str(),
            "path": path,
            "old_dag_root": stored_dag_root.to_hex(),
            "new_dag_root": new_dag_root.to_hex(),
            "affected_callers": callers,
            "proposal_only": true,
            "cli_command": format!("noble ucm update <file.nssa> --as {path} --branch {}", branch.as_str()),
            "execution_admitted": false,
        })],
    ));
}

fn parse_rename_params(params: Option<&Value>) -> Result<(String, usize, usize, String), RpcErr> {
    let (uri, line, character) = parse_text_doc_position(params)?;
    let new_name = params
        .and_then(Value::as_object)
        .and_then(|o| o.get("newName"))
        .and_then(Value::as_str)
        .ok_or_else(|| {
            invalid_params("missing string `params.newName` for `textDocument/rename`")
        })?;
    if new_name.is_empty() || new_name.len() > MAX_UCM_PATH_BYTES {
        return Err(invalid_params(format!(
            "`params.newName` length outside 1..={MAX_UCM_PATH_BYTES}"
        )));
    }
    Ok((uri, line, character, new_name.to_string()))
}

fn is_path_boundary_byte(b: Option<u8>) -> bool {
    match b {
        None => true,
        Some(ch) => !is_ucm_token_char(char::from(ch)),
    }
}

fn collect_path_text_edits(doc_text: &str, old_path: &str, new_path: &str) -> Vec<Value> {
    let mut edits: Vec<Value> = Vec::new();
    let old_len = old_path.len();
    if old_len == 0 {
        return edits;
    }
    for (line_idx, raw_line) in doc_text.split('\n').enumerate() {
        let line = strip_trailing_cr(raw_line);
        let bytes = line.as_bytes();
        let mut search_from = 0usize;
        while let Some(rel) = line.get(search_from..).and_then(|s| s.find(old_path)) {
            let start = search_from.saturating_add(rel);
            let end = start.saturating_add(old_len);
            let prev_b = start.checked_sub(1).and_then(|i| bytes.get(i).copied());
            let next_b = bytes.get(end).copied();
            if is_path_boundary_byte(prev_b) && is_path_boundary_byte(next_b) {
                let start_u16 = line.get(..start).map_or(0, utf16_len);
                let end_u16 = line.get(..end).map_or(start_u16, utf16_len);
                edits.push(json!({
                    "range": {
                        "start": { "line": saturating_u32(line_idx), "character": saturating_u32(start_u16) },
                        "end": { "line": saturating_u32(line_idx), "character": saturating_u32(end_u16) },
                    },
                    "newText": new_path,
                }));
            }
            search_from = end;
            if edits.len() >= MAX_LSP_INLAY_HINTS {
                return edits;
            }
        }
    }
    edits
}

fn build_rename_preview_response(
    branch: &BranchName,
    snap: &NamespaceSnapshot,
    uri: &str,
    doc: &OpenDocument,
    old_path: &str,
    new_path: &str,
    binding: &TermBinding,
) -> Result<Value, RpcErr> {
    if new_path == old_path {
        return Err(invalid_params(format!(
            "`newName` `{new_path}` equals current UCM path `{old_path}`"
        )));
    }
    if snap.terms.contains_key(new_path) {
        return Err(invalid_params(format!(
            "target UCM path `{new_path}` already exists on branch `{}`",
            branch.as_str()
        )));
    }
    let callers = compute_reverse_dep_callers(snap, Some(old_path), &binding.dag_root);
    let edits = collect_path_text_edits(&doc.text, old_path, new_path);
    let mut changes = Map::new();
    if !edits.is_empty() {
        changes.insert(uri.to_string(), Value::Array(edits));
    }
    Ok(json!({
        "changes": Value::Object(changes),
        "nobleUcmRenamePreview": {
            "proposal_only": true,
            "store_mutated": false,
            "zero_cost_hash_preserved": true,
            "branch": branch.as_str(),
            "old_path": old_path,
            "new_path": new_path,
            "dag_root": binding.dag_root.to_hex(),
            "affected_callers": callers,
            "cli_command": format!("noble ucm move {old_path} {new_path} --branch {}", branch.as_str()),
            "execution_admitted": false,
        }
    }))
}

fn build_nsrc_quick_code_actions(
    uri: &str,
    branch: &BranchName,
    analyzed: Option<&AnalyzedDocument>,
    out: &mut Vec<Value>,
) {
    let target = match analyzed {
        Some(a) => match UcmPath::parse(&a.fn_name) {
            Ok(p) => p.as_str().to_string(),
            Err(_) => a.fn_name.to_ascii_lowercase(),
        },
        None => "module.entry".to_string(),
    };
    let dag_root_hex = analyzed.map(|a| a.dag_root.to_hex());

    out.push(make_command_code_action(
        "Auto-prove via noble ucm prove --auto",
        "quickfix",
        "noble.ucm.autoProve",
        vec![json!({
            "uri": uri,
            "branch": branch.as_str(),
            "target": target,
            "dag_root": dag_root_hex,
            "proposal_only": true,
            "cli_command": format!("noble ucm prove {target} --auto --branch {}", branch.as_str()),
            "execution_admitted": false,
        })],
    ));

    out.push(make_command_code_action(
        "Optimize via noble evolve --synthesize",
        "refactor.rewrite",
        "noble.evolve.synthesize",
        vec![json!({
            "uri": uri,
            "branch": branch.as_str(),
            "target": target,
            "dag_root": dag_root_hex,
            "proposal_only": true,
            "cli_command": format!("noble evolve --synthesize --target {target}"),
            "execution_admitted": false,
        })],
    ));
}

fn build_uncommitted_code_action(branch: &BranchName, analyzed: &AnalyzedDocument) -> Value {
    let suggested_path = match UcmPath::parse(&analyzed.fn_name) {
        Ok(p) => p.as_str().to_string(),
        Err(_) => analyzed.fn_name.to_ascii_lowercase(),
    };
    let title = format!("Noble UCM: Add `{}` to store", analyzed.fn_name);
    make_command_code_action(
        &title,
        "quickfix",
        "noble.ucm.addTerm",
        vec![json!({
            "branch": branch.as_str(),
            "suggested_path": suggested_path,
            "dag_root": analyzed.dag_root.to_hex(),
            "execution_admitted": false,
        })],
    )
}

fn matches_code_action_filter(action: &Value, only_kinds: &[String]) -> bool {
    if only_kinds.is_empty() {
        return true;
    }
    let Some(kind) = action.get("kind").and_then(Value::as_str) else {
        return false;
    };
    only_kinds.iter().any(|allowed| {
        kind == allowed.as_str()
            || kind
                .strip_prefix(allowed.as_str())
                .is_some_and(|rest| rest.starts_with('.'))
    })
}
