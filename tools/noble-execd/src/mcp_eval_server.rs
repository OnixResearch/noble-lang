#![forbid(unsafe_code)]
//! Live Production `noble-eval-mcp` JSON-RPC 2.0 MCP Server (`tools/noble-execd`).
//!
//! Exposes 4 proof-carrying MCP tools directly over [`crate::agent_eval::AgentEvalRuntime`]:
//! 1. `noble_eval_admit_digest` — unconditional `#![no_std]` `NoStdLeanKernel` CIC replay
//!    against the SERVER-OWNED [`McpEvalPolicy`] (expected statements, code bindings and the
//!    trusted SP 800-208 LMS/HSS publisher key; a caller supplies only the package, its
//!    signature, the input and a capability grant) + bounded auth-keyed LRU cache + hard
//!    `EvalCapGrant`. It returns a deterministic BLAKE3 digest of the verified code slice and
//!    input (`code_executed: false`); it does not run the symbol (audit finding H2).
//! 2. `noble_eval_inspect` — structural `.npkg` v3 header/ISA/symbols/NPTB/ELF W^X inspection
//!    WITHOUT executing (`admitted: false`, `is_independent_kernel_verified: false`).
//! 3. `noble_eval_stats` — bounded cache occupancy, hit/miss counters, active handle count,
//!    revocations, and rejected attack counters.
//! 4. `noble_eval_revoke` — explicit handle eviction/revocation by `npkg_blake3` forcing cold
//!    CIC replay on subsequent calls.
//!
//! Security & Structural Invariants:
//! - `#![forbid(unsafe_code)]`, zero lint-suppression attributes, zero `..` struct wildcards.
//! - EVERY incoming JSON-RPC 2.0 frame is validated by Verus-verified
//!   `noble_pcc_core::tcb_parsers::strict_json_core::validate_strict_json_document` BEFORE
//!   `serde_json` deserialization (rejecting duplicate keys, excess nesting, invalid escapes,
//!   floats, leading zeros, and trailing garbage fail-closed with JSON-RPC `-32700`/`-32600`).
//! - Hard bounded frame size (`MAX_MCP_FRAME_BYTES = 4 MiB`), bounded header lines, and bounded
//!   LRU handle pool; oversized frames drain cleanly without unbounded allocation so the server
//!   stays alive and serves subsequent valid requests.
//! - Supports BOTH newline-delimited JSON-RPC AND `Content-Length:` LSP-style stdio framing.

use std::collections::{BTreeMap, VecDeque};
use std::io::{BufRead, Write};

use noble_pcc_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, TargetIsa, ELF64_PHENTSIZE, ELF_MAGIC, PF_W, PF_X,
    PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS,
};
use noble_pcc_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatSliceEntry, NFAT_MAGIC, NFAT_SLICE_ALIGN_8,
};
use noble_pcc_core::tcb_parsers::strict_json_core::{
    parse_strict_u64_decimal, validate_strict_json_document, StrictJsonCoreError,
    STRICT_JSON_MAX_DEPTH,
};
use noble_verify_core::lean_kernel_nostd::{BaseEnvCheckpoint, DeltaCodeBinding};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    reject_legacy_v1_v2_container, verify_npkg_v3_structural_bytes, NpkgV3Auth,
    ReleaseKeyCustodyProfile, E_NPKG_V3_UNAUTHENTICATED,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::pqc_lms::{
    HssPublicKey as CoreHssPk, HssSignature as CoreHssSig, LmsPublicKey as CoreLmsPk,
    LmsSignature as CoreLmsSig,
};

use crate::agent_eval::{
    compute_auth_blake3, AgentEvalRuntime, EvalAdmissionPolicy, EvalCapGrant, EvalReceipt,
    DEFAULT_EVAL_CACHE_CAPACITY,
    E_EVAL_DEV_KEY_FORBIDDEN, E_EVAL_INVALID_CONFIG, E_EVAL_ISA_FORBIDDEN, E_EVAL_LMS_INVALID,
    E_EVAL_PAYLOAD_TAMPERED, E_EVAL_UNBOUND_STATEMENT, E_EVAL_WX_VIOLATION,
    MAX_EVAL_CACHE_CAPACITY,
};

/// Hard maximum size of a single incoming MCP JSON-RPC 2.0 frame (`4 MiB`).
pub const MAX_MCP_FRAME_BYTES: usize = 4 * 1024 * 1024;
/// Maximum byte length of a single LSP-style header line.
pub const MAX_MCP_HEADER_LINE_BYTES: usize = 4_096;
/// Maximum number of LSP-style headers permitted before a frame body.
pub const MAX_MCP_HEADER_LINES: usize = 32;
/// Maximum oversized `Content-Length` body drained to preserve stream framing alignment (`16 MiB`).
pub const MAX_MCP_OVERSIZED_DRAIN_BYTES: usize = 16 * 1024 * 1024;
/// Maximum base Lean NDJSON checkpoint file size accepted by `noble-exec mcp-eval` (`64 MiB`).
pub const MAX_MCP_BASE_NDJSON_BYTES: u64 = 64 * 1024 * 1024;
/// Maximum distinct `(stmt_blake3, auth_blake3)` handles cached per `npkg_blake3`.
pub const MAX_MCP_AUTH_VARIANTS_PER_NPKG: usize = 16;
/// Maximum consumer-pinned expected statement entries per tool invocation.
pub const MAX_MCP_EXPECTED_STATEMENTS: usize = 256;

pub const MCP_PROTOCOL_VERSION: &str = "2024-11-05";
pub const MCP_SERVER_NAME: &str = "noble-eval-mcp";
pub const MCP_SERVER_VERSION: &str = env!("CARGO_PKG_VERSION");

pub const JSONRPC_PARSE_ERROR: i64 = -32700;
pub const JSONRPC_INVALID_REQUEST: i64 = -32600;
pub const JSONRPC_METHOD_NOT_FOUND: i64 = -32601;
pub const JSONRPC_INVALID_PARAMS: i64 = -32602;
pub const JSONRPC_ADMISSION_DENIED: i64 = -32001;

pub const E_MCP_PARSE_ERROR: &str = "E_MCP_PARSE_ERROR";
pub const E_MCP_DUPLICATE_JSON_KEY: &str = "E_MCP_DUPLICATE_JSON_KEY";
pub const E_MCP_STRICT_JSON: &str = "E_MCP_STRICT_JSON";
pub const E_MCP_FRAME_TOO_LARGE: &str = "E_MCP_FRAME_TOO_LARGE";
pub const E_MCP_INVALID_JSONRPC: &str = "E_MCP_INVALID_JSONRPC";
pub const E_MCP_UNKNOWN_METHOD: &str = "E_MCP_UNKNOWN_METHOD";
pub const E_MCP_UNKNOWN_TOOL: &str = "E_MCP_UNKNOWN_TOOL";
pub const E_MCP_INVALID_PARAMS: &str = "E_MCP_INVALID_PARAMS";
/// A tool call tried to supply part of the admission policy (statements, code bindings or the
/// trusted key), which only the server operator configures (audit finding H2).
pub const E_MCP_POLICY_FROM_CALLER_FORBIDDEN: &str = "E_MCP_POLICY_FROM_CALLER_FORBIDDEN";
/// Maximum size of the operator's `--policy-json` file (`16 MiB`).
pub const MAX_MCP_POLICY_JSON_BYTES: u64 = 16 * 1024 * 1024;

/// Trusted publisher key the server admits packages from; set by the operator, never by a call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum McpTrustedPublisher {
    Lms(CoreLmsPk),
    Hss(CoreHssPk),
}

/// Server-owned admission policy (audit finding H2). Expected statements, code bindings and the
/// trusted publisher all come from operator configuration; tool arguments can neither supply
/// nor widen any of them.
#[derive(Clone, Debug)]
pub struct McpEvalPolicy {
    pub expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    pub trusted_publisher: McpTrustedPublisher,
}

impl McpEvalPolicy {
    fn admission(&self) -> EvalAdmissionPolicy<'_> {
        EvalAdmissionPolicy {
            expected_statements: &self.expected_statements,
            symbol_bindings: &self.symbol_bindings,
        }
    }

    /// Parse the operator policy file:
    /// `{"expected_statements": [{"isa","symbol","ast"}...],
    ///   "symbol_bindings": [{"isa","symbol","code_def","code_layout","meaning_closure_blake3"}...],
    ///   "trusted_publisher": {"lms_pubkey_hex": "..."} | {"hss_pubkey_hex": "..."}}`.
    /// Every statement key must have a binding and vice versa.
    pub fn from_json_bytes(raw: &[u8]) -> Result<Self, crate::error::Failure> {
        validate_strict_json_document(raw, STRICT_JSON_MAX_DEPTH).map_err(|e| {
            crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("policy JSON failed Verus strict_json_core validation: {e:?}"),
            )
        })?;
        let val: serde_json::Value = serde_json::from_slice(raw).map_err(|e| {
            crate::error::Failure::new(E_EVAL_INVALID_CONFIG, format!("policy JSON: {e}"))
        })?;
        let obj = val.as_object().ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_INVALID_CONFIG, "policy JSON must be an object")
        })?;
        const POLICY_KEYS: [&str; 3] = ["expected_statements", "symbol_bindings", "trusted_publisher"];
        if obj.len() != POLICY_KEYS.len() || POLICY_KEYS.iter().any(|k| !obj.contains_key(*k)) {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "policy JSON must hold exactly `expected_statements`, `symbol_bindings` and `trusted_publisher`",
            ));
        }
        let expected_statements = parse_expected_statements_json(
            obj.get("expected_statements").unwrap_or(&serde_json::Value::Null),
        )?;
        let symbol_bindings = parse_symbol_bindings_json(
            obj.get("symbol_bindings").unwrap_or(&serde_json::Value::Null),
        )?;
        if expected_statements.keys().ne(symbol_bindings.keys()) {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "policy `expected_statements` and `symbol_bindings` must cover exactly the same (isa, symbol) keys",
            ));
        }
        let publisher = obj
            .get("trusted_publisher")
            .and_then(serde_json::Value::as_object)
            .ok_or_else(|| {
                crate::error::Failure::new(
                    E_EVAL_INVALID_CONFIG,
                    "policy `trusted_publisher` must be an object",
                )
            })?;
        let trusted_publisher = match (publisher.get("lms_pubkey_hex"), publisher.get("hss_pubkey_hex")) {
            (Some(serde_json::Value::String(hex)), None) if publisher.len() == 1 => {
                McpTrustedPublisher::Lms(CoreLmsPk::from_hex(hex).map_err(|e| {
                    crate::error::Failure::new(E_EVAL_LMS_INVALID, format!("{e}"))
                })?)
            }
            (None, Some(serde_json::Value::String(hex))) if publisher.len() == 1 => {
                let bytes = decode_hex_strict(hex, "trusted_publisher.hss_pubkey_hex")?;
                McpTrustedPublisher::Hss(CoreHssPk::from_bytes(&bytes).map_err(|e| {
                    crate::error::Failure::new(E_EVAL_LMS_INVALID, format!("{e}"))
                })?)
            }
            _ => {
                return Err(crate::error::Failure::new(
                    E_EVAL_INVALID_CONFIG,
                    "policy `trusted_publisher` must hold exactly one of `lms_pubkey_hex` or `hss_pubkey_hex`",
                ))
            }
        };
        Ok(Self {
            expected_statements,
            symbol_bindings,
            trusted_publisher,
        })
    }
}

/// Closed stdio framing enum supporting BOTH newline-delimited JSON-RPC AND `Content-Length:` LSP framing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum McpFrameFormat {
    NewlineDelimited,
    ContentLength,
}

/// Closed MCP JSON-RPC 2.0 method enum (zero wildcard catch-alls).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum McpMethod {
    Initialize,
    NotificationsInitialized,
    Ping,
    ToolsList,
    ToolsCall,
}

impl McpMethod {
    fn parse(raw: &str) -> Option<Self> {
        match raw {
            "initialize" => Some(Self::Initialize),
            "notifications/initialized" => Some(Self::NotificationsInitialized),
            "ping" => Some(Self::Ping),
            "tools/list" => Some(Self::ToolsList),
            "tools/call" => Some(Self::ToolsCall),
            _ => None,
        }
    }
}

/// Closed proof-carrying tool enum exposed by `noble-eval-mcp` (zero wildcard catch-alls).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum McpEvalTool {
    AdmitRun,
    Inspect,
    Stats,
    Revoke,
}

impl McpEvalTool {
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "noble_eval_admit_digest" => Some(Self::AdmitRun),
            "noble_eval_inspect" => Some(Self::Inspect),
            "noble_eval_stats" => Some(Self::Stats),
            "noble_eval_revoke" => Some(Self::Revoke),
            _ => None,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AdmitRun => "noble_eval_admit_digest",
            Self::Inspect => "noble_eval_inspect",
            Self::Stats => "noble_eval_stats",
            Self::Revoke => "noble_eval_revoke",
        }
    }
}

/// Closed error enum for bounded stdio frame reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum McpFrameReadError {
    FrameTooLarge {
        format: McpFrameFormat,
        observed_bytes: usize,
        recoverable: bool,
    },
    InvalidFraming {
        format: McpFrameFormat,
        message: String,
        recoverable: bool,
    },
    Io(String),
}

/// Owned, parsed authentication policy for `noble_eval_admit_run` (NEVER defaults to dev keys).
enum ParsedAuthPolicy {
    PinnedLms {
        pubkey: CoreLmsPk,
        signature: CoreLmsSig,
    },
    PinnedEmbeddedLms {
        pubkey: CoreLmsPk,
        signature: CoreLmsSig,
    },
    PinnedHss {
        pubkey: CoreHssPk,
        signature: CoreHssSig,
    },
}

impl ParsedAuthPolicy {
    fn as_v3_auth(&self) -> NpkgV3Auth<'_> {
        match self {
            Self::PinnedLms { pubkey, signature } => NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey,
                signature,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            Self::PinnedEmbeddedLms { pubkey, signature } => {
                NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
                    pubkey,
                    signature,
                    custody: ReleaseKeyCustodyProfile::ProductionRelease,
                }
            }
            Self::PinnedHss { pubkey, signature } => NpkgV3Auth::PinnedHssSignatureV3 {
                pubkey,
                signature,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
        }
    }
}

/// Structured server statistics returned by `noble_eval_stats`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct McpEvalStatsReport {
    pub server_name: String,
    pub protocol_version: String,
    pub cache_occupancy: usize,
    pub cache_capacity: usize,
    pub active_handle_count: usize,
    pub cold_admissions: u64,
    pub warm_hits: u64,
    pub revocations: u64,
    pub rejected_attacks: u64,
    pub max_frame_bytes: usize,
    pub base_closure_blake3: String,
}

/// Structured admission & digest receipt returned by `noble_eval_admit_digest`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct McpAdmitRunReport {
    pub npkg_blake3: String,
    pub stmt_blake3: String,
    pub auth_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub symbol: String,
    pub isa: String,
    pub cache_hit: bool,
    pub cold_replay_us: u64,
    pub warm_exec_us: u64,
    pub warm_total_us: u64,
    pub total_us: u64,
    pub kernel_steps_used: u64,
    pub eval_steps_used: u64,
    pub output_hex: String,
    pub output_bytes: usize,
    /// Always `false` here: the output is a digest, the symbol is never run (audit H2).
    pub code_executed: bool,
    pub admitted: bool,
    pub is_independent_kernel_verified: bool,
    pub independent_kernel_verified: bool,
}

/// Structured non-executing inspection report returned by `noble_eval_inspect` (`admitted: false`).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct McpInspectReport {
    pub admitted: bool,
    pub is_independent_kernel_verified: bool,
    pub npkg_blake3: String,
    pub header_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_text_blake3: String,
    pub proof_table_blake3: String,
    pub version: u32,
    pub layout: String,
    pub elf_kind: String,
    pub total_file_len: u64,
    pub exec_text_len: u64,
    pub payload_len: u64,
    pub proof_table_entries: usize,
    pub elf_wx_clean: bool,
    pub elf_wx_violation: Option<String>,
    pub symbols: Vec<McpInspectedSymbol>,
}

#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct McpInspectedSymbol {
    pub name: String,
    pub isa: String,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub target_root: String,
    pub nld1_blake3: String,
}

/// Structured revocation receipt returned by `noble_eval_revoke`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct McpRevokeReport {
    pub npkg_blake3: String,
    pub revoked: bool,
    pub evicted_handles: usize,
    pub active_handle_count: usize,
}

/// Bounded LRU pool mapping `npkg_blake3 -> AgentEvalRuntime` so every admission/eval runs
/// through real [`AgentEvalRuntime`] with full `(npkg_blake3, stmt_blake3, auth_blake3)` keying
/// AND supports exact per-`npkg_blake3` eviction/revocation without unbounded memory growth.
struct BoundedRuntimePool {
    capacity: usize,
    entries: BTreeMap<[u8; 32], AgentEvalRuntime>,
    order: VecDeque<[u8; 32]>,
}

impl BoundedRuntimePool {
    fn new(capacity: usize) -> Result<Self, crate::error::Failure> {
        if capacity == 0 || capacity > MAX_EVAL_CACHE_CAPACITY {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("MCP cache capacity {capacity} must be in 1..={MAX_EVAL_CACHE_CAPACITY}"),
            ));
        }
        Ok(Self {
            capacity,
            entries: BTreeMap::new(),
            order: VecDeque::with_capacity(capacity.min(256)),
        })
    }

    fn occupancy(&self) -> usize {
        self.entries.len()
    }

    fn capacity(&self) -> usize {
        self.capacity
    }

    fn active_handle_count(&self) -> usize {
        self.entries.values().map(AgentEvalRuntime::cache_len).sum()
    }

    fn touch_order(&mut self, key: &[u8; 32]) {
        if let Some(pos) = self.order.iter().position(|k| k == key) {
            let _ = self.order.remove(pos);
        }
        self.order.push_back(*key);
    }

    fn eval_for_npkg(
        &mut self,
        npkg_blake3: [u8; 32],
        npkg_bytes: &[u8],
        checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        symbol: &str,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalReceipt, crate::error::Failure> {
        if let Some(existing_rt) = self.entries.get_mut(&npkg_blake3) {
            let receipt = existing_rt.eval(
                npkg_bytes,
                checkpoint,
                policy,
                auth,
                symbol,
                input,
                grant,
            )?;
            self.touch_order(&npkg_blake3);
            return Ok(receipt);
        }

        // Cold npkg: verify in a temporary runtime FIRST so failed attacks NEVER pollute
        // or evict valid cached handles from the bounded LRU pool!
        let mut fresh_rt = AgentEvalRuntime::with_capacity(MAX_MCP_AUTH_VARIANTS_PER_NPKG)?;
        let receipt = fresh_rt.eval(
            npkg_bytes,
            checkpoint,
            policy,
            auth,
            symbol,
            input,
            grant,
        )?;

        while self.entries.len() >= self.capacity {
            if let Some(oldest) = self.order.pop_front() {
                let _ = self.entries.remove(&oldest);
            } else {
                break;
            }
        }
        self.entries.insert(npkg_blake3, fresh_rt);
        self.order.push_back(npkg_blake3);
        Ok(receipt)
    }

    fn revoke(&mut self, npkg_blake3: &[u8; 32]) -> (bool, usize) {
        if let Some(removed) = self.entries.remove(npkg_blake3) {
            if let Some(pos) = self.order.iter().position(|k| k == npkg_blake3) {
                let _ = self.order.remove(pos);
            }
            (true, removed.cache_len())
        } else {
            (false, 0)
        }
    }
}

/// Live Production `noble-eval-mcp` JSON-RPC 2.0 MCP Server.
pub struct McpEvalServer {
    checkpoint: BaseEnvCheckpoint,
    policy: McpEvalPolicy,
    pool: BoundedRuntimePool,
    initialized: bool,
    cold_admissions: u64,
    warm_hits: u64,
    revocations: u64,
    rejected_attacks: u64,
}

impl McpEvalServer {
    pub fn new(checkpoint: BaseEnvCheckpoint, policy: McpEvalPolicy) -> Self {
        Self {
            checkpoint,
            policy,
            pool: BoundedRuntimePool {
                capacity: DEFAULT_EVAL_CACHE_CAPACITY,
                entries: BTreeMap::new(),
                order: VecDeque::with_capacity(DEFAULT_EVAL_CACHE_CAPACITY),
            },
            initialized: false,
            cold_admissions: 0,
            warm_hits: 0,
            revocations: 0,
            rejected_attacks: 0,
        }
    }

    pub fn with_capacity(
        checkpoint: BaseEnvCheckpoint,
        policy: McpEvalPolicy,
        cache_capacity: usize,
    ) -> Result<Self, crate::error::Failure> {
        Ok(Self {
            checkpoint,
            policy,
            pool: BoundedRuntimePool::new(cache_capacity)?,
            initialized: false,
            cold_admissions: 0,
            warm_hits: 0,
            revocations: 0,
            rejected_attacks: 0,
        })
    }

    pub fn stats(&self) -> McpEvalStatsReport {
        McpEvalStatsReport {
            server_name: MCP_SERVER_NAME.to_string(),
            protocol_version: MCP_PROTOCOL_VERSION.to_string(),
            cache_occupancy: self.pool.occupancy(),
            cache_capacity: self.pool.capacity(),
            active_handle_count: self.pool.active_handle_count(),
            cold_admissions: self.cold_admissions,
            warm_hits: self.warm_hits,
            revocations: self.revocations,
            rejected_attacks: self.rejected_attacks,
            max_frame_bytes: MAX_MCP_FRAME_BYTES,
            base_closure_blake3: noble_verify_core::encode_hex(&self.checkpoint.closure_blake3()),
        }
    }

    /// Process a single raw JSON-RPC 2.0 frame byte slice.
    ///
    /// Returns `Ok(Some(json_bytes))` for requests needing a response, or `Ok(None)` for valid
    /// notifications (`notifications/initialized` without `id`).
    pub fn handle_raw_frame(&mut self, raw_bytes: &[u8]) -> Vec<u8> {
        match self.handle_raw_frame_opt(raw_bytes) {
            Some(bytes) => bytes,
            None => Vec::new(),
        }
    }

    /// Process a single raw JSON-RPC 2.0 frame, returning `None` ONLY for valid notifications.
    pub fn handle_raw_frame_opt(&mut self, raw_bytes: &[u8]) -> Option<Vec<u8>> {
        if raw_bytes.len() > MAX_MCP_FRAME_BYTES {
            self.rejected_attacks = self.rejected_attacks.saturating_add(1);
            return Some(serialize_jsonrpc_error(
                serde_json::Value::Null,
                JSONRPC_INVALID_REQUEST,
                E_MCP_FRAME_TOO_LARGE,
                &format!(
                    "MCP frame {} B exceeds MAX_MCP_FRAME_BYTES ({MAX_MCP_FRAME_BYTES} B)",
                    raw_bytes.len()
                ),
            ));
        }

        // MANDATORY Verus-verified strict RFC 8259 validation BEFORE serde_json deserialization!
        if let Err(strict_err) = validate_strict_json_document(raw_bytes, STRICT_JSON_MAX_DEPTH) {
            self.rejected_attacks = self.rejected_attacks.saturating_add(1);
            let (rpc_code, err_code) = map_strict_json_error(strict_err);
            return Some(serialize_jsonrpc_error(
                serde_json::Value::Null,
                rpc_code,
                err_code,
                &format!("Verus strict_json_core rejected request: {strict_err:?}"),
            ));
        }

        let val: serde_json::Value = match serde_json::from_slice(raw_bytes) {
            Ok(v) => v,
            Err(e) => {
                self.rejected_attacks = self.rejected_attacks.saturating_add(1);
                return Some(serialize_jsonrpc_error(
                    serde_json::Value::Null,
                    JSONRPC_PARSE_ERROR,
                    E_MCP_PARSE_ERROR,
                    &format!("JSON decode error: {e}"),
                ));
            }
        };

        let Some(obj) = val.as_object() else {
            self.rejected_attacks = self.rejected_attacks.saturating_add(1);
            return Some(serialize_jsonrpc_error(
                serde_json::Value::Null,
                JSONRPC_INVALID_REQUEST,
                E_MCP_INVALID_JSONRPC,
                "JSON-RPC 2.0 request root must be a JSON object",
            ));
        };

        // Reject unknown top-level JSON-RPC keys fail-closed.
        for key in obj.keys() {
            if !matches!(key.as_str(), "jsonrpc" | "id" | "method" | "params") {
                self.rejected_attacks = self.rejected_attacks.saturating_add(1);
                return Some(serialize_jsonrpc_error(
                    serde_json::Value::Null,
                    JSONRPC_INVALID_REQUEST,
                    E_MCP_INVALID_JSONRPC,
                    &format!("unexpected top-level JSON-RPC key `{key}`"),
                ));
            }
        }

        let has_id = obj.contains_key("id");
        let id = obj.get("id").cloned().unwrap_or(serde_json::Value::Null);
        if !matches!(
            id,
            serde_json::Value::Null | serde_json::Value::Number(_) | serde_json::Value::String(_)
        ) {
            self.rejected_attacks = self.rejected_attacks.saturating_add(1);
            return Some(serialize_jsonrpc_error(
                serde_json::Value::Null,
                JSONRPC_INVALID_REQUEST,
                E_MCP_INVALID_JSONRPC,
                "JSON-RPC 2.0 `id` must be string, integer, or null",
            ));
        }

        if obj.get("jsonrpc").and_then(serde_json::Value::as_str) != Some("2.0") {
            self.rejected_attacks = self.rejected_attacks.saturating_add(1);
            return Some(serialize_jsonrpc_error(
                id,
                JSONRPC_INVALID_REQUEST,
                E_MCP_INVALID_JSONRPC,
                "JSON-RPC `jsonrpc` field must be exact string \"2.0\"",
            ));
        }

        let Some(method_str) = obj.get("method").and_then(serde_json::Value::as_str) else {
            self.rejected_attacks = self.rejected_attacks.saturating_add(1);
            return Some(serialize_jsonrpc_error(
                id,
                JSONRPC_INVALID_REQUEST,
                E_MCP_INVALID_JSONRPC,
                "JSON-RPC `method` must be a non-empty string",
            ));
        };

        let Some(method) = McpMethod::parse(method_str) else {
            self.rejected_attacks = self.rejected_attacks.saturating_add(1);
            return Some(serialize_jsonrpc_error(
                id,
                JSONRPC_METHOD_NOT_FOUND,
                E_MCP_UNKNOWN_METHOD,
                &format!("unknown MCP method `{method_str}`"),
            ));
        };

        let params = obj.get("params");

        match method {
            McpMethod::Initialize => {
                self.initialized = true;
                let result = serde_json::json!({
                    "protocolVersion": MCP_PROTOCOL_VERSION,
                    "capabilities": {
                        "tools": {
                            "listChanged": false
                        }
                    },
                    "serverInfo": {
                        "name": MCP_SERVER_NAME,
                        "version": MCP_SERVER_VERSION
                    }
                });
                Some(serialize_jsonrpc_result(id, result))
            }
            McpMethod::NotificationsInitialized => {
                self.initialized = true;
                if has_id && !id.is_null() {
                    Some(serialize_jsonrpc_result(id, serde_json::json!({})))
                } else {
                    None
                }
            }
            McpMethod::Ping => Some(serialize_jsonrpc_result(id, serde_json::json!({}))),
            McpMethod::ToolsList => Some(serialize_jsonrpc_result(id, build_tools_list_result())),
            McpMethod::ToolsCall => {
                match self.dispatch_tools_call(params) {
                    Ok(call_result) => Some(serialize_jsonrpc_result(id, call_result)),
                    Err((rpc_code, err)) => {
                        self.rejected_attacks = self.rejected_attacks.saturating_add(1);
                        Some(serialize_jsonrpc_error(id, rpc_code, err.code(), err.message()))
                    }
                }
            }
        }
    }

    /// Run the MCP stdio server loop over arbitrary buffered reader & writer, supporting BOTH
    /// newline-delimited JSON-RPC AND `Content-Length:` LSP-style framing per message.
    pub fn serve_io<R: BufRead, W: Write>(
        &mut self,
        reader: &mut R,
        writer: &mut W,
    ) -> Result<(), crate::error::Failure> {
        loop {
            match read_next_mcp_frame(reader) {
                Ok(None) => return Ok(()),
                Ok(Some((format, frame_bytes))) => {
                    if let Some(resp_bytes) = self.handle_raw_frame_opt(&frame_bytes) {
                        write_mcp_frame(writer, format, &resp_bytes)?;
                    }
                }
                Err(McpFrameReadError::FrameTooLarge {
                    format,
                    observed_bytes,
                    recoverable,
                }) => {
                    self.rejected_attacks = self.rejected_attacks.saturating_add(1);
                    let err_bytes = serialize_jsonrpc_error(
                        serde_json::Value::Null,
                        JSONRPC_INVALID_REQUEST,
                        E_MCP_FRAME_TOO_LARGE,
                        &format!(
                            "MCP frame ({observed_bytes} B) exceeds MAX_MCP_FRAME_BYTES ({MAX_MCP_FRAME_BYTES} B)"
                        ),
                    );
                    write_mcp_frame(writer, format, &err_bytes)?;
                    if !recoverable {
                        return Ok(());
                    }
                }
                Err(McpFrameReadError::InvalidFraming {
                    format,
                    message,
                    recoverable,
                }) => {
                    self.rejected_attacks = self.rejected_attacks.saturating_add(1);
                    let err_bytes = serialize_jsonrpc_error(
                        serde_json::Value::Null,
                        JSONRPC_PARSE_ERROR,
                        E_MCP_PARSE_ERROR,
                        &message,
                    );
                    write_mcp_frame(writer, format, &err_bytes)?;
                    if !recoverable {
                        return Ok(());
                    }
                }
                Err(McpFrameReadError::Io(msg)) => {
                    return Err(crate::error::Failure::new(crate::error::E_IO, msg));
                }
            }
        }
    }

    /// Run the live MCP server over process stdin/stdout.
    pub fn serve_stdio(&mut self) -> Result<(), crate::error::Failure> {
        let stdin = std::io::stdin();
        let stdout = std::io::stdout();
        let mut reader = stdin.lock();
        let mut writer = stdout.lock();
        self.serve_io(&mut reader, &mut writer)
    }

    fn dispatch_tools_call(
        &mut self,
        params: Option<&serde_json::Value>,
    ) -> Result<serde_json::Value, (i64, crate::error::Failure)> {
        let Some(params_obj) = params.and_then(serde_json::Value::as_object) else {
            return Err((
                JSONRPC_INVALID_PARAMS,
                crate::error::Failure::new(
                    E_MCP_INVALID_PARAMS,
                    "`tools/call` params must be a JSON object",
                ),
            ));
        };
        for key in params_obj.keys() {
            if !matches!(key.as_str(), "name" | "arguments") {
                return Err((
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        format!("unexpected `tools/call` params key `{key}`"),
                    ),
                ));
            }
        }
        let Some(tool_name) = params_obj.get("name").and_then(serde_json::Value::as_str) else {
            return Err((
                JSONRPC_INVALID_PARAMS,
                crate::error::Failure::new(
                    E_MCP_INVALID_PARAMS,
                    "`tools/call` params missing string `name`",
                ),
            ));
        };
        let Some(tool) = McpEvalTool::parse(tool_name) else {
            return Err((
                JSONRPC_METHOD_NOT_FOUND,
                crate::error::Failure::new(
                    E_MCP_UNKNOWN_TOOL,
                    format!("unknown noble-eval-mcp tool `{tool_name}`"),
                ),
            ));
        };

        let empty_args = serde_json::Map::new();
        let args = match params_obj.get("arguments") {
            None => &empty_args,
            Some(v) => v.as_object().ok_or_else(|| {
                (
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        "`tools/call` `arguments` must be a JSON object",
                    ),
                )
            })?,
        };

        match tool {
            McpEvalTool::AdmitRun => self.handle_admit_run(args),
            McpEvalTool::Inspect => self.handle_inspect(args),
            McpEvalTool::Stats => self.handle_stats(args),
            McpEvalTool::Revoke => self.handle_revoke(args),
        }
    }

    fn handle_admit_run(
        &mut self,
        args: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<serde_json::Value, (i64, crate::error::Failure)> {
        for key in args.keys() {
            if matches!(
                key.as_str(),
                "expected_statements" | "symbol_bindings" | "trusted_publisher"
            ) {
                return Err((
                    JSONRPC_ADMISSION_DENIED,
                    crate::error::Failure::new(
                        E_MCP_POLICY_FROM_CALLER_FORBIDDEN,
                        format!(
                            "`{key}` is server-owned admission policy; tool callers cannot supply it"
                        ),
                    ),
                ));
            }
            if !matches!(
                key.as_str(),
                "npkg_hex" | "symbol" | "auth" | "cap_grant" | "input_hex" | "input_utf8"
            ) {
                return Err((
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        format!("unexpected `noble_eval_admit_digest` argument `{key}`"),
                    ),
                ));
            }
        }

        let npkg_hex = args
            .get("npkg_hex")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                (
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        "`npkg_hex` hex string is required",
                    ),
                )
            })?;
        let npkg_bytes = decode_hex_strict(npkg_hex, "npkg_hex")
            .map_err(|e| (JSONRPC_INVALID_PARAMS, e))?;

        let symbol = args
            .get("symbol")
            .and_then(serde_json::Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                (
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        "`symbol` non-empty string is required",
                    ),
                )
            })?;

        let auth_val = args.get("auth").ok_or_else(|| {
            (
                JSONRPC_ADMISSION_DENIED,
                crate::error::Failure::new(
                    E_EVAL_LMS_INVALID,
                    "`auth` with the publisher signature is required",
                ),
            )
        })?;
        let parsed_auth = parse_auth_policy_json(auth_val, &self.policy.trusted_publisher)
            .map_err(|e| (JSONRPC_ADMISSION_DENIED, e))?;

        let cap_grant_val = args.get("cap_grant").ok_or_else(|| {
            (
                JSONRPC_INVALID_PARAMS,
                crate::error::Failure::new(
                    E_EVAL_INVALID_CONFIG,
                    "`cap_grant` object is required",
                ),
            )
        })?;
        let grant = parse_cap_grant_json(cap_grant_val).map_err(|e| {
            let code = if e.code() == E_EVAL_DEV_KEY_FORBIDDEN {
                JSONRPC_ADMISSION_DENIED
            } else {
                JSONRPC_INVALID_PARAMS
            };
            (code, e)
        })?;

        let input_bytes = parse_input_payload(args).map_err(|e| (JSONRPC_INVALID_PARAMS, e))?;

        let npkg_blake3 = *blake3::hash(&npkg_bytes).as_bytes();
        let v3_auth = parsed_auth.as_v3_auth();
        let auth_blake3 = compute_auth_blake3(&v3_auth);

        let receipt = self
            .pool
            .eval_for_npkg(
                npkg_blake3,
                &npkg_bytes,
                &self.checkpoint,
                self.policy.admission(),
                &v3_auth,
                symbol,
                &input_bytes,
                &grant,
            )
            .map_err(|e| (JSONRPC_ADMISSION_DENIED, e))?;

        if receipt.cache_hit {
            self.warm_hits = self.warm_hits.saturating_add(1);
        } else {
            self.cold_admissions = self.cold_admissions.saturating_add(1);
        }

        let EvalReceipt {
            npkg_blake3: receipt_npkg_b3,
            stmt_blake3,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            symbol: receipt_symbol,
            isa,
            cache_hit,
            cold_replay_us,
            warm_exec_us,
            total_us,
            kernel_steps_used,
            eval_steps_used,
            output_hex,
            output_bytes,
            code_executed,
            admitted,
            independent_kernel_verified,
        } = receipt;

        let report = McpAdmitRunReport {
            npkg_blake3: receipt_npkg_b3,
            stmt_blake3,
            auth_blake3: noble_verify_core::encode_hex(&auth_blake3),
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            symbol: receipt_symbol,
            isa,
            cache_hit,
            cold_replay_us,
            warm_exec_us,
            warm_total_us: total_us,
            total_us,
            kernel_steps_used,
            eval_steps_used,
            output_hex,
            output_bytes,
            code_executed,
            admitted,
            is_independent_kernel_verified: independent_kernel_verified,
            independent_kernel_verified,
        };
        wrap_mcp_tool_result(&report)
    }

    fn handle_inspect(
        &mut self,
        args: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<serde_json::Value, (i64, crate::error::Failure)> {
        for key in args.keys() {
            if key != "npkg_hex" {
                return Err((
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        format!("unexpected `noble_eval_inspect` argument `{key}`"),
                    ),
                ));
            }
        }
        let npkg_hex = args
            .get("npkg_hex")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                (
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        "`npkg_hex` hex string is required",
                    ),
                )
            })?;
        let npkg_bytes = decode_hex_strict(npkg_hex, "npkg_hex")
            .map_err(|e| (JSONRPC_INVALID_PARAMS, e))?;

        reject_legacy_v1_v2_container(&npkg_bytes).map_err(|e| {
            (
                JSONRPC_ADMISSION_DENIED,
                crate::error::Failure::new(e.code, e.message),
            )
        })?;
        let view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
            (
                JSONRPC_ADMISSION_DENIED,
                crate::error::Failure::new(e.code, e.message),
            )
        })?;

        let mut symbols = Vec::with_capacity(view.symbols().len());
        for (sym, proof_entry) in view.symbols().iter().zip(view.proof_entries().iter()) {
            symbols.push(McpInspectedSymbol {
                name: sym.name().to_string(),
                isa: proof_entry.isa_profile().as_str().to_string(),
                exec_offset: sym.exec_offset(),
                size_bytes: sym.size_bytes(),
                stack_bound_bytes: sym.stack_bound_bytes(),
                target_root: proof_entry.target_root().to_string(),
                nld1_blake3: noble_verify_core::encode_hex(proof_entry.nld1_blake3()),
            });
        }

        let first_isa = view
            .proof_entries()
            .first()
            .map(|p| p.isa_profile())
            .unwrap_or(NpkgCoreIsaProfile::X86_64Baseline);
        let wx_check = inspect_elf_payload_wx(view.payload_slice(), view.is_fat_multi_isa(), first_isa);
        let (elf_wx_clean, elf_wx_violation) = match wx_check {
            Ok(()) => (true, None),
            Err(err) => (false, Some(format!("{err}"))),
        };

        let layout_str = match view.layout() {
            NpkgFatLayoutMode::SingleIsa => "single_isa",
            NpkgFatLayoutMode::FatMultiIsa => "fat_multi_isa",
        };
        let elf_kind_str = match view.elf_kind() {
            NpkgElfKind::Dyn => "et_dyn",
            NpkgElfKind::Exec => "et_exec",
        };

        let report = McpInspectReport {
            admitted: false,
            is_independent_kernel_verified: false,
            npkg_blake3: blake3::hash(&npkg_bytes).to_hex().to_string(),
            header_blake3: noble_verify_core::encode_hex(view.header_blake3()),
            spec_id: noble_verify_core::encode_hex(view.spec_id()),
            contract_id: noble_verify_core::encode_hex(view.contract_id()),
            abi_id: noble_verify_core::encode_hex(view.abi_id()),
            artifact_blake3: noble_verify_core::encode_hex(view.artifact_blake3()),
            exec_text_blake3: noble_verify_core::encode_hex(view.exec_text_blake3()),
            proof_table_blake3: noble_verify_core::encode_hex(view.proof_table_blake3()),
            version: view.version(),
            layout: layout_str.to_string(),
            elf_kind: elf_kind_str.to_string(),
            total_file_len: view.total_file_len(),
            exec_text_len: view.exec_text_len(),
            payload_len: view.payload_len(),
            proof_table_entries: view.proof_entries().len(),
            elf_wx_clean,
            elf_wx_violation,
            symbols,
        };
        wrap_mcp_tool_result(&report)
    }

    fn handle_stats(
        &mut self,
        args: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<serde_json::Value, (i64, crate::error::Failure)> {
        if !args.is_empty() {
            return Err((
                JSONRPC_INVALID_PARAMS,
                crate::error::Failure::new(
                    E_MCP_INVALID_PARAMS,
                    "`noble_eval_stats` accepts no arguments",
                ),
            ));
        }
        let report = self.stats();
        wrap_mcp_tool_result(&report)
    }

    fn handle_revoke(
        &mut self,
        args: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<serde_json::Value, (i64, crate::error::Failure)> {
        for key in args.keys() {
            if key != "npkg_blake3" {
                return Err((
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        format!("unexpected `noble_eval_revoke` argument `{key}`"),
                    ),
                ));
            }
        }
        let hash_hex = args
            .get("npkg_blake3")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                (
                    JSONRPC_INVALID_PARAMS,
                    crate::error::Failure::new(
                        E_MCP_INVALID_PARAMS,
                        "`npkg_blake3` 64-char lowercase hex string is required",
                    ),
                )
            })?;
        let digest = decode_hex32_lowercase(hash_hex, "npkg_blake3")
            .map_err(|e| (JSONRPC_INVALID_PARAMS, e))?;

        let (revoked, evicted_handles) = self.pool.revoke(&digest);
        if revoked {
            self.revocations = self.revocations.saturating_add(1);
        }
        let report = McpRevokeReport {
            npkg_blake3: hash_hex.to_string(),
            revoked,
            evicted_handles,
            active_handle_count: self.pool.active_handle_count(),
        };
        wrap_mcp_tool_result(&report)
    }
}

fn wrap_mcp_tool_result<T: serde::Serialize>(
    report: &T,
) -> Result<serde_json::Value, (i64, crate::error::Failure)> {
    let structured = serde_json::to_value(report).map_err(|e| {
        (
            JSONRPC_INVALID_REQUEST,
            crate::error::Failure::new(crate::error::E_PROTOCOL, format!("serialize report: {e}")),
        )
    })?;
    let text = serde_json::to_string(&structured).map_err(|e| {
        (
            JSONRPC_INVALID_REQUEST,
            crate::error::Failure::new(crate::error::E_PROTOCOL, format!("stringify report: {e}")),
        )
    })?;
    Ok(serde_json::json!({
        "content": [
            {
                "type": "text",
                "text": text
            }
        ],
        "structuredContent": structured,
        "isError": false
    }))
}

fn serialize_jsonrpc_result(id: serde_json::Value, result: serde_json::Value) -> Vec<u8> {
    let envelope = serde_json::json!({
        "jsonrpc": "2.0",
        "id": id,
        "result": result,
    });
    serde_json::to_vec(&envelope).unwrap_or_else(|_| {
        br#"{"jsonrpc":"2.0","id":null,"error":{"code":-32603,"message":"internal encode error"}}"#
            .to_vec()
    })
}

fn serialize_jsonrpc_error(
    id: serde_json::Value,
    code: i64,
    error_code: &str,
    message: &str,
) -> Vec<u8> {
    let envelope = serde_json::json!({
        "jsonrpc": "2.0",
        "id": id,
        "error": {
            "code": code,
            "message": message,
            "data": {
                "error_code": error_code,
                "admitted": false
            }
        }
    });
    serde_json::to_vec(&envelope).unwrap_or_else(|_| {
        br#"{"jsonrpc":"2.0","id":null,"error":{"code":-32603,"message":"internal error encode"}}"#
            .to_vec()
    })
}

fn map_strict_json_error(err: StrictJsonCoreError) -> (i64, &'static str) {
    match err {
        StrictJsonCoreError::DuplicateKey => (JSONRPC_INVALID_REQUEST, E_MCP_DUPLICATE_JSON_KEY),
        StrictJsonCoreError::DepthExceeded | StrictJsonCoreError::KeyCapacityExceeded => {
            (JSONRPC_INVALID_REQUEST, E_MCP_STRICT_JSON)
        }
        StrictJsonCoreError::UnexpectedEof
        | StrictJsonCoreError::TrailingGarbage
        | StrictJsonCoreError::LeadingZeroNumber
        | StrictJsonCoreError::FloatForbidden
        | StrictJsonCoreError::InvalidEscape
        | StrictJsonCoreError::UnescapedControlChar
        | StrictJsonCoreError::InvalidUtf8
        | StrictJsonCoreError::InvalidLiteral
        | StrictJsonCoreError::UnexpectedByte
        | StrictJsonCoreError::NegativeInteger
        | StrictJsonCoreError::IntegerOverflow
        | StrictJsonCoreError::EmptyNumber
        | StrictJsonCoreError::InvalidHexDigit
        | StrictJsonCoreError::InvalidSurrogate => (JSONRPC_PARSE_ERROR, E_MCP_PARSE_ERROR),
    }
}

fn build_tools_list_result() -> serde_json::Value {
    serde_json::json!({
        "tools": [
            {
                "name": McpEvalTool::AdmitRun.as_str(),
                "description": "Admit a proof-carrying .npkg v3 bundle via unconditional NoStdLeanKernel CIC replay against the server-owned statements, code bindings and trusted publisher key, then return a BLAKE3 digest of the verified symbol code and input. The symbol is never executed (code_executed: false).",
                "inputSchema": {
                    "type": "object",
                    "required": ["npkg_hex", "symbol", "auth", "cap_grant"],
                    "additionalProperties": false,
                    "properties": {
                        "npkg_hex": { "type": "string" },
                        "symbol": { "type": "string" },
                        "auth": { "type": "object" },
                        "cap_grant": { "type": "object" },
                        "input_hex": { "type": "string" },
                        "input_utf8": { "type": "string" }
                    }
                }
            },
            {
                "name": McpEvalTool::Inspect.as_str(),
                "description": "Inspect .npkg v3 header, ISA, symbols, NPTB proof table, and ELF W^X without executing (admitted: false).",
                "inputSchema": {
                    "type": "object",
                    "required": ["npkg_hex"],
                    "additionalProperties": false,
                    "properties": {
                        "npkg_hex": { "type": "string" }
                    }
                }
            },
            {
                "name": McpEvalTool::Stats.as_str(),
                "description": "Return bounded LRU cache occupancy, active handle count, cold/warm counters, revocations, and rejected attack counters.",
                "inputSchema": {
                    "type": "object",
                    "additionalProperties": false,
                    "properties": {}
                }
            },
            {
                "name": McpEvalTool::Revoke.as_str(),
                "description": "Explicitly evict/revoke a cached handle by npkg_blake3 so subsequent calls must cold-replay.",
                "inputSchema": {
                    "type": "object",
                    "required": ["npkg_blake3"],
                    "additionalProperties": false,
                    "properties": {
                        "npkg_blake3": { "type": "string" }
                    }
                }
            }
        ]
    })
}

fn parse_input_payload(
    args: &serde_json::Map<String, serde_json::Value>,
) -> Result<Vec<u8>, crate::error::Failure> {
    match (args.get("input_hex"), args.get("input_utf8")) {
        (Some(_), Some(_)) => Err(crate::error::Failure::new(
            E_MCP_INVALID_PARAMS,
            "provide at most one of `input_hex` or `input_utf8`",
        )),
        (Some(v), None) => {
            let hex = v.as_str().ok_or_else(|| {
                crate::error::Failure::new(E_MCP_INVALID_PARAMS, "`input_hex` must be a string")
            })?;
            decode_hex_strict(hex, "input_hex")
        }
        (None, Some(v)) => {
            let s = v.as_str().ok_or_else(|| {
                crate::error::Failure::new(E_MCP_INVALID_PARAMS, "`input_utf8` must be a string")
            })?;
            Ok(s.as_bytes().to_vec())
        }
        (None, None) => Ok(Vec::new()),
    }
}

fn parse_cap_grant_json(val: &serde_json::Value) -> Result<EvalCapGrant, crate::error::Failure> {
    let obj = val.as_object().ok_or_else(|| {
        crate::error::Failure::new(E_EVAL_INVALID_CONFIG, "`cap_grant` must be a JSON object")
    })?;
    for key in obj.keys() {
        if !matches!(
            key.as_str(),
            "max_input_bytes" | "max_output_bytes" | "max_steps" | "allowed_isa" | "reject_dev_keys"
        ) {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("unexpected `cap_grant` key `{key}`"),
            ));
        }
    }
    if let Some(flag) = obj.get("reject_dev_keys") {
        if flag.as_bool() != Some(true) {
            return Err(crate::error::Failure::new(
                E_EVAL_DEV_KEY_FORBIDDEN,
                "MCP callers cannot disable `reject_dev_keys`",
            ));
        }
    }
    let max_input_u64 = obj
        .get("max_input_bytes")
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "`cap_grant.max_input_bytes` u64 is required",
            )
        })?;
    let max_output_u64 = obj
        .get("max_output_bytes")
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "`cap_grant.max_output_bytes` u64 is required",
            )
        })?;
    let max_steps = obj
        .get("max_steps")
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_INVALID_CONFIG, "`cap_grant.max_steps` u64 is required")
        })?;
    let allowed_isa_arr = obj
        .get("allowed_isa")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "`cap_grant.allowed_isa` array is required",
            )
        })?;
    if allowed_isa_arr.is_empty() || allowed_isa_arr.len() > 16 {
        return Err(crate::error::Failure::new(
            E_EVAL_INVALID_CONFIG,
            "`cap_grant.allowed_isa` must contain 1..=16 ISA profiles",
        ));
    }
    let mut allowed_isa = Vec::with_capacity(allowed_isa_arr.len());
    for entry in allowed_isa_arr {
        let s = entry.as_str().ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "`cap_grant.allowed_isa` entries must be strings",
            )
        })?;
        let isa = NpkgCoreIsaProfile::parse_strict(s).ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_ISA_FORBIDDEN,
                format!("unknown ISA profile `{s}` in `cap_grant.allowed_isa`"),
            )
        })?;
        if !allowed_isa.contains(&isa) {
            allowed_isa.push(isa);
        }
    }
    let max_input_bytes = usize::try_from(max_input_u64).map_err(|_| {
        crate::error::Failure::new(E_EVAL_INVALID_CONFIG, "max_input_bytes exceeds usize")
    })?;
    let max_output_bytes = usize::try_from(max_output_u64).map_err(|_| {
        crate::error::Failure::new(E_EVAL_INVALID_CONFIG, "max_output_bytes exceeds usize")
    })?;
    let grant = EvalCapGrant::strict(max_input_bytes, max_output_bytes, max_steps, allowed_isa);
    grant.validate()?;
    Ok(grant)
}

/// Parse the caller's `auth` object: `{"mode": "lms" | "embedded_lms" | "hss", "signature_hex"}`.
/// The public key always comes from the server's [`McpTrustedPublisher`]; keyless mode cannot
/// authenticate caller-submitted code and is refused (audit findings H1/H2).
fn parse_auth_policy_json(
    val: &serde_json::Value,
    publisher: &McpTrustedPublisher,
) -> Result<ParsedAuthPolicy, crate::error::Failure> {
    let obj = val.as_object().ok_or_else(|| {
        crate::error::Failure::new(E_EVAL_LMS_INVALID, "`auth` must be a JSON object")
    })?;
    if obj.contains_key("pubkey_hex") {
        return Err(crate::error::Failure::new(
            E_MCP_POLICY_FROM_CALLER_FORBIDDEN,
            "`auth.pubkey_hex` is server-owned (trusted_publisher); callers send only the signature",
        ));
    }
    let mode = obj
        .get("mode")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_LMS_INVALID,
                "`auth.mode` string is required (`lms`, `embedded_lms`, or `hss`)",
            )
        })?;
    if mode == "proof_replay_pins" {
        return Err(crate::error::Failure::new(
            E_NPKG_V3_UNAUTHENTICATED,
            "keyless `proof_replay_pins` cannot authenticate caller-submitted code; sign the package with the server's trusted publisher key",
        ));
    }
    for key in obj.keys() {
        if !matches!(key.as_str(), "mode" | "signature_hex") {
            return Err(crate::error::Failure::new(
                E_EVAL_LMS_INVALID,
                format!("unexpected key `{key}` in `auth`"),
            ));
        }
    }
    let sig_hex = obj
        .get("signature_hex")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_LMS_INVALID, "`auth.signature_hex` is required")
        })?;
    match (mode, publisher) {
        ("lms" | "embedded_lms", McpTrustedPublisher::Lms(pubkey)) => {
            let signature = CoreLmsSig::from_hex(sig_hex)
                .map_err(|e| crate::error::Failure::new(E_EVAL_LMS_INVALID, format!("{e}")))?;
            let pubkey = pubkey.clone();
            if mode == "lms" {
                Ok(ParsedAuthPolicy::PinnedLms { pubkey, signature })
            } else {
                Ok(ParsedAuthPolicy::PinnedEmbeddedLms { pubkey, signature })
            }
        }
        ("hss", McpTrustedPublisher::Hss(pubkey)) => {
            let sig_bytes = decode_hex_strict(sig_hex, "auth.signature_hex")
                .map_err(|e| crate::error::Failure::new(E_EVAL_LMS_INVALID, e.message()))?;
            let signature = CoreHssSig::from_bytes(&sig_bytes)
                .map_err(|e| crate::error::Failure::new(E_EVAL_LMS_INVALID, format!("{e}")))?;
            Ok(ParsedAuthPolicy::PinnedHss {
                pubkey: pubkey.clone(),
                signature,
            })
        }
        (other, _) => Err(crate::error::Failure::new(
            E_EVAL_LMS_INVALID,
            format!("`auth.mode` `{other}` does not match the server's trusted publisher key type"),
        )),
    }
}

/// Parse operator `symbol_bindings`:
/// `[{"isa","symbol","code_def","code_layout":"flat_u8"|"chunked_list_u8","meaning_closure_blake3"}]`.
fn parse_symbol_bindings_json(
    val: &serde_json::Value,
) -> Result<BTreeMap<(String, String), DeltaCodeBinding>, crate::error::Failure> {
    let items = val.as_array().filter(|a| !a.is_empty() && a.len() <= MAX_MCP_EXPECTED_STATEMENTS).ok_or_else(|| {
        crate::error::Failure::new(
            E_EVAL_UNBOUND_STATEMENT,
            format!("`symbol_bindings` must be an array of 1..={MAX_MCP_EXPECTED_STATEMENTS} entries"),
        )
    })?;
    let mut map = BTreeMap::new();
    for item in items {
        let obj = item.as_object().ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "each `symbol_bindings` entry must be a JSON object",
            )
        })?;
        ensure_exact_keys(
            obj,
            "symbol_binding",
            &["isa", "symbol", "code_def", "code_layout", "meaning_closure_blake3"],
        )?;
        let field = |name: &str| {
            obj.get(name)
                .and_then(serde_json::Value::as_str)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| {
                    crate::error::Failure::new(
                        E_EVAL_UNBOUND_STATEMENT,
                        format!("symbol binding missing non-empty string `{name}`"),
                    )
                })
        };
        let isa_raw = field("isa")?;
        let isa = NpkgCoreIsaProfile::parse_strict(isa_raw).ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                format!("invalid ISA `{isa_raw}` in symbol_bindings"),
            )
        })?;
        let symbol = field("symbol")?;
        let code_layout = match field("code_layout")? {
            "flat_u8" => noble_verify_core::option_b_dag::ByteListLayout::FlatU8,
            "chunked_list_u8" => noble_verify_core::option_b_dag::ByteListLayout::ChunkedListU8,
            other => {
                return Err(crate::error::Failure::new(
                    E_EVAL_UNBOUND_STATEMENT,
                    format!("unknown code_layout `{other}` (expected `flat_u8` or `chunked_list_u8`)"),
                ))
            }
        };
        let binding = DeltaCodeBinding {
            code_def: field("code_def")?.to_string(),
            code_layout,
            meaning_closure_blake3: decode_hex32_lowercase(
                field("meaning_closure_blake3")?,
                "meaning_closure_blake3",
            )?,
        };
        let key = (isa.as_str().to_string(), symbol.to_string());
        if map.insert(key, binding).is_some() {
            return Err(crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                format!("duplicate symbol_bindings entry for (`{}`, `{symbol}`)", isa.as_str()),
            ));
        }
    }
    Ok(map)
}

fn parse_expected_statements_json(
    val: &serde_json::Value,
) -> Result<BTreeMap<(String, String), OptionBNoStdExprAst>, crate::error::Failure> {
    let items: Vec<&serde_json::Value> = match val {
        serde_json::Value::Array(arr) => arr.iter().collect(),
        serde_json::Value::Object(_) => vec![val],
        _ => {
            return Err(crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "`expected_statements` must be a non-empty array or single binding object (null/unbound is forbidden)",
            ));
        }
    };
    if items.is_empty() || items.len() > MAX_MCP_EXPECTED_STATEMENTS {
        return Err(crate::error::Failure::new(
            E_EVAL_UNBOUND_STATEMENT,
            format!(
                "`expected_statements` count {} must be in 1..={MAX_MCP_EXPECTED_STATEMENTS}",
                items.len()
            ),
        ));
    }
    let mut map = BTreeMap::new();
    for item in items {
        let obj = item.as_object().ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "each `expected_statements` entry must be a JSON object",
            )
        })?;
        ensure_exact_keys(obj, "expected_statement_binding", &["isa", "symbol", "ast"])?;
        let isa_raw = obj
            .get("isa")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                crate::error::Failure::new(
                    E_EVAL_UNBOUND_STATEMENT,
                    "expected statement entry missing string `isa`",
                )
            })?;
        let isa = NpkgCoreIsaProfile::parse_strict(isa_raw).ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                format!("invalid ISA `{isa_raw}` in expected_statements"),
            )
        })?;
        let symbol = obj
            .get("symbol")
            .and_then(serde_json::Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                crate::error::Failure::new(
                    E_EVAL_UNBOUND_STATEMENT,
                    "expected statement entry missing non-empty string `symbol`",
                )
            })?;
        let ast_val = obj.get("ast").ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "expected statement entry missing `ast`",
            )
        })?;
        let ast = parse_expr_ast_json(ast_val, 0)?;
        let key = (isa.as_str().to_string(), symbol.to_string());
        if map.insert(key, ast).is_some() {
            return Err(crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                format!("duplicate expected_statements entry for (`{}`, `{symbol}`)", isa.as_str()),
            ));
        }
    }
    Ok(map)
}

fn ensure_exact_keys(
    obj: &serde_json::Map<String, serde_json::Value>,
    kind: &str,
    expected: &[&str],
) -> Result<(), crate::error::Failure> {
    if obj.len() != expected.len() || !obj.keys().all(|k| expected.contains(&k.as_str())) {
        return Err(crate::error::Failure::new(
            E_EVAL_UNBOUND_STATEMENT,
            format!("`{kind}` has unexpected or missing JSON keys"),
        ));
    }
    Ok(())
}

/// Strictly parse a consumer-owned [`OptionBNoStdExprAst`] JSON node with bounded depth.
pub fn parse_expr_ast_json(
    val: &serde_json::Value,
    depth: usize,
) -> Result<OptionBNoStdExprAst, crate::error::Failure> {
    if depth > STRICT_JSON_MAX_DEPTH {
        return Err(crate::error::Failure::new(
            E_EVAL_UNBOUND_STATEMENT,
            "expected statement AST nesting exceeded STRICT_JSON_MAX_DEPTH",
        ));
    }
    let obj = val.as_object().ok_or_else(|| {
        crate::error::Failure::new(
            E_EVAL_UNBOUND_STATEMENT,
            "expected statement AST node must be JSON object",
        )
    })?;
    let kind = obj
        .get("kind")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "expected statement AST node missing string `kind`",
            )
        })?;
    match kind {
        "bvar" => {
            ensure_exact_keys(obj, "bvar", &["kind", "idx"])?;
            let idx = obj.get("idx").and_then(serde_json::Value::as_u64).ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "bvar missing u64 idx")
            })?;
            Ok(OptionBNoStdExprAst::BVar(idx))
        }
        "sort" => {
            ensure_exact_keys(obj, "sort", &["kind", "level"])?;
            let lvl = obj.get("level").and_then(serde_json::Value::as_u64).ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "sort missing u64 level")
            })?;
            Ok(OptionBNoStdExprAst::Sort(lvl))
        }
        "const" => {
            ensure_exact_keys(obj, "const", &["kind", "name"])?;
            let name = obj
                .get("name")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "const missing name")
                })?;
            Ok(OptionBNoStdExprAst::Const(name.to_string()))
        }
        "nat" => {
            let key = if obj.contains_key("value") {
                ensure_exact_keys(obj, "nat", &["kind", "value"])?;
                "value"
            } else {
                ensure_exact_keys(obj, "nat", &["kind", "name"])?;
                "name"
            };
            let s = obj.get(key).and_then(serde_json::Value::as_str).ok_or_else(|| {
                crate::error::Failure::new(
                    E_EVAL_UNBOUND_STATEMENT,
                    "nat missing decimal string value",
                )
            })?;
            if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                return Err(crate::error::Failure::new(
                    E_EVAL_UNBOUND_STATEMENT,
                    "nat value must be non-empty ASCII decimal digits",
                ));
            }
            Ok(OptionBNoStdExprAst::NatVal(s.to_string()))
        }
        "str" => {
            let key = if obj.contains_key("value") {
                ensure_exact_keys(obj, "str", &["kind", "value"])?;
                "value"
            } else {
                ensure_exact_keys(obj, "str", &["kind", "name"])?;
                "name"
            };
            let s = obj.get(key).and_then(serde_json::Value::as_str).ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "str missing string value")
            })?;
            Ok(OptionBNoStdExprAst::StrVal(s.to_string()))
        }
        "app" => {
            ensure_exact_keys(obj, "app", &["kind", "fn", "arg"])?;
            let f = obj.get("fn").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "app missing fn")
            })?;
            let a = obj.get("arg").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "app missing arg")
            })?;
            Ok(OptionBNoStdExprAst::App(
                Box::new(parse_expr_ast_json(f, depth.saturating_add(1))?),
                Box::new(parse_expr_ast_json(a, depth.saturating_add(1))?),
            ))
        }
        "forall" => {
            ensure_exact_keys(obj, "forall", &["kind", "ty", "body"])?;
            let ty = obj.get("ty").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "forall missing ty")
            })?;
            let body = obj.get("body").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "forall missing body")
            })?;
            Ok(OptionBNoStdExprAst::ForallE {
                ty: Box::new(parse_expr_ast_json(ty, depth.saturating_add(1))?),
                body: Box::new(parse_expr_ast_json(body, depth.saturating_add(1))?),
            })
        }
        "lam" => {
            ensure_exact_keys(obj, "lam", &["kind", "ty", "body"])?;
            let ty = obj.get("ty").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "lam missing ty")
            })?;
            let body = obj.get("body").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "lam missing body")
            })?;
            Ok(OptionBNoStdExprAst::Lam {
                ty: Box::new(parse_expr_ast_json(ty, depth.saturating_add(1))?),
                body: Box::new(parse_expr_ast_json(body, depth.saturating_add(1))?),
            })
        }
        "let" => {
            ensure_exact_keys(obj, "let", &["kind", "ty", "val", "body"])?;
            let ty = obj.get("ty").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "let missing ty")
            })?;
            let val_node = obj.get("val").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "let missing val")
            })?;
            let body = obj.get("body").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "let missing body")
            })?;
            Ok(OptionBNoStdExprAst::LetE {
                ty: Box::new(parse_expr_ast_json(ty, depth.saturating_add(1))?),
                val: Box::new(parse_expr_ast_json(val_node, depth.saturating_add(1))?),
                body: Box::new(parse_expr_ast_json(body, depth.saturating_add(1))?),
            })
        }
        "proj" => {
            ensure_exact_keys(obj, "proj", &["kind", "type_name", "idx", "struct_expr"])?;
            let type_name = obj
                .get("type_name")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    crate::error::Failure::new(
                        E_EVAL_UNBOUND_STATEMENT,
                        "proj missing string type_name",
                    )
                })?
                .to_string();
            let idx = obj.get("idx").and_then(serde_json::Value::as_u64).ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "proj missing u64 idx")
            })?;
            let struct_expr = obj.get("struct_expr").ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_UNBOUND_STATEMENT, "proj missing struct_expr")
            })?;
            Ok(OptionBNoStdExprAst::Proj {
                type_name,
                idx,
                struct_expr: Box::new(parse_expr_ast_json(struct_expr, depth.saturating_add(1))?),
            })
        }
        other => Err(crate::error::Failure::new(
            E_EVAL_UNBOUND_STATEMENT,
            format!("unsupported expected statement AST kind `{other}`"),
        )),
    }
}

fn level_ast_to_json(
    lvl: &noble_verify_core::option_b_dag::OptionBNoStdLevelAst,
) -> serde_json::Value {
    use noble_verify_core::option_b_dag::OptionBNoStdLevelAst;
    match lvl {
        OptionBNoStdLevelAst::Zero => serde_json::json!({ "kind": "zero" }),
        OptionBNoStdLevelAst::Succ(inner) => {
            serde_json::json!({ "kind": "succ", "inner": level_ast_to_json(inner) })
        }
        OptionBNoStdLevelAst::Max(a, b) => {
            serde_json::json!({ "kind": "max", "lhs": level_ast_to_json(a), "rhs": level_ast_to_json(b) })
        }
        OptionBNoStdLevelAst::IMax(a, b) => {
            serde_json::json!({ "kind": "imax", "lhs": level_ast_to_json(a), "rhs": level_ast_to_json(b) })
        }
        OptionBNoStdLevelAst::Param(name) => serde_json::json!({ "kind": "param", "name": name }),
    }
}

/// Render an [`OptionBNoStdExprAst`] in the JSON form [`parse_expr_ast_json`] accepts, so an
/// operator can write `--policy-json` statements from a trusted statement builder.
pub fn expr_ast_to_json(ast: &OptionBNoStdExprAst) -> serde_json::Value {
    match ast {
        OptionBNoStdExprAst::BVar(idx) => serde_json::json!({ "kind": "bvar", "idx": idx }),
        OptionBNoStdExprAst::Sort(level) => serde_json::json!({ "kind": "sort", "level": level }),
        OptionBNoStdExprAst::Const(name) => serde_json::json!({ "kind": "const", "name": name }),
        OptionBNoStdExprAst::ConstLevels(name, levels) => serde_json::json!({
            "kind": "const_levels",
            "name": name,
            "levels": levels.iter().map(level_ast_to_json).collect::<Vec<_>>(),
        }),
        OptionBNoStdExprAst::App(f, a) => serde_json::json!({
            "kind": "app",
            "fn": expr_ast_to_json(f),
            "arg": expr_ast_to_json(a),
        }),
        OptionBNoStdExprAst::Lam { ty, body } => serde_json::json!({
            "kind": "lam",
            "ty": expr_ast_to_json(ty),
            "body": expr_ast_to_json(body),
        }),
        OptionBNoStdExprAst::ForallE { ty, body } => serde_json::json!({
            "kind": "forall",
            "ty": expr_ast_to_json(ty),
            "body": expr_ast_to_json(body),
        }),
        OptionBNoStdExprAst::LetE { ty, val, body } => serde_json::json!({
            "kind": "let",
            "ty": expr_ast_to_json(ty),
            "val": expr_ast_to_json(val),
            "body": expr_ast_to_json(body),
        }),
        OptionBNoStdExprAst::Proj {
            type_name,
            idx,
            struct_expr,
        } => serde_json::json!({
            "kind": "proj",
            "type_name": type_name,
            "idx": idx,
            "struct_expr": expr_ast_to_json(struct_expr),
        }),
        OptionBNoStdExprAst::NatVal(value) => serde_json::json!({ "kind": "nat", "value": value }),
        OptionBNoStdExprAst::StrVal(value) => serde_json::json!({ "kind": "str", "value": value }),
    }
}

fn decode_hex_strict(hex: &str, label: &str) -> Result<Vec<u8>, crate::error::Failure> {
    if hex.len() % 2 != 0 {
        return Err(crate::error::Failure::new(
            E_MCP_INVALID_PARAMS,
            format!("`{label}` hex length must be even"),
        ));
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0], label)?;
        let lo = hex_nibble(pair[1], label)?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn decode_hex32_lowercase(hex: &str, label: &str) -> Result<[u8; 32], crate::error::Failure> {
    if hex.len() != 64 {
        return Err(crate::error::Failure::new(
            E_MCP_INVALID_PARAMS,
            format!("`{label}` must be exactly 64 lowercase hex chars"),
        ));
    }
    let mut out = [0u8; 32];
    let bytes = hex.as_bytes();
    for (idx, slot) in out.iter_mut().enumerate() {
        let hi = lower_hex_nibble(bytes[idx * 2], label)?;
        let lo = lower_hex_nibble(bytes[idx * 2 + 1], label)?;
        *slot = (hi << 4) | lo;
    }
    Ok(out)
}

fn hex_nibble(b: u8, label: &str) -> Result<u8, crate::error::Failure> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(crate::error::Failure::new(
            E_MCP_INVALID_PARAMS,
            format!("`{label}` contains non-hex byte 0x{b:02x}"),
        )),
    }
}

fn lower_hex_nibble(b: u8, label: &str) -> Result<u8, crate::error::Failure> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        _ => Err(crate::error::Failure::new(
            E_MCP_INVALID_PARAMS,
            format!("`{label}` must contain only lowercase hex digits"),
        )),
    }
}

fn target_isa_for_profile(profile: NpkgCoreIsaProfile) -> Option<TargetIsa> {
    match profile {
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl => Some(TargetIsa::X86_64),
        NpkgCoreIsaProfile::Aarch64Neon => Some(TargetIsa::Aarch64),
        NpkgCoreIsaProfile::Riscv64 => Some(TargetIsa::Riscv64),
        NpkgCoreIsaProfile::Wasm32 => None,
    }
}

fn inspect_single_elf_wx(
    payload: &[u8],
    isa_profile: NpkgCoreIsaProfile,
) -> Result<(), crate::error::Failure> {
    if !payload.starts_with(&ELF_MAGIC) {
        return Ok(());
    }
    let Some(target_isa) = target_isa_for_profile(isa_profile) else {
        return Err(crate::error::Failure::new(
            E_EVAL_ISA_FORBIDDEN,
            "ELF64 payload is invalid for non-ELF ISA profile",
        ));
    };
    let ehdr = parse_elf64_header_for_isa(payload, target_isa).map_err(|e| {
        crate::error::Failure::new(
            E_EVAL_PAYLOAD_TAMPERED,
            format!("invalid ELF64 payload header: {e:?}"),
        )
    })?;
    let phoff = usize::try_from(ehdr.e_phoff).map_err(|_| {
        crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "e_phoff exceeds usize")
    })?;
    let phent = usize::from(ELF64_PHENTSIZE);
    for idx in 0..usize::from(ehdr.e_phnum) {
        let base = idx
            .checked_mul(phent)
            .and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "phdr offset overflow")
            })?;
        let p_type = read_u32_le(payload, base).ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "phdr p_type truncated")
        })?;
        let p_flags = read_u32_le(payload, base.saturating_add(4)).ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "phdr p_flags truncated")
        })?;
        if p_type == PT_INTERP {
            return Err(crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("ELF64 phdr[{idx}] has forbidden PT_INTERP"),
            ));
        }
        if p_type == PT_TLS {
            return Err(crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("ELF64 phdr[{idx}] has forbidden PT_TLS"),
            ));
        }
        if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0 {
            return Err(crate::error::Failure::new(
                E_EVAL_WX_VIOLATION,
                format!("ELF64 PT_GNU_STACK[{idx}] has forbidden PF_X"),
            ));
        }
        if p_type == PT_LOAD && (p_flags & PF_W) != 0 && (p_flags & PF_X) != 0 {
            return Err(crate::error::Failure::new(
                E_EVAL_WX_VIOLATION,
                format!("ELF64 PT_LOAD[{idx}] has forbidden W+X flags 0x{p_flags:x}"),
            ));
        }
    }
    Ok(())
}

fn inspect_elf_payload_wx(
    payload: &[u8],
    is_fat_multi_isa: bool,
    single_isa: NpkgCoreIsaProfile,
) -> Result<(), crate::error::Failure> {
    if is_fat_multi_isa || payload.starts_with(&NFAT_MAGIC) {
        let nfat_hdr = parse_nfat_header(payload).map_err(|e| {
            crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("invalid NFAT header: {e:?}"),
            )
        })?;
        let slice_count = usize::try_from(nfat_hdr.slice_count).map_err(|_| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice_count overflow")
        })?;
        let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT payload len overflow")
        })?;
        let mut entries: Vec<NfatSliceEntry> = Vec::with_capacity(slice_count);
        let mut isas: Vec<NpkgCoreIsaProfile> = Vec::with_capacity(slice_count);
        for idx in 0..slice_count {
            let entry =
                parse_nfat_slice_record(payload, idx, nfat_hdr.slice_count).map_err(|e| {
                    crate::error::Failure::new(
                        E_EVAL_PAYLOAD_TAMPERED,
                        format!("invalid NFAT slice record[{idx}]: {e:?}"),
                    )
                })?;
            let slice_isa = NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id).ok_or_else(|| {
                crate::error::Failure::new(
                    E_EVAL_ISA_FORBIDDEN,
                    format!("NFAT slice record[{idx}] has unknown ISA wire_id {}", entry.isa_wire_id),
                )
            })?;
            entries.push(entry);
            isas.push(slice_isa);
        }
        let _ = verify_nfat_slice_table_and_zero_gaps(
            payload,
            nfat_hdr.dir_end,
            &entries,
            NFAT_SLICE_ALIGN_8,
            payload_len_u64,
        )
        .map_err(|e| {
            crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("NFAT slice table audit failed: {e:?}"),
            )
        })?;
        for (entry, slice_isa) in entries.iter().zip(isas.iter().copied()) {
            let start = usize::try_from(entry.offset).map_err(|_| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice offset overflow")
            })?;
            let len = usize::try_from(entry.len).map_err(|_| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice len overflow")
            })?;
            let end = start.checked_add(len).ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice end overflow")
            })?;
            let slice = payload.get(start..end).ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice out of bounds")
            })?;
            inspect_single_elf_wx(slice, slice_isa)?;
        }
        return Ok(());
    }
    inspect_single_elf_wx(payload, single_isa)
}

/// Read a single line up to `max_bytes` WITHOUT unbounded buffering.
/// Returns `Ok(None)` on clean EOF, `Ok(Some((line_bytes, exceeded_bytes)))` where `exceeded_bytes == 0`
/// means the line fit within `max_bytes` (with trailing `\n` and `\r` stripped), or `exceeded_bytes > 0`
/// when the line overflowed and the remainder up to `\n` (or EOF) was drained without allocation.
fn read_line_bounded_or_drain<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<Option<(Vec<u8>, usize)>, McpFrameReadError> {
    let mut buf = Vec::new();
    let mut total_seen: usize = 0;
    let mut overflowing = false;

    loop {
        let available = reader
            .fill_buf()
            .map_err(|e| McpFrameReadError::Io(format!("stdin read failed: {e}")))?;
        if available.is_empty() {
            if total_seen == 0 {
                return Ok(None);
            }
            break;
        }

        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
            let chunk = &available[..nl_pos];
            total_seen = total_seen.saturating_add(chunk.len());
            if !overflowing {
                if buf.len().saturating_add(chunk.len()) <= max_bytes {
                    buf.extend_from_slice(chunk);
                } else {
                    buf.clear();
                    overflowing = true;
                }
            }
            reader.consume(nl_pos.saturating_add(1));
            break;
        } else {
            let avail_len = available.len();
            total_seen = total_seen.saturating_add(avail_len);
            if !overflowing {
                if buf.len().saturating_add(avail_len) <= max_bytes {
                    buf.extend_from_slice(available);
                } else {
                    buf.clear();
                    overflowing = true;
                }
            }
            reader.consume(avail_len);
        }
    }

    if overflowing {
        return Ok(Some((Vec::new(), total_seen)));
    }
    if buf.last() == Some(&b'\r') {
        let _ = buf.pop();
    }
    Ok(Some((buf, 0)))
}

fn drain_exact_bytes<R: BufRead>(reader: &mut R, mut remaining: usize) -> Result<(), McpFrameReadError> {
    let mut scratch = [0u8; 8_192];
    while remaining > 0 {
        let step = remaining.min(scratch.len());
        let n = reader
            .read(&mut scratch[..step])
            .map_err(|e| McpFrameReadError::Io(format!("drain read failed: {e}")))?;
        if n == 0 {
            return Err(McpFrameReadError::InvalidFraming {
                format: McpFrameFormat::ContentLength,
                message: "unexpected EOF while draining oversized Content-Length body".to_string(),
                recoverable: false,
            });
        }
        remaining = remaining.saturating_sub(n);
    }
    Ok(())
}

fn is_lsp_header_line(line: &[u8]) -> bool {
    let Some(colon) = line.iter().position(|&b| b == b':') else {
        return false;
    };
    let name = &line[..colon];
    name.eq_ignore_ascii_case(b"content-length") || name.eq_ignore_ascii_case(b"content-type")
}

/// Read the next MCP JSON-RPC 2.0 frame, automatically detecting newline-delimited JSON vs
/// `Content-Length:` LSP-style framing while strictly enforcing `MAX_MCP_FRAME_BYTES`.
pub fn read_next_mcp_frame<R: BufRead>(
    reader: &mut R,
) -> Result<Option<(McpFrameFormat, Vec<u8>)>, McpFrameReadError> {
    loop {
        let Some((first_line, overflow_len)) =
            read_line_bounded_or_drain(reader, MAX_MCP_FRAME_BYTES)?
        else {
            return Ok(None);
        };
        if overflow_len > 0 {
            return Err(McpFrameReadError::FrameTooLarge {
                format: McpFrameFormat::NewlineDelimited,
                observed_bytes: overflow_len,
                recoverable: true,
            });
        }
        if first_line.iter().all(|b| b.is_ascii_whitespace()) {
            continue;
        }
        if !is_lsp_header_line(&first_line) {
            return Ok(Some((McpFrameFormat::NewlineDelimited, first_line)));
        }

        // LSP-style `Content-Length:` framing.
        let mut content_length: Option<usize> = None;
        let mut header_count: usize = 0;
        let mut current_line = first_line;
        loop {
            if current_line.is_empty() {
                break;
            }
            header_count = header_count.saturating_add(1);
            if header_count > MAX_MCP_HEADER_LINES {
                return Err(McpFrameReadError::InvalidFraming {
                    format: McpFrameFormat::ContentLength,
                    message: format!("exceeded MAX_MCP_HEADER_LINES ({MAX_MCP_HEADER_LINES})"),
                    recoverable: false,
                });
            }
            if current_line.len() > MAX_MCP_HEADER_LINE_BYTES {
                return Err(McpFrameReadError::InvalidFraming {
                    format: McpFrameFormat::ContentLength,
                    message: "MCP header line exceeded MAX_MCP_HEADER_LINE_BYTES".to_string(),
                    recoverable: false,
                });
            }
            let Some(colon) = current_line.iter().position(|&b| b == b':') else {
                return Err(McpFrameReadError::InvalidFraming {
                    format: McpFrameFormat::ContentLength,
                    message: "malformed MCP header line missing `:`".to_string(),
                    recoverable: false,
                });
            };
            let name = current_line[..colon].trim_ascii();
            let value = current_line[colon.saturating_add(1)..].trim_ascii();
            if name.eq_ignore_ascii_case(b"content-length") {
                if content_length.is_some() {
                    return Err(McpFrameReadError::InvalidFraming {
                        format: McpFrameFormat::ContentLength,
                        message: "duplicate Content-Length header".to_string(),
                        recoverable: false,
                    });
                }
                let parsed_u64 = parse_strict_u64_decimal(value).map_err(|_| {
                    McpFrameReadError::InvalidFraming {
                        format: McpFrameFormat::ContentLength,
                        message: "Content-Length header is not a valid canonical integer".to_string(),
                        recoverable: false,
                    }
                })?;
                let parsed_usize = usize::try_from(parsed_u64).map_err(|_| {
                    McpFrameReadError::FrameTooLarge {
                        format: McpFrameFormat::ContentLength,
                        observed_bytes: usize::MAX,
                        recoverable: false,
                    }
                })?;
                content_length = Some(parsed_usize);
            }

            let Some((next_line, next_overflow)) =
                read_line_bounded_or_drain(reader, MAX_MCP_HEADER_LINE_BYTES)?
            else {
                return Err(McpFrameReadError::InvalidFraming {
                    format: McpFrameFormat::ContentLength,
                    message: "unexpected EOF in MCP Content-Length headers".to_string(),
                    recoverable: false,
                });
            };
            if next_overflow > 0 {
                return Err(McpFrameReadError::InvalidFraming {
                    format: McpFrameFormat::ContentLength,
                    message: "MCP header line exceeded MAX_MCP_HEADER_LINE_BYTES".to_string(),
                    recoverable: false,
                });
            }
            current_line = next_line;
        }

        let Some(body_len) = content_length else {
            return Err(McpFrameReadError::InvalidFraming {
                format: McpFrameFormat::ContentLength,
                message: "LSP header block missing Content-Length".to_string(),
                recoverable: false,
            });
        };
        if body_len == 0 {
            return Err(McpFrameReadError::InvalidFraming {
                format: McpFrameFormat::ContentLength,
                message: "Content-Length cannot be 0".to_string(),
                recoverable: true,
            });
        }
        if body_len > MAX_MCP_FRAME_BYTES {
            if body_len <= MAX_MCP_OVERSIZED_DRAIN_BYTES {
                drain_exact_bytes(reader, body_len)?;
                return Err(McpFrameReadError::FrameTooLarge {
                    format: McpFrameFormat::ContentLength,
                    observed_bytes: body_len,
                    recoverable: true,
                });
            }
            return Err(McpFrameReadError::FrameTooLarge {
                format: McpFrameFormat::ContentLength,
                observed_bytes: body_len,
                recoverable: false,
            });
        }

        let mut body = vec![0u8; body_len];
        reader
            .read_exact(&mut body)
            .map_err(|e| McpFrameReadError::Io(format!("short Content-Length body read: {e}")))?;
        return Ok(Some((McpFrameFormat::ContentLength, body)));
    }
}

/// Write a single MCP JSON-RPC 2.0 response frame in the requested framing format and flush.
pub fn write_mcp_frame<W: Write>(
    writer: &mut W,
    format: McpFrameFormat,
    payload: &[u8],
) -> Result<(), crate::error::Failure> {
    match format {
        McpFrameFormat::NewlineDelimited => {
            writer
                .write_all(payload)
                .and_then(|()| writer.write_all(b"\n"))
                .and_then(|()| writer.flush())
                .map_err(|e| crate::error::Failure::new(crate::error::E_IO, format!("write frame: {e}")))
        }
        McpFrameFormat::ContentLength => {
            let header = format!("Content-Length: {}\r\n\r\n", payload.len());
            writer
                .write_all(header.as_bytes())
                .and_then(|()| writer.write_all(payload))
                .and_then(|()| writer.flush())
                .map_err(|e| crate::error::Failure::new(crate::error::E_IO, format!("write LSP frame: {e}")))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, SABOTAGED_X86_CODE, X86_ROOT};

    use noble_pcc::pqc_lms::{
        shake256_32, LmsPublicKey as PccLmsPk, LmsSignature as PccLmsSig, LMOTS_P,
        LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
    };
    use noble_pcc_core::elf64_loader::{
        ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, EM_X86_64, ET_DYN, EV_CURRENT, PF_R,
    };
    use noble_verify_core::lean_kernel_nostd::{
        checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
    };
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol, E_NPKG_V3_CODE_BINDING_MISMATCH,
        E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    };
    use noble_verify_core::encode_hex;

    const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
    const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
    const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
    const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

    struct TestSigner {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: [[u8; 32]; 64],
    }

    impl TestSigner {
        fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn chain_step(
            tree_i: &[u8; 16],
            q_be: &[u8; 4],
            i: u16,
            j: u8,
            tmp: &[u8; 32],
        ) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(q_be);
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = j;
            buf[23..55].copy_from_slice(tmp);
            shake256_32(&buf)
        }

        fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let mut nodes = [[0u8; 32]; 64];
            for q in 0..LMS_MAX_LEAVES {
                let q_be = q.to_be_bytes();
                let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
                kc_buf[0..16].copy_from_slice(&tree_i);
                kc_buf[16..20].copy_from_slice(&q_be);
                kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
                for i in 0..LMOTS_P {
                    let i_u16 = u16::try_from(i).expect("fits");
                    let mut tmp = Self::ots_secret(&seed, &tree_i, q, i_u16);
                    for j in 0u8..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                    }
                    let off = 22 + i * 32;
                    kc_buf[off..off + 32].copy_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_buf);
                let mut leaf_buf = [0u8; 54];
                leaf_buf[0..16].copy_from_slice(&tree_i);
                leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
                leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
                leaf_buf[22..54].copy_from_slice(&kc);
                nodes[usize::try_from(LMS_MAX_LEAVES + q).expect("fits")] = shake256_32(&leaf_buf);
            }
            for r in (1..usize::try_from(LMS_MAX_LEAVES).expect("fits")).rev() {
                let mut intr_buf = [0u8; 86];
                intr_buf[0..16].copy_from_slice(&tree_i);
                intr_buf[16..20].copy_from_slice(&u32::try_from(r).expect("fits").to_be_bytes());
                intr_buf[20..22].copy_from_slice(&LMS_D_INTR);
                intr_buf[22..54].copy_from_slice(&nodes[2 * r]);
                intr_buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr_buf);
            }
            Self { tree_i, seed, nodes }
        }

        fn dev_ci_default() -> Self {
            let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
            let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
            Self::from_seed(tree_i, seed)
        }

        fn public_key_core(&self) -> CoreLmsPk {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            let _ = PccLmsPk::from_bytes(&raw).expect("pcc pk");
            CoreLmsPk::from_bytes(&raw).expect("core pk")
        }

        fn sign_core(&self, q: u32, c: [u8; 32], msg: &[u8]) -> CoreLmsSig {
            let q_be = q.to_be_bytes();
            let mut q_buf = Vec::with_capacity(54 + msg.len());
            q_buf.extend_from_slice(&self.tree_i);
            q_buf.extend_from_slice(&q_be);
            q_buf.extend_from_slice(&LMS_D_MESG);
            q_buf.extend_from_slice(&c);
            q_buf.extend_from_slice(msg);
            let q_hash = shake256_32(&q_buf);

            let mut cksum: u16 = 0;
            for &b in &q_hash {
                cksum = cksum.wrapping_add(255u16 - u16::from(b));
            }
            let mut digits = [0u8; LMOTS_P];
            digits[0..32].copy_from_slice(&q_hash);
            digits[32] = (cksum >> 8) as u8;
            digits[33] = (cksum & 0xff) as u8;

            let mut raw = Vec::with_capacity(1292);
            raw.extend_from_slice(&q_be);
            raw.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw.extend_from_slice(&c);
            for (i, &a) in digits.iter().enumerate() {
                let i_u16 = u16::try_from(i).expect("fits");
                let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i_u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
                }
                raw.extend_from_slice(&tmp);
            }
            raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_idx = usize::try_from(LMS_MAX_LEAVES + q).expect("fits");
            for _ in 0..LMS_TREE_HEIGHT {
                raw.extend_from_slice(&self.nodes[node_idx ^ 1]);
                node_idx /= 2;
            }
            let _ = PccLmsSig::from_bytes(&raw).expect("pcc sig");
            CoreLmsSig::from_bytes(&raw).expect("core sig")
        }
    }

    fn build_minimal_elf_carrier(wx_violation: bool, code: &[u8]) -> Vec<u8> {
        let text_off = 4096usize;
        let mut elf = vec![0u8; text_off + code.len()];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&1u16.to_le_bytes());

        let ph = ELF64_EHDR_SIZE;
        let flags = if wx_violation { PF_R | PF_W | PF_X } else { PF_R | PF_X };
        let clen = code.len() as u64;
        elf[ph..ph + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph + 4..ph + 8].copy_from_slice(&flags.to_le_bytes());
        elf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
        elf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
        elf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
        elf[ph + 32..ph + 40].copy_from_slice(&clen.to_le_bytes());
        elf[ph + 40..ph + 48].copy_from_slice(&clen.to_le_bytes());
        elf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes());
        elf[text_off..text_off + code.len()].copy_from_slice(code);
        elf
    }

    fn build_forged_zero_lms_sig_hex() -> String {
        let mut raw = vec![0u8; 1292];
        raw[0..4].copy_from_slice(&0u32.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[1128..1132].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        encode_hex(&raw)
    }

    const MCP_ISA: &str = "x86_64-avx2";
    const MCP_SYMBOL: &str = "ai_eval_kernel";

    /// Real Lean 4.35 code-bound packages (from `noble-code-bind-fixture`) plus attack variants.
    struct McpFixture {
        code: &'static CodeBindFixture,
        npkg_clean: Vec<u8>,
        npkg_wx: Vec<u8>,
        npkg_swapped: Vec<u8>,
        npkg_sabotaged: Vec<u8>,
        prod_pk: CoreLmsPk,
        dev_pk: CoreLmsPk,
        prod_sig_hex: String,
        swapped_sig_hex: String,
        sabotaged_sig_hex: String,
        dev_sig_hex: String,
    }

    fn mcp_build_pkg(salt: u8, code: &[u8], nld1: &[u8]) -> Vec<u8> {
        let mut exec_text = code.to_vec();
        exec_text.resize(code.len().max(32), 0x90u8);
        let payload = build_minimal_elf_carrier(false, &exec_text);
        let syms = [NpkgV3BuildSymbol {
            name: MCP_SYMBOL,
            exec_offset: 0,
            size_bytes: u32::try_from(code.len()).expect("symbol size fits u32"),
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [salt; 32],
            target_root: X86_ROOT,
            nld1_bytes: nld1,
        }];
        build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [salt; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build v3 npkg")
    }

    fn mcp_sign_hex(signer: &TestSigner, q: u32, salt: u8, npkg: &[u8]) -> String {
        let msg = verify_npkg_v3_structural_bytes(npkg)
            .expect("structural verify")
            .canonical_lms_signing_message_v3();
        encode_hex(&signer.sign_core(q, [salt; 32], &msg).to_bytes())
    }

    fn build_mcp_fixture() -> McpFixture {
        let code = CodeBindFixture::get();
        let honest = x86_nop_padded(16);
        let honest_nld1 = &code.proof_for(&honest).nld1;
        let npkg_clean = mcp_build_pkg(0x42, &honest, honest_nld1);

        let mut npkg_wx = mcp_build_pkg(0x43, &honest, honest_nld1);
        let pay_off = usize::try_from(u64::from_le_bytes(
            npkg_wx[176..184].try_into().expect("pay_off"),
        ))
        .expect("fits");
        let pay_len = usize::try_from(u64::from_le_bytes(
            npkg_wx[184..192].try_into().expect("pay_len"),
        ))
        .expect("fits");
        let p_flags_off = pay_off + ELF64_EHDR_SIZE + 4;
        let wx_flags = PF_R | PF_W | PF_X;
        npkg_wx[p_flags_off..p_flags_off + 4].copy_from_slice(&wx_flags.to_le_bytes());
        let new_pay_b3 = *blake3::hash(&npkg_wx[pay_off..pay_off + pay_len]).as_bytes();
        npkg_wx[112..144].copy_from_slice(&new_pay_b3);
        npkg_wx[320..352].copy_from_slice(&new_pay_b3);
        let new_hdr_b3 = *blake3::hash(&npkg_wx[0..480]).as_bytes();
        npkg_wx[480..512].copy_from_slice(&new_hdr_b3);

        // Signed package whose bytes are not the bytes its proof is about.
        let mut swapped = honest.clone();
        swapped[0] = 0xcc;
        let npkg_swapped = mcp_build_pkg(0x44, &swapped, honest_nld1);
        // Signed package proved against redefined semantics (`int3; ret` "returns 0").
        let npkg_sabotaged = mcp_build_pkg(0x45, &SABOTAGED_X86_CODE, &code.sabotaged_nld1);

        let prod_signer = TestSigner::from_seed([0x77; 16], [0x88; 32]);
        let dev_signer = TestSigner::dev_ci_default();
        McpFixture {
            code,
            prod_sig_hex: mcp_sign_hex(&prod_signer, 0, 0x42, &npkg_clean),
            swapped_sig_hex: mcp_sign_hex(&prod_signer, 1, 0x44, &npkg_swapped),
            sabotaged_sig_hex: mcp_sign_hex(&prod_signer, 2, 0x45, &npkg_sabotaged),
            dev_sig_hex: mcp_sign_hex(&dev_signer, 0, 0x42, &npkg_clean),
            prod_pk: prod_signer.public_key_core(),
            dev_pk: dev_signer.public_key_core(),
            npkg_clean,
            npkg_wx,
            npkg_swapped,
            npkg_sabotaged,
        }
    }

    fn mcp_checkpoint(fx: &McpFixture) -> BaseEnvCheckpoint {
        checkpoint_base_env(
            fx.code.base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &KernelCheckLimits::default_nostd(),
        )
        .expect("checkpoint real Lean base")
    }

    fn mcp_policy_json(fx: &McpFixture, publisher_pk: &CoreLmsPk) -> serde_json::Value {
        let binding = fx.code.x86_binding();
        serde_json::json!({
            "expected_statements": [{
                "isa": MCP_ISA,
                "symbol": MCP_SYMBOL,
                "ast": expr_ast_to_json(&CodeBindFixture::x86_statement()),
            }],
            "symbol_bindings": [{
                "isa": MCP_ISA,
                "symbol": MCP_SYMBOL,
                "code_def": binding.code_def,
                "code_layout": "flat_u8",
                "meaning_closure_blake3": encode_hex(&binding.meaning_closure_blake3),
            }],
            "trusted_publisher": { "lms_pubkey_hex": encode_hex(&publisher_pk.to_bytes()) },
        })
    }

    fn mcp_server(fx: &McpFixture, publisher_pk: &CoreLmsPk) -> McpEvalServer {
        let raw = serde_json::to_vec(&mcp_policy_json(fx, publisher_pk)).expect("policy json");
        let policy = McpEvalPolicy::from_json_bytes(&raw).expect("operator policy parses");
        McpEvalServer::with_capacity(mcp_checkpoint(fx), policy, 8).expect("server")
    }

    fn admit_req(id: u64, npkg: &[u8], auth: serde_json::Value, input_utf8: &str) -> Vec<u8> {
        serde_json::to_vec(&serde_json::json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": "tools/call",
            "params": {
                "name": "noble_eval_admit_digest",
                "arguments": {
                    "npkg_hex": encode_hex(npkg),
                    "symbol": MCP_SYMBOL,
                    "auth": auth,
                    "cap_grant": {
                        "max_input_bytes": 1024,
                        "max_output_bytes": 256,
                        "max_steps": 2_000_000,
                        "allowed_isa": [MCP_ISA]
                    },
                    "input_utf8": input_utf8
                }
            }
        }))
        .expect("request json")
    }

    fn call(server: &mut McpEvalServer, raw: &[u8]) -> serde_json::Value {
        serde_json::from_slice(&server.handle_raw_frame(raw)).expect("JSON-RPC response")
    }

    fn lms_auth(sig_hex: &str) -> serde_json::Value {
        serde_json::json!({ "mode": "lms", "signature_hex": sig_hex })
    }

    #[test]
    fn mcp_eval_policy_json_is_strict_and_round_trips_statements() {
        let fx = build_mcp_fixture();
        let stmt = CodeBindFixture::x86_statement();
        assert_eq!(
            parse_expr_ast_json(&expr_ast_to_json(&stmt), 0).expect("round trip"),
            stmt
        );
        let good = mcp_policy_json(&fx, &fx.prod_pk);
        let policy = McpEvalPolicy::from_json_bytes(&serde_json::to_vec(&good).expect("vec"))
            .expect("policy");
        assert_eq!(policy.trusted_publisher, McpTrustedPublisher::Lms(fx.prod_pk.clone()));
        let key = (MCP_ISA.to_string(), MCP_SYMBOL.to_string());
        assert_eq!(policy.expected_statements.get(&key), Some(&stmt));
        assert_eq!(policy.symbol_bindings.get(&key), Some(&fx.code.x86_binding()));

        let reject = |v: serde_json::Value| {
            McpEvalPolicy::from_json_bytes(&serde_json::to_vec(&v).expect("vec"))
                .expect_err("malformed policy must be refused")
        };
        let mut no_bindings = good.clone();
        no_bindings["symbol_bindings"] = serde_json::json!([]);
        assert_eq!(reject(no_bindings).code(), E_EVAL_UNBOUND_STATEMENT);
        let mut other_key = good.clone();
        other_key["symbol_bindings"][0]["symbol"] = serde_json::json!("other_symbol");
        assert_eq!(reject(other_key).code(), E_EVAL_INVALID_CONFIG);
        let mut two_keys = good.clone();
        two_keys["trusted_publisher"]["hss_pubkey_hex"] = serde_json::json!("00");
        assert_eq!(reject(two_keys).code(), E_EVAL_INVALID_CONFIG);
        let mut extra = good.clone();
        extra["allow_keyless"] = serde_json::json!(true);
        assert_eq!(reject(extra).code(), E_EVAL_INVALID_CONFIG);
        let mut bad_layout = good;
        bad_layout["symbol_bindings"][0]["code_layout"] = serde_json::json!("utf8");
        assert_eq!(reject(bad_layout).code(), E_EVAL_UNBOUND_STATEMENT);
    }

    #[test]
    fn mcp_eval_server_both_framings_handshake_inspect_admit_warm_revoke_and_adversarial_suite() {
        let fx = build_mcp_fixture();
        let mut server = mcp_server(&fx, &fx.prod_pk);
        let npkg_hex = encode_hex(&fx.npkg_clean);
        let npkg_b3 = blake3::hash(&fx.npkg_clean).to_hex().to_string();

        // Build mixed-framing stream: Content-Length initialize + notification + newline tools/list + inspect
        let mut wire_in = Vec::new();
        let init_msg = br#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#;
        wire_in.extend_from_slice(format!("Content-Length: {}\r\n\r\n", init_msg.len()).as_bytes());
        wire_in.extend_from_slice(init_msg);
        wire_in.extend_from_slice(b"{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}\n");
        wire_in.extend_from_slice(b"{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"ping\"}\n");
        let list_msg = br#"{"jsonrpc":"2.0","id":3,"method":"tools/list"}"#;
        wire_in.extend_from_slice(format!("Content-Length: {}\r\n\r\n", list_msg.len()).as_bytes());
        wire_in.extend_from_slice(list_msg);

        let mut reader = Cursor::new(wire_in);
        let mut wire_out = Vec::new();
        server.serve_io(&mut reader, &mut wire_out).expect("serve_io");

        let mut out_reader = Cursor::new(wire_out);
        let (fmt1, r1) = read_next_mcp_frame(&mut out_reader).expect("r1").expect("some");
        assert_eq!(fmt1, McpFrameFormat::ContentLength);
        let j1: serde_json::Value = serde_json::from_slice(&r1).expect("j1");
        assert_eq!(j1["result"]["serverInfo"]["name"], MCP_SERVER_NAME);

        let (fmt2, r2) = read_next_mcp_frame(&mut out_reader).expect("r2").expect("some");
        assert_eq!(fmt2, McpFrameFormat::NewlineDelimited);
        let j2: serde_json::Value = serde_json::from_slice(&r2).expect("j2");
        assert_eq!(j2["id"], 2);

        let (fmt3, r3) = read_next_mcp_frame(&mut out_reader).expect("r3").expect("some");
        assert_eq!(fmt3, McpFrameFormat::ContentLength);
        let j3: serde_json::Value = serde_json::from_slice(&r3).expect("j3");
        let tools = j3["result"]["tools"].as_array().expect("tools");
        assert_eq!(tools.len(), 4);
        let admit_tool = tools
            .iter()
            .find(|t| t["name"] == "noble_eval_admit_digest")
            .expect("admit tool is advertised under its honest name");
        let props = admit_tool["inputSchema"]["properties"].as_object().expect("props");
        assert!(!props.contains_key("expected_statements"), "statements are server-owned");
        assert!(tools.iter().all(|t| t["name"] != "noble_eval_admit_run"));

        // Inspect does NOT execute and returns admitted: false.
        let inspect_req = serde_json::json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "noble_eval_inspect",
                "arguments": { "npkg_hex": npkg_hex }
            }
        });
        let inspect_resp = call(&mut server, &serde_json::to_vec(&inspect_req).expect("vec"));
        assert_eq!(inspect_resp["result"]["structuredContent"]["admitted"], false);
        assert_eq!(inspect_resp["result"]["structuredContent"]["elf_wx_clean"], true);
        assert_eq!(inspect_resp["result"]["structuredContent"]["npkg_blake3"], npkg_b3);

        // H2: keyless admission is refused; the caller cannot supply the statement, the code
        // binding or the trusted key.
        let keyless = call(
            &mut server,
            &admit_req(5, &fx.npkg_clean, serde_json::json!({ "mode": "proof_replay_pins" }), "x"),
        );
        assert_eq!(keyless["error"]["data"]["error_code"], E_NPKG_V3_UNAUTHENTICATED);
        for (field, value) in [
            ("expected_statements", serde_json::json!([])),
            ("symbol_bindings", serde_json::json!([])),
            ("trusted_publisher", serde_json::json!({})),
        ] {
            let mut req: serde_json::Value = serde_json::from_slice(&admit_req(
                6,
                &fx.npkg_clean,
                lms_auth(&fx.prod_sig_hex),
                "x",
            ))
            .expect("req");
            req["params"]["arguments"][field] = value;
            let resp = call(&mut server, &serde_json::to_vec(&req).expect("vec"));
            assert_eq!(
                resp["error"]["data"]["error_code"], E_MCP_POLICY_FROM_CALLER_FORBIDDEN,
                "caller-supplied `{field}` must be refused"
            );
        }
        let caller_key = call(
            &mut server,
            &admit_req(
                7,
                &fx.npkg_clean,
                serde_json::json!({
                    "mode": "lms",
                    "pubkey_hex": encode_hex(&fx.dev_pk.to_bytes()),
                    "signature_hex": fx.dev_sig_hex
                }),
                "x",
            ),
        );
        assert_eq!(
            caller_key["error"]["data"]["error_code"],
            E_MCP_POLICY_FROM_CALLER_FORBIDDEN
        );

        // A signature by any key other than the server's trusted publisher fails closed.
        let forged = call(
            &mut server,
            &admit_req(8, &fx.npkg_clean, lms_auth(&build_forged_zero_lms_sig_hex()), "forged"),
        );
        assert_eq!(forged["error"]["data"]["error_code"], E_EVAL_LMS_INVALID);
        let dev_signed = call(
            &mut server,
            &admit_req(9, &fx.npkg_clean, lms_auth(&fx.dev_sig_hex), "dev"),
        );
        assert_eq!(dev_signed["error"]["data"]["error_code"], E_EVAL_LMS_INVALID);

        // W+X ELF payload fails closed before authentication.
        let wx = call(&mut server, &admit_req(10, &fx.npkg_wx, lms_auth(&fx.prod_sig_hex), "wx"));
        assert_eq!(wx["error"]["data"]["error_code"], E_EVAL_WX_VIOLATION);

        // C1/C2: correctly signed packages whose proof is about other bytes, or about redefined
        // semantics, fail closed.
        let swapped = call(
            &mut server,
            &admit_req(11, &fx.npkg_swapped, lms_auth(&fx.swapped_sig_hex), "swapped"),
        );
        assert_eq!(swapped["error"]["data"]["error_code"], E_NPKG_V3_CODE_BINDING_MISMATCH);
        let sabotaged = call(
            &mut server,
            &admit_req(12, &fx.npkg_sabotaged, lms_auth(&fx.sabotaged_sig_hex), "sabotaged"),
        );
        assert_eq!(
            sabotaged["error"]["data"]["error_code"],
            E_NPKG_V3_MEANING_CLOSURE_MISMATCH
        );

        // Valid production LMS auth: cold admit, then a warm hit (< 2 ms). The output is a
        // digest; nothing executed.
        let valid = admit_req(13, &fx.npkg_clean, lms_auth(&fx.prod_sig_hex), "prod-lms");
        let cold_resp = call(&mut server, &valid);
        let cold_sc = &cold_resp["result"]["structuredContent"];
        assert_eq!(cold_sc["cache_hit"], false, "{cold_resp}");
        assert_eq!(cold_sc["admitted"], true);
        assert_eq!(cold_sc["code_executed"], false);
        assert_eq!(cold_sc["is_independent_kernel_verified"], false);
        let warm_resp = call(&mut server, &valid);
        let warm_sc = &warm_resp["result"]["structuredContent"];
        assert_eq!(warm_sc["cache_hit"], true);
        assert_eq!(warm_sc["output_hex"], cold_sc["output_hex"]);
        assert!(warm_sc["warm_total_us"].as_u64().expect("u64") < 2_000);

        // Revoke evicts the admitted handle for this npkg_blake3 -> next call is cold.
        let revoke_req = serde_json::json!({
            "jsonrpc": "2.0",
            "id": 14,
            "method": "tools/call",
            "params": {
                "name": "noble_eval_revoke",
                "arguments": { "npkg_blake3": npkg_b3 }
            }
        });
        let rev_resp = call(&mut server, &serde_json::to_vec(&revoke_req).expect("vec"));
        assert_eq!(rev_resp["result"]["structuredContent"]["revoked"], true);
        assert_eq!(rev_resp["result"]["structuredContent"]["evicted_handles"], 1);
        let post_revoke = call(&mut server, &valid);
        assert_eq!(post_revoke["result"]["structuredContent"]["cache_hit"], false);

        // An operator who configures the DEV CI key as trusted publisher is still refused.
        let mut dev_server = mcp_server(&fx, &fx.dev_pk);
        let dev_resp = call(
            &mut dev_server,
            &admit_req(15, &fx.npkg_clean, lms_auth(&fx.dev_sig_hex), "dev"),
        );
        assert_eq!(dev_resp["error"]["data"]["error_code"], E_EVAL_DEV_KEY_FORBIDDEN);

        // Duplicate JSON keys, excess nesting, invalid escapes all fail closed with -32600 / -32700!
        let dup_raw = br#"{"jsonrpc":"2.0","id":16,"method":"ping","method":"tools/list"}"#;
        let dup_resp = call(&mut server, dup_raw);
        assert_eq!(dup_resp["error"]["code"], JSONRPC_INVALID_REQUEST);
        assert_eq!(dup_resp["error"]["data"]["error_code"], E_MCP_DUPLICATE_JSON_KEY);

        let bad_esc = br#"{"jsonrpc":"2.0","id":17,"method":"ping","params":{"x":"\q"}}"#;
        let esc_resp = call(&mut server, bad_esc);
        assert_eq!(esc_resp["error"]["code"], JSONRPC_PARSE_ERROR);

        let mut deep = String::from(r#"{"jsonrpc":"2.0","id":18,"method":"ping","params":"#);
        for _ in 0..40 {
            deep.push('[');
        }
        deep.push('1');
        for _ in 0..40 {
            deep.push(']');
        }
        deep.push('}');
        let deep_resp = call(&mut server, deep.as_bytes());
        assert_eq!(deep_resp["error"]["code"], JSONRPC_INVALID_REQUEST);
    }
}
