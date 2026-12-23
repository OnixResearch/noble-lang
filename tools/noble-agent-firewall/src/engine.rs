#![forbid(unsafe_code)]
//! Fail-closed JSON-RPC 2.0 MCP Firewall Engine.
//!
//! [`VerifiedFirewallDecision`] has strictly private fields and implements `Serialize` ONLY
//! (ZERO `Deserialize`, ZERO `Default`). Every decision is atomically recorded in the
//! BLAKE3-chained [`AuditLogChain`] before being returned to the caller.

use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    vec::Vec,
};

use serde::Serialize;

use crate::audit::{AuditChainEntry, AuditDirection, AuditLogChain, AuditOutcome};
use crate::egress::{scan_egress_value, scan_ingress_arguments, HostPathFilter};
use crate::error::{
    FirewallError, E_ARG_DENIED, E_DUPLICATE_JSON_KEY, E_GATEKEEPER_DENIED, E_INVALID_JSONRPC,
    E_JSON_SYNTAX, E_METHOD_DENIED, E_PAYLOAD_TOO_LARGE, E_TOOL_DENIED,
};
use crate::policy::VerifiedPolicyBundle;
use crate::ports::GatekeeperKernelPort;
use crate::strict_json::parse_strict_json_object_bounded;

/// Closed enum for firewall inspection verdict outcomes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DecisionOutcome {
    Allow,
    Deny,
}

impl DecisionOutcome {
    const fn to_audit(self) -> AuditOutcome {
        match self {
            Self::Allow => AuditOutcome::Allow,
            Self::Deny => AuditOutcome::Deny,
        }
    }
}

/// Closed enum for inspection direction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum InspectionDirection {
    IngressRequest,
    EgressResponse,
}

impl InspectionDirection {
    const fn to_audit(self) -> AuditDirection {
        match self {
            Self::IngressRequest => AuditDirection::IngressRequest,
            Self::EgressResponse => AuditDirection::EgressResponse,
        }
    }
}

/// Sealed, private-constructor firewall verdict minted SOLELY by [`FirewallEngine`]
/// (`Serialize` ONLY, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedFirewallDecision {
    seq: u64,
    direction: InspectionDirection,
    outcome: DecisionOutcome,
    error_code: String,
    reason: String,
    method: String,
    tool_name: String,
    payload_blake3: String,
    policy_blake3: String,
    npkg_blake3: String,
    audit_entry_blake3: String,
}

impl VerifiedFirewallDecision {
    pub const fn seq(&self) -> u64 {
        self.seq
    }
    pub const fn direction(&self) -> InspectionDirection {
        self.direction
    }
    pub const fn outcome(&self) -> DecisionOutcome {
        self.outcome
    }
    pub fn is_allowed(&self) -> bool {
        matches!(self.outcome, DecisionOutcome::Allow)
    }
    pub fn error_code(&self) -> &str {
        &self.error_code
    }
    pub fn reason(&self) -> &str {
        &self.reason
    }
    pub fn method(&self) -> &str {
        &self.method
    }
    pub fn tool_name(&self) -> &str {
        &self.tool_name
    }
    pub fn payload_blake3(&self) -> &str {
        &self.payload_blake3
    }
    pub fn policy_blake3(&self) -> &str {
        &self.policy_blake3
    }
    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }
    pub fn audit_entry_blake3(&self) -> &str {
        &self.audit_entry_blake3
    }
}

/// Validated MCP JSON-RPC 2.0 request ready for forwarding to an upstream server.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedMcpRequest {
    pub id: serde_json::Value,
    pub method: String,
    pub tool_name: Option<String>,
    pub raw_object: serde_json::Value,
}

/// Structured JSON-RPC 2.0 error response emitted fail-closed by the firewall.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct JsonRpcErrorBody {
    pub code: i64,
    pub message: String,
    pub data: JsonRpcErrorData,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct JsonRpcErrorData {
    pub firewall_error_code: String,
    pub audit_entry_blake3: String,
    pub policy_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct JsonRpcErrorResponse {
    pub jsonrpc: &'static str,
    pub id: serde_json::Value,
    pub error: JsonRpcErrorBody,
}

/// Outcome of proxying a single MCP JSON-RPC request/response turn through the firewall.
#[derive(Clone, Debug)]
pub struct ProxyTurnOutcome {
    pub ingress_decision: VerifiedFirewallDecision,
    pub egress_decision: Option<VerifiedFirewallDecision>,
    pub response_json_bytes: Vec<u8>,
}

/// Fail-closed MCP Firewall Engine bound strictly to a [`VerifiedPolicyBundle`].
pub struct FirewallEngine {
    bundle: VerifiedPolicyBundle,
    audit: AuditLogChain,
    gatekeeper: Option<Box<dyn GatekeeperKernelPort>>,
}

impl FirewallEngine {
    /// Construct a pure zero-POSIX firewall engine backed by an in-memory bounded audit chain.
    /// Requires a [`VerifiedPolicyBundle`] (cannot be built without verified `.npkg` admission).
    pub fn new_in_memory(bundle: VerifiedPolicyBundle, max_audit_entries: usize) -> Self {
        Self {
            bundle,
            audit: AuditLogChain::new_in_memory(max_audit_entries),
            gatekeeper: None,
        }
    }

    /// Construct a new firewall engine with an optional POSIX filesystem audit sink.
    /// Requires a [`VerifiedPolicyBundle`] (cannot be built without verified `.npkg` admission).
    #[cfg(feature = "posix-host")]
    pub fn new(
        bundle: VerifiedPolicyBundle,
        audit_sink_path: Option<std::path::PathBuf>,
        max_audit_entries: usize,
    ) -> Self {
        Self {
            bundle,
            audit: AuditLogChain::new(audit_sink_path, max_audit_entries),
            gatekeeper: None,
        }
    }

    /// Attach a verified `.nssa` / `.npkg` v3 [`GatekeeperKernelPort`] (such as native x86-64
    /// `mcp_json_egress_gatekeeper.nssa`) to pre-screen every untrusted ingress wire frame before
    /// Rust JSON parsing.
    pub fn with_gatekeeper_kernel(mut self, kernel: Box<dyn GatekeeperKernelPort>) -> Self {
        self.gatekeeper = Some(kernel);
        self
    }

    pub fn has_gatekeeper_kernel(&self) -> bool {
        self.gatekeeper.is_some()
    }

    pub fn bundle(&self) -> &VerifiedPolicyBundle {
        &self.bundle
    }

    pub fn audit_entries(&self) -> &[AuditChainEntry] {
        self.audit.entries()
    }

    pub fn audit_head_blake3(&self) -> &str {
        self.audit.head_blake3()
    }

    /// Inspect an untrusted ingress JSON-RPC 2.0 request from an AI agent.
    pub fn inspect_ingress_request(
        &mut self,
        raw_bytes: &[u8],
    ) -> Result<(VerifiedFirewallDecision, Result<ValidatedMcpRequest, JsonRpcErrorResponse>), FirewallError>
    {
        let payload_blake3 = blake3::hash(raw_bytes).to_hex().to_string();
        let policy = self.bundle.policy();
        let max_bytes = policy.max_payload_bytes();
        let max_depth = policy.max_json_depth();

        if let Some(gk) = self.gatekeeper.as_ref() {
            // Flags: bit 0 = STRICT_BACKSLASH, bit 1 = REQUIRE_JSONRPC_2_0.
            let gk_max_len = (max_bytes as u64).clamp(2, 4096);
            let gk_max_depth = (max_depth as u64).clamp(1, 32);
            match gk.inspect_mcp_wire(raw_bytes, 2, gk_max_len, gk_max_depth, 0x03) {
                Ok(verdict) if verdict.is_allowed() => {}
                Ok(verdict) => {
                    let (err_code, rpc_code) = match verdict.decision_code {
                        -1 => (E_PAYLOAD_TOO_LARGE, -32600),
                        -2 => (E_JSON_SYNTAX, -32600),
                        -3 | -4 => (E_ARG_DENIED, -32003),
                        -5 => (E_METHOD_DENIED, -32001),
                        -6 => (E_DUPLICATE_JSON_KEY, -32600),
                        _ => (E_GATEKEEPER_DENIED, -32600),
                    };
                    let err = FirewallError::new(
                        err_code,
                        format!(
                            "verified mcp_json_egress_gatekeeper denied wire frame (rc={}, offending_offset={}, scanned_bytes={})",
                            verdict.decision_code, verdict.offending_offset, verdict.scanned_bytes
                        ),
                    );
                    return self.record_ingress_deny(
                        serde_json::Value::Null,
                        "",
                        "",
                        &payload_blake3,
                        rpc_code,
                        &err,
                    );
                }
                Err(err) => {
                    return self.record_ingress_deny(
                        serde_json::Value::Null,
                        "",
                        "",
                        &payload_blake3,
                        -32600,
                        &err,
                    );
                }
            }
        }

        let parsed = match parse_strict_json_object_bounded(raw_bytes, max_bytes, max_depth) {
            Ok(v) => v,
            Err(err) => {
                return self.record_ingress_deny(
                    serde_json::Value::Null,
                    "",
                    "",
                    &payload_blake3,
                    -32600,
                    &err,
                );
            }
        };

        let obj = match parsed.as_object() {
            Some(map) => map,
            None => {
                let err = FirewallError::new(E_INVALID_JSONRPC, "JSON-RPC root must be an object");
                return self.record_ingress_deny(
                    serde_json::Value::Null,
                    "",
                    "",
                    &payload_blake3,
                    -32600,
                    &err,
                );
            }
        };

        let req_id = obj.get("id").cloned().unwrap_or(serde_json::Value::Null);
        if !matches!(
            req_id,
            serde_json::Value::Null | serde_json::Value::String(_) | serde_json::Value::Number(_)
        ) {
            let err = FirewallError::new(
                E_INVALID_JSONRPC,
                "JSON-RPC 2.0 `id` must be string, number, or null",
            );
            return self.record_ingress_deny(
                serde_json::Value::Null,
                "",
                "",
                &payload_blake3,
                -32600,
                &err,
            );
        }

        let version = obj.get("jsonrpc").and_then(|v| v.as_str());
        if version != Some("2.0") {
            let err = FirewallError::new(E_INVALID_JSONRPC, "JSON-RPC `jsonrpc` must equal `2.0`");
            return self.record_ingress_deny(req_id, "", "", &payload_blake3, -32600, &err);
        }

        let method = match obj.get("method").and_then(|v| v.as_str()) {
            Some(m) if !m.trim().is_empty() && m == m.trim() => m.to_string(),
            _ => {
                let err = FirewallError::new(
                    E_INVALID_JSONRPC,
                    "JSON-RPC `method` must be a non-empty trimmed string",
                );
                return self.record_ingress_deny(req_id, "", "", &payload_blake3, -32600, &err);
            }
        };

        if !self.bundle.policy().is_method_allowed(&method) {
            let err = FirewallError::new(
                E_METHOD_DENIED,
                format!("MCP method `{method}` is not in the closed policy allowlist"),
            );
            return self.record_ingress_deny(req_id, &method, "", &payload_blake3, -32001, &err);
        }

        let mut tool_name_opt: Option<String> = None;
        if method == "tools/call" {
            let params_obj = match obj.get("params").and_then(|v| v.as_object()) {
                Some(p) => p,
                None => {
                    let err = FirewallError::new(
                        E_ARG_DENIED,
                        "tools/call requires an object `params` field",
                    );
                    return self.record_ingress_deny(
                        req_id,
                        &method,
                        "",
                        &payload_blake3,
                        -32602,
                        &err,
                    );
                }
            };
            let tool_name = match params_obj.get("name").and_then(|v| v.as_str()) {
                Some(t) if !t.trim().is_empty() && t == t.trim() => t.to_string(),
                _ => {
                    let err = FirewallError::new(
                        E_TOOL_DENIED,
                        "tools/call `params.name` must be a non-empty trimmed string",
                    );
                    return self.record_ingress_deny(
                        req_id,
                        &method,
                        "",
                        &payload_blake3,
                        -32002,
                        &err,
                    );
                }
            };
            if !self.bundle.policy().is_tool_allowed(&tool_name) {
                let err = FirewallError::new(
                    E_TOOL_DENIED,
                    format!("MCP tool `{tool_name}` is not in the closed policy allowlist"),
                );
                return self.record_ingress_deny(
                    req_id,
                    &method,
                    &tool_name,
                    &payload_blake3,
                    -32002,
                    &err,
                );
            }
            tool_name_opt = Some(tool_name);
        }

        // Scan the ENTIRE parsed JSON-RPC object (not only `params.arguments`) so sibling fields
        // such as `params._meta`, extra top-level fields, or object keys cannot smuggle null bytes
        // or blocked ingress patterns past the allowlist.
        if let Err(err) = scan_ingress_arguments(
            &parsed,
            self.bundle.policy().blocked_ingress_patterns(),
            max_depth,
        ) {
            let tool_label = tool_name_opt.as_deref().unwrap_or("");
            return self.record_ingress_deny(
                req_id,
                &method,
                tool_label,
                &payload_blake3,
                -32003,
                &err,
            );
        }

        let tool_label = tool_name_opt.as_deref().unwrap_or("");
        let decision = self.mint_decision(
            InspectionDirection::IngressRequest,
            DecisionOutcome::Allow,
            "OK",
            "ingress request satisfied verified policy bundle",
            &method,
            tool_label,
            &payload_blake3,
        )?;
        Ok((
            decision,
            Ok(ValidatedMcpRequest {
                id: req_id,
                method,
                tool_name: tool_name_opt,
                raw_object: parsed,
            }),
        ))
    }

    /// Inspect an upstream MCP JSON-RPC 2.0 egress response before it reaches the untrusted agent.
    /// Blocks duplicate keys, oversized responses, depth violations, secret/credential leaks, and
    /// sensitive host-path leaks fail-closed.
    pub fn inspect_egress_response(
        &mut self,
        request_id: &serde_json::Value,
        method: &str,
        tool_name: &str,
        raw_response_bytes: &[u8],
    ) -> Result<(VerifiedFirewallDecision, Result<serde_json::Value, JsonRpcErrorResponse>), FirewallError>
    {
        let payload_blake3 = blake3::hash(raw_response_bytes).to_hex().to_string();
        let max_bytes = self.bundle.policy().max_payload_bytes();
        let max_depth = self.bundle.policy().max_json_depth();

        let parsed = match parse_strict_json_object_bounded(raw_response_bytes, max_bytes, max_depth)
        {
            Ok(v) => v,
            Err(err) => {
                return self.record_egress_deny(
                    request_id.clone(),
                    method,
                    tool_name,
                    &payload_blake3,
                    -32004,
                    &err,
                );
            }
        };

        let host_path_filter = if self.bundle.policy().is_block_host_paths() {
            HostPathFilter::BlockSensitiveHostPaths
        } else {
            HostPathFilter::AllowHostPaths
        };
        if let Err(err) = scan_egress_value(
            &parsed,
            self.bundle.policy().extra_blocked_egress_substrings(),
            host_path_filter,
            max_depth,
        ) {
            return self.record_egress_deny(
                request_id.clone(),
                method,
                tool_name,
                &payload_blake3,
                -32005,
                &err,
            );
        }

        let decision = self.mint_decision(
            InspectionDirection::EgressResponse,
            DecisionOutcome::Allow,
            "OK",
            "egress response passed secret & host-path exfiltration filter",
            method,
            tool_name,
            &payload_blake3,
        )?;
        Ok((decision, Ok(parsed)))
    }

    /// Proxy a single raw JSON-RPC request through ingress inspection -> upstream callback ->
    /// egress inspection, emitting fail-closed JSON-RPC 2.0 error responses on any violation.
    pub fn proxy_single_request<F>(
        &mut self,
        raw_request: &[u8],
        upstream: F,
    ) -> Result<ProxyTurnOutcome, FirewallError>
    where
        F: FnOnce(&ValidatedMcpRequest) -> Result<Vec<u8>, FirewallError>,
    {
        let (ingress_decision, ingress_res) = self.inspect_ingress_request(raw_request)?;
        match ingress_res {
            Err(err_resp) => {
                let bytes = serde_json::to_vec(&err_resp).map_err(|e| {
                    FirewallError::new(E_INVALID_JSONRPC, format!("error encode failed: {e}"))
                })?;
                Ok(ProxyTurnOutcome {
                    ingress_decision,
                    egress_decision: None,
                    response_json_bytes: bytes,
                })
            }
            Ok(validated_req) => {
                let upstream_bytes = match upstream(&validated_req) {
                    Ok(b) => b,
                    Err(up_err) => {
                        let tool_label = validated_req.tool_name.as_deref().unwrap_or("");
                        let (egress_dec, err_resp) = self.record_egress_deny(
                            validated_req.id.clone(),
                            &validated_req.method,
                            tool_label,
                            &blake3::hash(up_err.message().as_bytes()).to_hex().to_string(),
                            -32006,
                            &up_err,
                        )?;
                        let resp_obj = match err_resp {
                            Err(e) => e,
                            Ok(_) => {
                                return Err(FirewallError::new(
                                    E_INVALID_JSONRPC,
                                    "unreachable ok on deny",
                                ));
                            }
                        };
                        let bytes = serde_json::to_vec(&resp_obj).map_err(|e| {
                            FirewallError::new(
                                E_INVALID_JSONRPC,
                                format!("upstream error encode failed: {e}"),
                            )
                        })?;
                        return Ok(ProxyTurnOutcome {
                            ingress_decision,
                            egress_decision: Some(egress_dec),
                            response_json_bytes: bytes,
                        });
                    }
                };
                let tool_label = validated_req.tool_name.as_deref().unwrap_or("");
                let (egress_decision, egress_res) = self.inspect_egress_response(
                    &validated_req.id,
                    &validated_req.method,
                    tool_label,
                    &upstream_bytes,
                )?;
                let response_json_bytes = match egress_res {
                    Ok(val) => serde_json::to_vec(&val).map_err(|e| {
                        FirewallError::new(E_INVALID_JSONRPC, format!("egress encode failed: {e}"))
                    })?,
                    Err(err_resp) => serde_json::to_vec(&err_resp).map_err(|e| {
                        FirewallError::new(
                            E_INVALID_JSONRPC,
                            format!("egress error encode failed: {e}"),
                        )
                    })?,
                };
                Ok(ProxyTurnOutcome {
                    ingress_decision,
                    egress_decision: Some(egress_decision),
                    response_json_bytes,
                })
            }
        }
    }

    fn record_ingress_deny(
        &mut self,
        id: serde_json::Value,
        method: &str,
        tool_name: &str,
        payload_blake3: &str,
        rpc_code: i64,
        err: &FirewallError,
    ) -> Result<(VerifiedFirewallDecision, Result<ValidatedMcpRequest, JsonRpcErrorResponse>), FirewallError>
    {
        let decision = self.mint_decision(
            InspectionDirection::IngressRequest,
            DecisionOutcome::Deny,
            err.code(),
            err.message(),
            method,
            tool_name,
            payload_blake3,
        )?;
        let resp = JsonRpcErrorResponse {
            jsonrpc: "2.0",
            id,
            error: JsonRpcErrorBody {
                code: rpc_code,
                message: format!("firewall blocked ingress request: {}", err.code()),
                data: JsonRpcErrorData {
                    firewall_error_code: err.code().to_string(),
                    audit_entry_blake3: decision.audit_entry_blake3().to_string(),
                    policy_blake3: decision.policy_blake3().to_string(),
                },
            },
        };
        Ok((decision, Err(resp)))
    }

    fn record_egress_deny(
        &mut self,
        id: serde_json::Value,
        method: &str,
        tool_name: &str,
        payload_blake3: &str,
        rpc_code: i64,
        err: &FirewallError,
    ) -> Result<(VerifiedFirewallDecision, Result<serde_json::Value, JsonRpcErrorResponse>), FirewallError>
    {
        let decision = self.mint_decision(
            InspectionDirection::EgressResponse,
            DecisionOutcome::Deny,
            err.code(),
            err.message(),
            method,
            tool_name,
            payload_blake3,
        )?;
        let resp = JsonRpcErrorResponse {
            jsonrpc: "2.0",
            id,
            error: JsonRpcErrorBody {
                code: rpc_code,
                message: format!("firewall blocked egress response: {}", err.code()),
                data: JsonRpcErrorData {
                    firewall_error_code: err.code().to_string(),
                    audit_entry_blake3: decision.audit_entry_blake3().to_string(),
                    policy_blake3: decision.policy_blake3().to_string(),
                },
            },
        };
        Ok((decision, Err(resp)))
    }

    fn mint_decision(
        &mut self,
        direction: InspectionDirection,
        outcome: DecisionOutcome,
        error_code: &str,
        reason: &str,
        method: &str,
        tool_name: &str,
        payload_blake3: &str,
    ) -> Result<VerifiedFirewallDecision, FirewallError> {
        let policy_blake3 = self.bundle.policy_blake3().to_string();
        let npkg_blake3 = self.bundle.npkg_blake3().to_string();
        let entry = self.audit.append(
            direction.to_audit(),
            outcome.to_audit(),
            error_code,
            reason,
            method,
            tool_name,
            payload_blake3,
            &policy_blake3,
            &npkg_blake3,
        )?;
        Ok(VerifiedFirewallDecision {
            seq: entry.seq,
            direction,
            outcome,
            error_code: error_code.to_string(),
            reason: reason.to_string(),
            method: method.to_string(),
            tool_name: tool_name.to_string(),
            payload_blake3: payload_blake3.to_string(),
            policy_blake3,
            npkg_blake3,
            audit_entry_blake3: entry.entry_blake3,
        })
    }
}
