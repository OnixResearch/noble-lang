#![forbid(unsafe_code)]
//! Verified AI Agent MCP Firewall (`noble-agent-firewall`).
//!
//! Drop-in fail-closed JSON-RPC 2.0 MCP security proxy (`stdio`, Unix-domain socket, and
//! loopback-only HTTP/1.1) authenticated by a verified `.npkg` gatekeeper policy bundle via
//! `noble-witness-check` (supporting BOTH post-quantum SP 800-208 `LMS_SHAKE_M32_H5` pubkeys
//! AND keyless BLAKE3 `--pinned-spec-manifest`, plus optional `noble-execd` `LibraryAdmit` RPC).

pub mod audit;
pub mod egress;
pub mod engine;
pub mod error;
#[cfg(feature = "posix-host")]
pub mod io;
pub mod policy;
pub mod ports;
pub mod strict_json;
#[cfg(feature = "posix-host")]
pub mod transport;

pub use audit::{
    compute_audit_entry_blake3, parse_and_verify_audit_ndjson, verify_audit_chain, AuditChainEntry,
    AuditDirection, AuditLogChain, AuditOutcome, VerifiedAuditChainReport, AUDIT_CHAIN_SCHEMA,
    GENESIS_PREV_HASH_HEX, MAX_IN_MEMORY_AUDIT_ENTRIES,
};
pub use engine::{
    DecisionOutcome, FirewallEngine, InspectionDirection, JsonRpcErrorResponse, ProxyTurnOutcome,
    ValidatedMcpRequest, VerifiedFirewallDecision,
};
pub use error::FirewallError;
#[cfg(feature = "posix-host")]
pub use policy::authenticate_policy_bundle_from_paths;
pub use policy::{
    authenticate_policy_bundle_bytes, parse_firewall_policy_json, FirewallPolicy, PolicyAuthMode,
    VerifiedPolicyBundle, POLICY_SCHEMA,
};
pub use ports::{
    admit_policy_bundle_from_port, run_proxy_over_ports, AuditSinkPort, InMemoryAuditSink,
    InMemoryPolicySource, PolicyBundleSourcePort, RpcFrameTransportPort, SliceFrameTransport,
    MAX_QUEUED_FRAMES,
};
