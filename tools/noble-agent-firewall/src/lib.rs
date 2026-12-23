#![cfg_attr(not(feature = "posix-host"), no_std)]
#![forbid(unsafe_code)]
//! Verified AI Agent MCP Firewall (`noble-agent-firewall`).
//!
//! Pure `#![no_std]` + `alloc` FCIS Hexagonal core (`error`, `strict_json`, `egress`, `engine`,
//! `audit`, `policy`, `ports`) compiling offline on bare-metal targets (`x86_64-unknown-none`,
//! `aarch64-unknown-none`) with direct `noble-verify-core` keyless BLAKE3 + SP 800-208 LMS/HSS
//! `.npkg` authentication, plus an optional `posix-host` shell (`stdio`, Unix-domain socket,
//! loopback-only HTTP/1.1, `noble-witness-check`, and `noble-execd` `LibraryAdmit` RPC).

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod audit;
pub mod egress;
pub mod engine;
pub mod error;
pub mod fleet_policy_bridge;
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
pub use fleet_policy_bridge::{
    enforce_fleet_dev_key_firewall, FleetPolicyRules, FleetToolAction, FleetToolKind,
    FleetToolPolicyGate, KilnAction, LatticeAction, MnemeAction, VeinAction,
    VerifiedFleetToolDecision,
};
#[cfg(feature = "posix-host")]
pub use policy::authenticate_policy_bundle_from_paths;
pub use policy::{
    authenticate_policy_bundle_bytes, parse_firewall_policy_json, FirewallPolicy, PolicyAuthMode,
    VerifiedPolicyBundle, POLICY_SCHEMA,
};
pub use ports::{
    admit_policy_bundle_from_port, run_proxy_over_ports, AuditSinkPort, GatekeeperKernelPort,
    GatekeeperKernelVerdict, InMemoryAuditSink, InMemoryPolicySource, PolicyBundleSourcePort,
    RpcFrameTransportPort, SliceFrameTransport, MAX_QUEUED_FRAMES,
};
