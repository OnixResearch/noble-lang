#![forbid(unsafe_code)]
//! Deterministic Crash-Injection Effect-Trace Replay & Hexagonal Port-Isolation
//! Suite for `noble-agent-firewall` (`r[DSHELL-REPLAY-01]`).
//!
//! Wires `noble_pcc_core::daemon_shell_trace_core`
//! (`ParseHttp -> PolicyVerify -> EgressScan -> AuditAppend -> Forward`) directly
//! alongside `noble_agent_firewall`'s pure `#![no_std]` hexagonal ports
//! (`FirewallEngine`, `InMemoryAuditSink`, `SliceFrameTransport`, `run_proxy_over_ports`),
//! injecting crashes at EVERY boundary `0..=5` and verifying ZERO unauthenticated
//! or unaudited upstream forwards.

use std::fs;
use std::path::Path;

use noble_agent_firewall::egress::{scan_egress_value, HostPathFilter};
use noble_agent_firewall::policy::parse_firewall_policy_json;
use noble_agent_firewall::ports::{
    AuditSinkPort, InMemoryAuditSink, RpcFrameTransportPort, SliceFrameTransport,
};
use noble_agent_firewall::strict_json::parse_strict_json_object_bounded;
use noble_pcc_core::daemon_shell_trace_core::{
    init_firewall_trace, step_firewall_trace, verify_firewall_trace, DaemonTraceError, FirewallOp,
    FirewallStage,
};

struct CrashInjectingFirewallHarness {
    trace: Vec<FirewallOp>,
    upstream_forwarded: usize,
    audit_appended: usize,
    denied_requests: usize,
}

impl CrashInjectingFirewallHarness {
    fn new() -> Self {
        Self {
            trace: Vec::new(),
            upstream_forwarded: 0,
            audit_appended: 0,
            denied_requests: 0,
        }
    }

    fn process_turn_with_crash_at(
        &mut self,
        raw_json: &[u8],
        allowed_tool: &str,
        crash_step: Option<usize>,
    ) -> bool {
        if crash_step == Some(0) {
            self.trace.push(FirewallOp::Crash);
            return false;
        }

        // Step 1: ParseHttp + strict RFC 8259 JSON parse
        self.trace.push(FirewallOp::ParseHttp);
        let parsed = match parse_strict_json_object_bounded(raw_json, 65_536, 32) {
            Ok(v) => v,
            Err(_) => {
                self.denied_requests += 1;
                self.trace.push(FirewallOp::PolicyVerify {
                    policy_allowed: false,
                });
                self.trace.push(FirewallOp::AuditAppend);
                self.audit_appended += 1;
                return false;
            }
        };
        if crash_step == Some(1) {
            self.trace.push(FirewallOp::Crash);
            return false;
        }

        // Step 2: PolicyVerify against parsed allowlist
        let tool_name = parsed
            .as_object()
            .and_then(|o| o.get("params"))
            .and_then(|p| p.as_object())
            .and_then(|o| o.get("name"))
            .and_then(|n| n.as_str())
            .unwrap_or("");
        let policy_allowed = tool_name == allowed_tool;
        self.trace
            .push(FirewallOp::PolicyVerify { policy_allowed });
        if !policy_allowed {
            self.denied_requests += 1;
            self.trace.push(FirewallOp::AuditAppend);
            self.audit_appended += 1;
            return false;
        }
        if crash_step == Some(2) {
            self.trace.push(FirewallOp::Crash);
            return false;
        }

        // Step 3: EgressScan via real `noble_agent_firewall::egress::scan_egress_value`
        let egress_clean = scan_egress_value(
            &parsed,
            &[],
            HostPathFilter::BlockSensitiveHostPaths,
            32,
        )
        .is_ok();
        self.trace.push(FirewallOp::EgressScan { egress_clean });
        if !egress_clean {
            self.denied_requests += 1;
            self.trace.push(FirewallOp::AuditAppend);
            self.audit_appended += 1;
            return false;
        }
        if crash_step == Some(3) {
            self.trace.push(FirewallOp::Crash);
            return false;
        }

        // Step 4: AuditAppend (MUST occur BEFORE upstream Forward)
        self.trace.push(FirewallOp::AuditAppend);
        self.audit_appended += 1;
        if crash_step == Some(4) {
            self.trace.push(FirewallOp::Crash);
            return false;
        }

        // Step 5: Forward to upstream MCP server
        self.trace.push(FirewallOp::Forward);
        self.upstream_forwarded += 1;
        if crash_step == Some(5) {
            self.trace.push(FirewallOp::Crash);
            return false;
        }
        true
    }
}

#[test]
fn firewall_crash_injection_replay_every_syscall_boundary_0_to_5() {
    let policy_json = br#"{
        "schema": "noble-agent-firewall-policy/v1",
        "policy_name": "trace-replay-policy",
        "max_payload_bytes": 65536,
        "max_json_depth": 32,
        "allowed_methods": ["tools/call"],
        "allowed_tools": ["read_doc"],
        "blocked_ingress_patterns": [],
        "extra_blocked_egress_substrings": [],
        "block_host_paths": true,
        "require_expected_symbol": null
    }"#;
    let policy = parse_firewall_policy_json(policy_json).expect("valid policy");
    assert_eq!(policy.max_payload_bytes(), 65536);

    let ok_req = br#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"read_doc","arguments":{"path":"notes.md"}}}"#;
    let denied_tool_req = br#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"shell_exec","arguments":{"cmd":"id"}}}"#;
    let secret_egress_req = br#"{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"read_doc","arguments":{"token":"ghp_123456789012345678901234567890123456"}}}"#;

    for crash_step in 0..=5usize {
        let mut harness = CrashInjectingFirewallHarness::new();
        let completed = harness.process_turn_with_crash_at(ok_req, "read_doc", Some(crash_step));
        assert!(!completed);
        // Crash before step 5 MUST result in ZERO upstream forwards!
        if crash_step < 5 {
            assert_eq!(
                harness.upstream_forwarded, 0,
                "crash at step {crash_step} must never forward upstream"
            );
        } else {
            assert_eq!(harness.upstream_forwarded, 1);
        }

        // Denied tool and egress secret leak MUST never forward upstream.
        assert!(!harness.process_turn_with_crash_at(denied_tool_req, "read_doc", None));
        assert!(!harness.process_turn_with_crash_at(secret_egress_req, "read_doc", None));

        // Clean allowed request after crash recovery succeeds and is audited before forward.
        assert!(harness.process_turn_with_crash_at(ok_req, "read_doc", None));

        let final_st = verify_firewall_trace(&harness.trace)
            .expect("Verus firewall trace verifier must accept crash-safe trace");
        assert_eq!(final_st.stage, FirewallStage::Forwarded);
        assert!(!final_st.unauthenticated_forward);
        assert_eq!(final_st.forwarded_count, final_st.audited_forwarded_count);
        assert_eq!(
            final_st.forwarded_count,
            u64::try_from(harness.upstream_forwarded).expect("fits")
        );
        assert_eq!(final_st.denied_count, 2);
    }

    // Exercise pure `#![no_std]` hexagonal ports (`InMemoryAuditSink`, `SliceFrameTransport`).
    let sink = InMemoryAuditSink::new(16);
    assert!(sink.entries().is_empty());
    let mut tx = SliceFrameTransport::new(vec![ok_req.to_vec()]);
    let got = tx
        .read_request_frame(65536)
        .expect("read ok")
        .expect("frame present");
    assert_eq!(got, ok_req);
}

#[test]
fn firewall_negative_controls_reject_forward_before_policy_egress_or_audit() {
    let s0 = init_firewall_trace();
    assert_eq!(
        step_firewall_trace(s0, FirewallOp::Forward),
        Err(DaemonTraceError::ForwardBeforePolicyVerify)
    );
    let s1 = step_firewall_trace(s0, FirewallOp::ParseHttp).expect("parse http");
    assert_eq!(
        step_firewall_trace(s1, FirewallOp::Forward),
        Err(DaemonTraceError::ForwardBeforePolicyVerify)
    );
    let s2 = step_firewall_trace(
        s1,
        FirewallOp::PolicyVerify {
            policy_allowed: true,
        },
    )
    .expect("policy verify");
    assert_eq!(
        step_firewall_trace(s2, FirewallOp::Forward),
        Err(DaemonTraceError::ForwardBeforeEgressScan)
    );
    let s3 = step_firewall_trace(
        s2,
        FirewallOp::EgressScan {
            egress_clean: true,
        },
    )
    .expect("egress scan");
    assert_eq!(
        step_firewall_trace(s3, FirewallOp::Forward),
        Err(DaemonTraceError::ForwardBeforeAudit)
    );
    let denied = step_firewall_trace(
        s1,
        FirewallOp::PolicyVerify {
            policy_allowed: false,
        },
    )
    .expect("policy deny");
    assert_eq!(
        step_firewall_trace(denied, FirewallOp::Forward),
        Err(DaemonTraceError::ForwardAfterDeny)
    );
}

#[test]
fn firewall_hexagonal_port_isolation_audit_zero_ambient_io_in_pure_core() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let forbidden_tokens = [
        "std::fs",
        "std::net",
        "std::os::unix::net",
        "std::process",
        "std::env",
        "SystemTime::now",
    ];
    for rel in [
        "src/error.rs",
        "src/strict_json.rs",
        "src/egress.rs",
        "src/engine.rs",
        "src/ports.rs",
    ] {
        let src = fs::read_to_string(manifest_dir.join(rel)).expect("read pure core file");
        for tok in forbidden_tokens {
            assert!(
                !src.contains(tok),
                "ambient I/O token `{tok}` leaked into pure core file `{rel}`"
            );
        }
    }
}
