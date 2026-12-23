#![forbid(unsafe_code)]
//! Explicit Hexagonal / FCIS ports for zero-POSIX operation of `noble-agent-firewall`.
//!
//! This module contains ZERO OS/POSIX I/O (no Unix sockets, filesystem, networking, subprocesses,
//! or path APIs), allowing the full fail-closed MCP firewall engine, BLAKE3 audit chain, and
//! `.npkg` policy admission pipeline to run in freestanding / `--no-default-features` contexts.

use alloc::{
    collections::VecDeque,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};

/// Hard upper bound on frames buffered in a [`SliceFrameTransport`].
pub const MAX_QUEUED_FRAMES: usize = 65_536;

/// Structured decision returned by a verified `.nssa` / `.npkg` v3 MCP ingress gatekeeper kernel
/// (`kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GatekeeperKernelVerdict {
    /// `0` = ALLOW, `-1` = E_LEN, `-2` = E_JSON_SYNTAX, `-3` = E_FORBIDDEN_CHAR,
    /// `-4` = E_TRAVERSAL, `-5` = E_METHOD_DENIED, `-6` = E_DUPLICATE_KEY.
    pub decision_code: i64,
    pub offending_offset: u64,
    pub matched_method: i64,
    pub scanned_bytes: u64,
}

impl GatekeeperKernelVerdict {
    pub const fn is_allowed(self) -> bool {
        self.decision_code == 0
    }
}

/// Zero-POSIX hexagonal port allowing [`crate::engine::FirewallEngine`] to delegate raw MCP wire
/// pre-screening directly to an admitted native `.npkg` v3 `mcp_json_egress_gatekeeper` kernel
/// before Rust JSON parsing.
pub trait GatekeeperKernelPort {
    fn inspect_mcp_wire(
        &self,
        raw_bytes: &[u8],
        min_len: u64,
        max_len: u64,
        max_depth: u64,
        flags: u64,
    ) -> Result<GatekeeperKernelVerdict, crate::error::FirewallError>;
}

/// Hexagonal port for appending and verifying BLAKE3-chained audit records.
pub trait AuditSinkPort {
    fn append_entry(&mut self, entry: crate::audit::AuditChainEntry)
        -> Result<(), crate::error::FirewallError>;

    fn entries(&self) -> &[crate::audit::AuditChainEntry];

    fn head_blake3(&self) -> &str;

    fn verify_chain(
        &self,
        expected_policy_blake3: &str,
        expected_npkg_blake3: Option<&str>,
    ) -> Result<crate::audit::VerifiedAuditChainReport, crate::error::FirewallError> {
        crate::audit::verify_audit_chain(
            self.entries(),
            expected_policy_blake3,
            expected_npkg_blake3,
        )
    }
}

/// Zero-POSIX bounded in-memory [`AuditSinkPort`] that fails closed on capacity overflow,
/// sequence/prev-hash breaks, policy/npkg digest drift, or 1-bit entry tampering.
pub struct InMemoryAuditSink {
    entries: Vec<crate::audit::AuditChainEntry>,
    head_blake3: String,
    next_seq: u64,
    max_entries: usize,
    observed_policy_blake3: Option<String>,
    observed_npkg_blake3: Option<String>,
}

impl InMemoryAuditSink {
    pub fn new(max_entries: usize) -> Self {
        let bounded = max_entries.clamp(1, crate::audit::MAX_IN_MEMORY_AUDIT_ENTRIES);
        Self {
            entries: Vec::with_capacity(bounded.min(256)),
            head_blake3: crate::audit::GENESIS_PREV_HASH_HEX.to_string(),
            next_seq: 0,
            max_entries: bounded,
            observed_policy_blake3: None,
            observed_npkg_blake3: None,
        }
    }

    pub const fn max_entries(&self) -> usize {
        self.max_entries
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn verify_entry_continuity(
        &self,
        entry: &crate::audit::AuditChainEntry,
    ) -> Result<String, crate::error::FirewallError> {
        let crate::audit::AuditChainEntry {
            ref schema,
            seq,
            direction,
            outcome,
            ref error_code,
            ref reason,
            ref method,
            ref tool_name,
            ref payload_blake3,
            ref policy_blake3,
            ref npkg_blake3,
            ref prev_entry_blake3,
            ref entry_blake3,
        } = *entry;

        if schema != crate::audit::AUDIT_CHAIN_SCHEMA || seq != self.next_seq {
            return Err(crate::error::FirewallError::new(
                crate::error::E_AUDIT_CHAIN_TAMPERED,
                format!("audit schema/seq mismatch (schema `{schema}`, seq {seq}, expected {})", self.next_seq),
            ));
        }
        if prev_entry_blake3 != &self.head_blake3 {
            return Err(crate::error::FirewallError::new(
                crate::error::E_AUDIT_CHAIN_TAMPERED,
                format!("audit prev_entry_blake3 `{prev_entry_blake3}` != head `{}`", self.head_blake3),
            ));
        }
        if self.observed_policy_blake3.as_deref().is_some_and(|p| p != policy_blake3)
            || self.observed_npkg_blake3.as_deref().is_some_and(|n| n != npkg_blake3)
        {
            return Err(crate::error::FirewallError::new(
                crate::error::E_AUDIT_CHAIN_TAMPERED,
                "audit policy_blake3 or npkg_blake3 drifted mid-chain",
            ));
        }
        let recomputed = crate::audit::compute_audit_entry_blake3(&crate::audit::AuditHashFields {
            schema,
            seq,
            direction,
            outcome,
            error_code,
            reason,
            method,
            tool_name,
            payload_blake3,
            policy_blake3,
            npkg_blake3,
            prev_entry_blake3,
        });
        if entry_blake3 != &recomputed {
            return Err(crate::error::FirewallError::new(
                crate::error::E_AUDIT_CHAIN_TAMPERED,
                format!("audit entry_blake3 `{entry_blake3}` != recomputed `{recomputed}`"),
            ));
        }
        Ok(recomputed)
    }
}

impl AuditSinkPort for InMemoryAuditSink {
    fn append_entry(
        &mut self,
        entry: crate::audit::AuditChainEntry,
    ) -> Result<(), crate::error::FirewallError> {
        if self.entries.len() >= self.max_entries {
            return Err(crate::error::FirewallError::new(
                crate::error::E_AUDIT_CAPACITY,
                format!("in-memory audit sink reached bounded capacity {}", self.max_entries),
            ));
        }
        let recomputed = self.verify_entry_continuity(&entry)?;
        if self.observed_policy_blake3.is_none() {
            self.observed_policy_blake3 = Some(entry.policy_blake3.clone());
        }
        if self.observed_npkg_blake3.is_none() {
            self.observed_npkg_blake3 = Some(entry.npkg_blake3.clone());
        }
        self.head_blake3 = recomputed;
        self.next_seq = self.next_seq.saturating_add(1);
        self.entries.push(entry);
        Ok(())
    }

    fn entries(&self) -> &[crate::audit::AuditChainEntry] {
        &self.entries
    }

    fn head_blake3(&self) -> &str {
        &self.head_blake3
    }
}

/// Hexagonal port for bounded JSON-RPC 2.0 request/response frame I/O.
pub trait RpcFrameTransportPort {
    fn read_request_frame(
        &mut self,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, crate::error::FirewallError>;

    fn write_response_frame(&mut self, frame: &[u8]) -> Result<(), crate::error::FirewallError>;
}

/// Zero-POSIX pure in-memory [`RpcFrameTransportPort`] with bounded queues and strict
/// frame-boundary preservation on oversized request rejection.
pub struct SliceFrameTransport {
    inbound: VecDeque<Vec<u8>>,
    outbound: Vec<Vec<u8>>,
    max_frames: usize,
}

impl SliceFrameTransport {
    pub fn new(inbound_frames: Vec<Vec<u8>>) -> Self {
        let mut queue =
            VecDeque::with_capacity(inbound_frames.len().min(MAX_QUEUED_FRAMES));
        for frame in inbound_frames.into_iter().take(MAX_QUEUED_FRAMES) {
            queue.push_back(frame);
        }
        Self { inbound: queue, outbound: Vec::new(), max_frames: MAX_QUEUED_FRAMES }
    }

    pub fn with_capacity(
        inbound_frames: Vec<Vec<u8>>,
        max_frames: usize,
    ) -> Result<Self, crate::error::FirewallError> {
        let bounded = max_frames.clamp(1, MAX_QUEUED_FRAMES);
        if inbound_frames.len() > bounded {
            return Err(crate::error::FirewallError::new(
                crate::error::E_TRANSPORT,
                format!("inbound frame count {} exceeds bounded cap {bounded}", inbound_frames.len()),
            ));
        }
        Ok(Self {
            inbound: VecDeque::from(inbound_frames),
            outbound: Vec::with_capacity(bounded.min(64)),
            max_frames: bounded,
        })
    }

    pub fn push_request_frame(&mut self, frame: Vec<u8>) -> Result<(), crate::error::FirewallError> {
        if self.inbound.len() >= self.max_frames {
            return Err(crate::error::FirewallError::new(
                crate::error::E_TRANSPORT,
                format!("inbound frame queue reached cap {}", self.max_frames),
            ));
        }
        self.inbound.push_back(frame);
        Ok(())
    }

    pub fn responses(&self) -> &[Vec<u8>] {
        &self.outbound
    }

    pub fn remaining_requests(&self) -> usize {
        self.inbound.len()
    }
}

impl RpcFrameTransportPort for SliceFrameTransport {
    fn read_request_frame(
        &mut self,
        max_bytes: usize,
    ) -> Result<Option<Vec<u8>>, crate::error::FirewallError> {
        let Some(frame) = self.inbound.pop_front() else {
            return Ok(None);
        };
        if frame.len() > max_bytes {
            return Err(crate::error::FirewallError::new(
                crate::error::E_PAYLOAD_TOO_LARGE,
                format!("request frame size {} B exceeds max {max_bytes} B", frame.len()),
            ));
        }
        Ok(Some(frame))
    }

    fn write_response_frame(&mut self, frame: &[u8]) -> Result<(), crate::error::FirewallError> {
        if self.outbound.len() >= self.max_frames {
            return Err(crate::error::FirewallError::new(
                crate::error::E_TRANSPORT,
                format!("outbound frame buffer reached cap {}", self.max_frames),
            ));
        }
        self.outbound.push(frame.to_vec());
        Ok(())
    }
}

/// Hexagonal port supplying raw policy JSON bytes, `.npkg` container bytes, and optional
/// cryptographic authentication material without touching any filesystem.
pub trait PolicyBundleSourcePort {
    fn policy_json_bytes(&self) -> Result<&[u8], crate::error::FirewallError>;
    fn npkg_bytes(&self) -> Result<&[u8], crate::error::FirewallError>;
    fn auth_mode(&self) -> Option<&crate::policy::PolicyAuthMode>;
}

/// Zero-POSIX in-memory [`PolicyBundleSourcePort`].
pub struct InMemoryPolicySource {
    policy_json: Vec<u8>,
    npkg_bytes: Vec<u8>,
    auth_mode: Option<crate::policy::PolicyAuthMode>,
}

impl InMemoryPolicySource {
    pub fn new(
        policy_json: Vec<u8>,
        npkg_bytes: Vec<u8>,
        auth_mode: Option<crate::policy::PolicyAuthMode>,
    ) -> Self {
        Self { policy_json, npkg_bytes, auth_mode }
    }
}

impl PolicyBundleSourcePort for InMemoryPolicySource {
    fn policy_json_bytes(&self) -> Result<&[u8], crate::error::FirewallError> {
        Ok(&self.policy_json)
    }

    fn npkg_bytes(&self) -> Result<&[u8], crate::error::FirewallError> {
        Ok(&self.npkg_bytes)
    }

    fn auth_mode(&self) -> Option<&crate::policy::PolicyAuthMode> {
        self.auth_mode.as_ref()
    }
}

/// Admit a [`crate::policy::VerifiedPolicyBundle`] purely from a [`PolicyBundleSourcePort`]
/// with zero filesystem or OS access, failing closed if auth material is absent or verification fails.
pub fn admit_policy_bundle_from_port<S: PolicyBundleSourcePort>(
    source: &S,
) -> Result<crate::policy::VerifiedPolicyBundle, crate::error::FirewallError> {
    let auth = source.auth_mode().ok_or_else(|| {
        crate::error::FirewallError::new(
            crate::error::E_POLICY_UNVERIFIED,
            "policy bundle source missing cryptographic auth material (fail-closed)",
        )
    })?;
    let policy = crate::policy::parse_firewall_policy_json(source.policy_json_bytes()?)?;
    crate::policy::authenticate_policy_bundle_bytes(source.npkg_bytes()?, policy, auth)
}

/// Pure, deterministic, zero-POSIX turn runner driving [`crate::engine::FirewallEngine`] over
/// [`RpcFrameTransportPort`] + [`AuditSinkPort`] + an upstream callback.
pub fn run_proxy_over_ports<T, A, F>(
    engine: &mut crate::engine::FirewallEngine,
    transport: &mut T,
    audit_sink: &mut A,
    mut upstream: F,
) -> Result<usize, crate::error::FirewallError>
where
    T: RpcFrameTransportPort,
    A: AuditSinkPort,
    F: FnMut(&crate::engine::ValidatedMcpRequest) -> Result<Vec<u8>, crate::error::FirewallError>,
{
    let max_payload = engine.bundle().policy().max_payload_bytes();
    let mut processed: usize = 0;

    loop {
        let prev_audit_len = engine.audit_entries().len();
        let turn = match transport.read_request_frame(max_payload) {
            Ok(None) => break,
            Ok(Some(raw_frame)) => engine.proxy_single_request(&raw_frame, |req| upstream(req))?,
            Err(err) if err.code() == crate::error::E_PAYLOAD_TOO_LARGE => {
                let oversized = vec![b' '; max_payload.saturating_add(1)];
                engine.proxy_single_request(&oversized, |req| upstream(req))?
            }
            Err(err) => return Err(err),
        };
        for entry in &engine.audit_entries()[prev_audit_len..] {
            audit_sink.append_entry(entry.clone())?;
        }
        transport.write_response_frame(&turn.response_json_bytes)?;
        processed = processed.saturating_add(1);
    }

    Ok(processed)
}
