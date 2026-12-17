#![forbid(unsafe_code)]
//! Real Fleet Dogfooding Policy Bridge (`kiln` / `lattice` / `mneme` / `vein`) for
//! `noble-agent-firewall`.
//!
//! Pure `#![no_std] + alloc` FCIS core (zero ambient filesystem, network, subprocess,
//! environment, or wall-clock I/O) enforcing:
//! - `.npkg` SP 800-208 LMS / HSS / keyless pinned-spec policy admission with explicit
//!   `DEV_CI_LMS_PUBKEY_BLAKE3` production dev-key rejection (`E_FLEET_DEV_KEY_FORBIDDEN`).
//! - Closed [`FleetToolKind`] & [`FleetToolAction`] enums with ZERO wildcard catch-alls.
//! - Verus-verified `noble_pcc_core::tcb_parsers::strict_json_core::validate_strict_json_document`
//!   argument validation BEFORE `serde_json` deserialization.
//! - Verus-verified `noble_pcc_core::daemon_shell_trace_core` crash-safe effect-trace refinement
//!   (`ParseHttp -> PolicyVerify -> EgressScan -> AuditAppend -> Forward`).
//! - Per-tool domain allowlists across `kiln`, `lattice`, `mneme`, and `vein`, plus universal
//!   shell metacharacter injection, `\uXXXX` traversal smuggling, host-path, and secret-leak
//!   defenses.
//! - BLAKE3 hash-chained tamper-evident audit receipts (`AuditLogChain` + `verify_audit_chain`).

use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};

use noble_pcc_core::daemon_shell_trace_core::{
    init_firewall_trace, step_firewall_trace, verify_firewall_trace, DaemonTraceError, FirewallOp,
    FirewallStage, FirewallTraceState,
};
use noble_pcc_core::tcb_parsers::strict_json_core::{
    decode_hex_nibble, validate_strict_json_document, StrictJsonCoreError, STRICT_JSON_MAX_DEPTH,
};
#[cfg(feature = "posix-host")]
use noble_verify_core::npkg_v3_core::is_dev_ci_lms_pubkey_bytes;
use noble_verify_core::npkg_v3_core::{is_dev_ci_hss_pubkey, is_dev_ci_lms_pubkey};
use serde::Serialize;

use crate::audit::{
    verify_audit_chain, AuditChainEntry, AuditDirection, AuditLogChain, AuditOutcome,
    VerifiedAuditChainReport, MAX_IN_MEMORY_AUDIT_ENTRIES,
};
use crate::egress::{scan_egress_value, HostPathFilter};
use crate::error::{FirewallError, E_DUPLICATE_JSON_KEY, E_PAYLOAD_TOO_LARGE, E_POLICY_INVALID};
use crate::policy::{
    authenticate_policy_bundle_bytes_with_requirement, FirewallPolicy, PolicyAuthMode,
    PolicyPinRequirement, VerifiedPolicyBundle,
};

/// Hard cap on raw fleet tool JSON argument bytes (`256 KiB`).
pub const MAX_FLEET_ARG_BYTES: usize = 256 * 1024;
/// Hard cap on recorded Verus effect-trace operations per gate instance.
pub const MAX_FLEET_TRACE_OPS: usize = 65_536;
/// Hardened Kiln lease caps (minutes).
pub const KILN_MAX_WHOLE_REPO_LEASE_MIN: u32 = 20;
pub const KILN_MAX_SYSTEM_LEASE_MIN: u32 = 30;
pub const KILN_MAX_NARROW_LEASE_MIN: u32 = 240;
/// Maximum JSON tree nodes inspected during iterative string/path/shell scanning.
const MAX_FLEET_SCAN_NODES: usize = 16_384;

pub const E_FLEET_DEV_KEY_FORBIDDEN: &str = "E_FLEET_DEV_KEY_FORBIDDEN";
pub const E_FLEET_POLICY_UNVERIFIED: &str = "E_FLEET_POLICY_UNVERIFIED";
pub const E_FLEET_STRICT_JSON: &str = "E_FLEET_STRICT_JSON";
pub const E_FLEET_UNKNOWN_TOOL: &str = "E_FLEET_UNKNOWN_TOOL";
pub const E_FLEET_TOOL_NOT_IN_POLICY: &str = "E_FLEET_TOOL_NOT_IN_POLICY";
pub const E_FLEET_SCOPE_FORBIDDEN: &str = "E_FLEET_SCOPE_FORBIDDEN";
pub const E_FLEET_DESTRUCTIVE_FORBIDDEN: &str = "E_FLEET_DESTRUCTIVE_FORBIDDEN";
pub const E_FLEET_EFFECT_GRANT_REQUIRED: &str = "E_FLEET_EFFECT_GRANT_REQUIRED";
pub const E_FLEET_UNVERIFIED_ACCEPT_FORBIDDEN: &str = "E_FLEET_UNVERIFIED_ACCEPT_FORBIDDEN";
pub const E_FLEET_SHELL_INJECTION: &str = "E_FLEET_SHELL_INJECTION";
pub const E_FLEET_PATH_TRAVERSAL: &str = "E_FLEET_PATH_TRAVERSAL";
pub const E_FLEET_TRACE_VIOLATION: &str = "E_FLEET_TRACE_VIOLATION";
pub const E_FLEET_SECRET_LEAK: &str = "E_FLEET_SECRET_LEAK";
pub const E_FLEET_HOST_PATH_FORBIDDEN: &str = "E_FLEET_HOST_PATH_FORBIDDEN";
pub const E_FLEET_INVALID_ARGS: &str = "E_FLEET_INVALID_ARGS";

/// Closed enum classifying the 4 real fleet tool families (ZERO wildcard catch-alls).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FleetToolKind {
    Kiln,
    Lattice,
    Mneme,
    Vein,
}

impl FleetToolKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Kiln => "kiln",
            Self::Lattice => "lattice",
            Self::Mneme => "mneme",
            Self::Vein => "vein",
        }
    }
}

/// Closed action enum for `kiln` claim-authority tool calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum KilnAction {
    Claim,
    Renew,
    Touched,
    Release,
    Handoff,
    Status,
    Widen,
    Narrow,
}

/// Closed action enum for `lattice` DAG orchestration tool calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LatticeAction {
    Init,
    Import,
    AuthorityInspect,
    Run,
    Status,
    Inspect,
}

/// Closed action enum for `mneme` engineering-memory vault tool calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MnemeAction {
    Recall,
    DocumentImport,
    Accept,
    Search,
    NoteCreate,
}

/// Closed action enum for `vein` workspace/graph tool calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum VeinAction {
    Inspect,
    Query,
    Verify,
    Sync,
    Prune,
}

/// Closed union of all governed fleet MCP/CLI tool actions (ZERO wildcard catch-alls).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FleetToolAction {
    Kiln(KilnAction),
    Lattice(LatticeAction),
    Mneme(MnemeAction),
    Vein(VeinAction),
}

impl FleetToolAction {
    pub const fn kind(self) -> FleetToolKind {
        match self {
            Self::Kiln(_) => FleetToolKind::Kiln,
            Self::Lattice(_) => FleetToolKind::Lattice,
            Self::Mneme(_) => FleetToolKind::Mneme,
            Self::Vein(_) => FleetToolKind::Vein,
        }
    }

    pub fn parse_tool_name(name: &str) -> Result<Self, FirewallError> {
        match name {
            "kiln_claim" | "kiln.claim" => Ok(Self::Kiln(KilnAction::Claim)),
            "kiln_renew" | "kiln.renew" => Ok(Self::Kiln(KilnAction::Renew)),
            "kiln_touched" | "kiln.touched" => Ok(Self::Kiln(KilnAction::Touched)),
            "kiln_release" | "kiln.release" => Ok(Self::Kiln(KilnAction::Release)),
            "kiln_handoff" | "kiln.handoff" => Ok(Self::Kiln(KilnAction::Handoff)),
            "kiln_status" | "kiln.status" => Ok(Self::Kiln(KilnAction::Status)),
            "kiln_widen" | "kiln.widen" => Ok(Self::Kiln(KilnAction::Widen)),
            "kiln_narrow" | "kiln.narrow" => Ok(Self::Kiln(KilnAction::Narrow)),
            "lattice_init" | "lattice.init" => Ok(Self::Lattice(LatticeAction::Init)),
            "lattice_import" | "lattice.import" => Ok(Self::Lattice(LatticeAction::Import)),
            "lattice_authority_inspect" | "lattice.authority_inspect" => {
                Ok(Self::Lattice(LatticeAction::AuthorityInspect))
            }
            "lattice_run" | "lattice.run" => Ok(Self::Lattice(LatticeAction::Run)),
            "lattice_status" | "lattice.status" => Ok(Self::Lattice(LatticeAction::Status)),
            "lattice_inspect" | "lattice.inspect" => Ok(Self::Lattice(LatticeAction::Inspect)),
            "mneme_recall" | "mneme.recall" => Ok(Self::Mneme(MnemeAction::Recall)),
            "mneme_document_import" | "mneme.document_import" => {
                Ok(Self::Mneme(MnemeAction::DocumentImport))
            }
            "mneme_accept" | "mneme.accept" => Ok(Self::Mneme(MnemeAction::Accept)),
            "mneme_search" | "mneme.search" => Ok(Self::Mneme(MnemeAction::Search)),
            "mneme_note_create" | "mneme.note_create" => Ok(Self::Mneme(MnemeAction::NoteCreate)),
            "vein_inspect" | "vein.inspect" => Ok(Self::Vein(VeinAction::Inspect)),
            "vein_query" | "vein.query" => Ok(Self::Vein(VeinAction::Query)),
            "vein_verify" | "vein.verify" => Ok(Self::Vein(VeinAction::Verify)),
            "vein_sync" | "vein.sync" => Ok(Self::Vein(VeinAction::Sync)),
            "vein_prune" | "vein.prune" => Ok(Self::Vein(VeinAction::Prune)),
            _ => Err(FirewallError::new(
                E_FLEET_UNKNOWN_TOOL,
                format!("unknown or ungoverned fleet tool `{name}`"),
            )),
        }
    }
}

/// Explicit fleet policy allowlist and safety bounds governing `kiln`/`lattice`/`mneme`/`vein`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FleetPolicyRules {
    pub allowed_repos: BTreeSet<String>,
    pub allowed_path_prefixes: Vec<String>,
    pub allow_destructive_actions: bool,
    pub require_lattice_effect_grant: bool,
    pub require_mneme_verified_receipt: bool,
    pub max_kiln_lease_minutes: u32,
    pub max_arg_bytes: usize,
    pub max_audit_entries: usize,
}

impl FleetPolicyRules {
    /// Strict production ruleset enforcing narrow claims, explicit Lattice effect grants,
    /// verified Mneme receipts, and zero destructive actions by default.
    pub fn strict_production(
        allowed_repos: Vec<String>,
        allowed_path_prefixes: Vec<String>,
    ) -> Result<Self, FirewallError> {
        let rules = Self {
            allowed_repos: allowed_repos.into_iter().collect(),
            allowed_path_prefixes,
            allow_destructive_actions: false,
            require_lattice_effect_grant: true,
            require_mneme_verified_receipt: true,
            max_kiln_lease_minutes: KILN_MAX_NARROW_LEASE_MIN,
            max_arg_bytes: MAX_FLEET_ARG_BYTES,
            max_audit_entries: MAX_IN_MEMORY_AUDIT_ENTRIES,
        };
        rules.validate()?;
        Ok(rules)
    }

    pub fn validate(&self) -> Result<(), FirewallError> {
        let Self {
            allowed_repos,
            allowed_path_prefixes,
            allow_destructive_actions: _,
            require_lattice_effect_grant: _,
            require_mneme_verified_receipt: _,
            max_kiln_lease_minutes,
            max_arg_bytes,
            max_audit_entries,
        } = self;

        if allowed_repos.is_empty() {
            return Err(FirewallError::new(
                E_POLICY_INVALID,
                "FleetPolicyRules.allowed_repos cannot be empty",
            ));
        }
        for repo in allowed_repos {
            if !is_valid_repo_slug(repo) {
                return Err(FirewallError::new(
                    E_POLICY_INVALID,
                    format!("invalid allowed_repos entry `{repo}` (expected `owner/repo`)"),
                ));
            }
        }
        if allowed_path_prefixes.is_empty() {
            return Err(FirewallError::new(
                E_POLICY_INVALID,
                "FleetPolicyRules.allowed_path_prefixes cannot be empty",
            ));
        }
        for pfx in allowed_path_prefixes {
            if pfx.is_empty()
                || pfx.starts_with('/')
                || pfx.contains("..")
                || has_shell_metachar(pfx)
            {
                return Err(FirewallError::new(
                    E_POLICY_INVALID,
                    format!("invalid allowed_path_prefixes entry `{pfx}`"),
                ));
            }
        }
        if *max_kiln_lease_minutes == 0 || *max_kiln_lease_minutes > KILN_MAX_NARROW_LEASE_MIN {
            return Err(FirewallError::new(
                E_POLICY_INVALID,
                format!(
                    "max_kiln_lease_minutes {max_kiln_lease_minutes} must be in 1..={KILN_MAX_NARROW_LEASE_MIN}"
                ),
            ));
        }
        if *max_arg_bytes < 64 || *max_arg_bytes > MAX_FLEET_ARG_BYTES {
            return Err(FirewallError::new(
                E_POLICY_INVALID,
                format!("max_arg_bytes {max_arg_bytes} must be in 64..={MAX_FLEET_ARG_BYTES}"),
            ));
        }
        if *max_audit_entries == 0 || *max_audit_entries > MAX_IN_MEMORY_AUDIT_ENTRIES {
            return Err(FirewallError::new(
                E_POLICY_INVALID,
                format!(
                    "max_audit_entries {max_audit_entries} must be in 1..={MAX_IN_MEMORY_AUDIT_ENTRIES}"
                ),
            ));
        }
        Ok(())
    }

    fn path_matches_allowed_prefix(&self, rel_path: &str) -> bool {
        self.allowed_path_prefixes
            .iter()
            .any(|pfx| rel_path == pfx.trim_end_matches('/') || rel_path.starts_with(pfx.as_str()))
    }
}

/// Sealed, private-constructor audit receipt minted SOLELY by [`FleetToolPolicyGate`]
/// (`Serialize` ONLY, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedFleetToolDecision {
    seq: u64,
    tool_kind: Option<FleetToolKind>,
    action: Option<FleetToolAction>,
    tool_name: String,
    allowed: bool,
    error_code: String,
    reason: String,
    payload_blake3: String,
    policy_blake3: String,
    npkg_blake3: String,
    audit_entry_blake3: String,
    audit_head_blake3: String,
    trace_stage_label: String,
    forwarded_count: u64,
    audited_forwarded_count: u64,
    denied_count: u64,
}

impl VerifiedFleetToolDecision {
    pub const fn seq(&self) -> u64 {
        self.seq
    }
    pub const fn tool_kind(&self) -> Option<FleetToolKind> {
        self.tool_kind
    }
    pub const fn action(&self) -> Option<FleetToolAction> {
        self.action
    }
    pub fn tool_name(&self) -> &str {
        &self.tool_name
    }
    pub const fn is_allowed(&self) -> bool {
        self.allowed
    }
    pub fn error_code(&self) -> &str {
        &self.error_code
    }
    pub fn reason(&self) -> &str {
        &self.reason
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
    pub fn audit_head_blake3(&self) -> &str {
        &self.audit_head_blake3
    }
    pub fn trace_stage_label(&self) -> &str {
        &self.trace_stage_label
    }
    pub const fn forwarded_count(&self) -> u64 {
        self.forwarded_count
    }
    pub const fn audited_forwarded_count(&self) -> u64 {
        self.audited_forwarded_count
    }
    pub const fn denied_count(&self) -> u64 {
        self.denied_count
    }
}

/// Fail-closed Fleet Dogfooding Policy Gate across `kiln`, `lattice`, `mneme`, and `vein`.
///
/// Cannot be constructed without passing `.npkg` cryptographic admission AND the
/// `DEV_CI_LMS_PUBKEY_BLAKE3` production dev-key firewall.
pub struct FleetToolPolicyGate {
    bundle: VerifiedPolicyBundle,
    rules: FleetPolicyRules,
    audit: AuditLogChain,
    trace_state: FirewallTraceState,
    trace_ops: Vec<FirewallOp>,
}

/// Rejects `DEV_CI_LMS_PUBKEY_BLAKE3` fail-closed across EVERY [`PolicyAuthMode`] variant
/// (exhaustive match, ZERO wildcard catch-alls).
pub fn enforce_fleet_dev_key_firewall(auth_mode: &PolicyAuthMode) -> Result<(), FirewallError> {
    match auth_mode {
        PolicyAuthMode::KeylessBlake3Pin {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => Ok(()),
        PolicyAuthMode::PinnedLmsSignature {
            pubkey,
            signature: _,
        } => {
            if is_dev_ci_lms_pubkey(pubkey) {
                return Err(FirewallError::new(
                    E_FLEET_DEV_KEY_FORBIDDEN,
                    "DEV_CI_LMS_PUBKEY_BLAKE3 is forbidden for FleetToolPolicyGate admission",
                ));
            }
            Ok(())
        }
        PolicyAuthMode::PinnedHssSignature {
            pubkey,
            signature: _,
        } => {
            if is_dev_ci_hss_pubkey(pubkey) {
                return Err(FirewallError::new(
                    E_FLEET_DEV_KEY_FORBIDDEN,
                    "DEV_CI_LMS_PUBKEY_BLAKE3 HSS root key is forbidden for FleetToolPolicyGate admission",
                ));
            }
            Ok(())
        }
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::LmsPubkey(pubkey) => {
            if is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes()) {
                return Err(FirewallError::new(
                    E_FLEET_DEV_KEY_FORBIDDEN,
                    "DEV_CI_LMS_PUBKEY_BLAKE3 is forbidden for FleetToolPolicyGate admission",
                ));
            }
            Ok(())
        }
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::PinnedSpecZeroKey(_) => Ok(()),
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::LmsPubkeyAndPinnedSpec {
            pubkey,
            pinned_specs: _,
        } => {
            if is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes()) {
                return Err(FirewallError::new(
                    E_FLEET_DEV_KEY_FORBIDDEN,
                    "DEV_CI_LMS_PUBKEY_BLAKE3 is forbidden for FleetToolPolicyGate admission",
                ));
            }
            Ok(())
        }
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::ExecdLibraryAdmit {
            socket_path: _,
            expected_npkg_blake3_hex: _,
        } => Ok(()),
    }
}

impl FleetToolPolicyGate {
    /// Authenticate a `.npkg` gatekeeper bundle + `FirewallPolicy` under strict dev-key
    /// firewall + SP 800-208 LMS/HSS/keyless-pin verification, and construct a sealed
    /// [`FleetToolPolicyGate`].
    pub fn admit_from_bytes(
        npkg_bytes: &[u8],
        policy: FirewallPolicy,
        auth_mode: &PolicyAuthMode,
        expected_policy_blake3: Option<&str>,
        pin_requirement: PolicyPinRequirement,
        rules: FleetPolicyRules,
    ) -> Result<Self, FirewallError> {
        rules.validate()?;
        enforce_fleet_dev_key_firewall(auth_mode)?;
        let bundle = authenticate_policy_bundle_bytes_with_requirement(
            npkg_bytes,
            policy,
            auth_mode,
            expected_policy_blake3,
            pin_requirement,
        )?;
        Ok(Self::from_verified_bundle(bundle, rules))
    }

    /// Construct from an already-sealed [`VerifiedPolicyBundle`] (note: callers using
    /// [`Self::admit_from_bytes`] automatically enforce [`enforce_fleet_dev_key_firewall`]).
    pub fn from_verified_bundle(bundle: VerifiedPolicyBundle, rules: FleetPolicyRules) -> Self {
        let cap = rules.max_audit_entries;
        Self {
            bundle,
            rules,
            audit: AuditLogChain::new_in_memory(cap),
            trace_state: init_firewall_trace(),
            trace_ops: Vec::with_capacity(64),
        }
    }

    pub fn bundle(&self) -> &VerifiedPolicyBundle {
        &self.bundle
    }

    pub fn rules(&self) -> &FleetPolicyRules {
        &self.rules
    }

    pub fn audit_entries(&self) -> &[AuditChainEntry] {
        self.audit.entries()
    }

    pub fn audit_head_blake3(&self) -> &str {
        self.audit.head_blake3()
    }

    pub const fn trace_state(&self) -> FirewallTraceState {
        self.trace_state
    }

    pub fn trace_ops(&self) -> &[FirewallOp] {
        &self.trace_ops
    }

    /// Verify the entire recorded Verus `daemon_shell_trace_core` effect trace from initial
    /// state, proving zero unauthenticated/unaudited forwards across every turn and crash.
    pub fn verify_effect_trace(&self) -> Result<FirewallTraceState, FirewallError> {
        let verified = verify_firewall_trace(&self.trace_ops).map_err(map_trace_err)?;
        if verified.unauthenticated_forward
            || verified.forwarded_count != verified.audited_forwarded_count
        {
            return Err(FirewallError::new(
                E_FLEET_TRACE_VIOLATION,
                "Verus firewall effect trace invariant violated",
            ));
        }
        Ok(verified)
    }

    /// Verify the entire BLAKE3 hash-chained audit log against the admitted policy & `.npkg`.
    pub fn verify_audit_chain(&self) -> Result<VerifiedAuditChainReport, FirewallError> {
        verify_audit_chain(
            self.audit.entries(),
            self.bundle.policy_blake3(),
            Some(self.bundle.npkg_blake3()),
        )
    }

    /// Record a crash boundary into the Verus `daemon_shell_trace_core` state machine so callers
    /// can test and prove crash-safe recovery at every boundary.
    pub fn record_crash_boundary(&mut self) -> Result<FirewallTraceState, FirewallError> {
        self.apply_trace_op(FirewallOp::Crash)
    }

    /// Evaluate and gate a real fleet MCP/CLI tool call (`kiln`, `lattice`, `mneme`, `vein`),
    /// running the full Verus-verified `ParseHttp -> PolicyVerify -> EgressScan -> AuditAppend -> Forward`
    /// pipeline and appending a tamper-evident BLAKE3 audit entry on EVERY allow or deny decision.
    pub fn evaluate_tool_call(
        &mut self,
        tool_name: &str,
        raw_args_json: &[u8],
    ) -> Result<VerifiedFleetToolDecision, FirewallError> {
        self.evaluate_tool_call_with_crash_hook(tool_name, raw_args_json, None)
    }

    /// Evaluate a tool call with an optional crash-injection step (`Some(0..=5)`) to test
    /// Verus crash-safe effect-trace refinement across every single boundary.
    pub fn evaluate_tool_call_with_crash_hook(
        &mut self,
        tool_name: &str,
        raw_args_json: &[u8],
        crash_at_step: Option<u8>,
    ) -> Result<VerifiedFleetToolDecision, FirewallError> {
        let payload_blake3 = blake3::hash(raw_args_json).to_hex().to_string();

        if crash_at_step == Some(0) {
            let _ = self.apply_trace_op(FirewallOp::Crash)?;
            return Err(FirewallError::new(
                E_FLEET_TRACE_VIOLATION,
                "injected crash at step 0 before ParseHttp (zero forward)",
            ));
        }

        // Step 1: ParseHttp + Verus strict_json_core validation + `\uXXXX` smuggling scan.
        let _ = self.apply_trace_op(FirewallOp::ParseHttp)?;
        let parsed_val = match self.parse_and_validate_raw_args(raw_args_json) {
            Ok(v) => v,
            Err(err) => {
                let _ = self.apply_trace_op(FirewallOp::PolicyVerify {
                    policy_allowed: false,
                })?;
                return self.record_deny_decision(
                    None,
                    None,
                    tool_name,
                    &payload_blake3,
                    err.code(),
                    err.message(),
                );
            }
        };
        if crash_at_step == Some(1) {
            let _ = self.apply_trace_op(FirewallOp::Crash)?;
            return Err(FirewallError::new(
                E_FLEET_TRACE_VIOLATION,
                "injected crash at step 1 after ParseHttp (zero forward)",
            ));
        }

        // Step 2: PolicyVerify (closed FleetToolAction + `.npkg` policy + per-tool allowlists).
        let (action, policy_res) = match FleetToolAction::parse_tool_name(tool_name) {
            Ok(act) => {
                let res = self.check_tool_policy(tool_name, act, &parsed_val);
                (Some(act), res)
            }
            Err(err) => (None, Err(err)),
        };

        if let Err(err) = policy_res {
            let _ = self.apply_trace_op(FirewallOp::PolicyVerify {
                policy_allowed: false,
            })?;
            return self.record_deny_decision(
                action.map(FleetToolAction::kind),
                action,
                tool_name,
                &payload_blake3,
                err.code(),
                err.message(),
            );
        }
        let Some(act) = action else {
            let _ = self.apply_trace_op(FirewallOp::PolicyVerify {
                policy_allowed: false,
            })?;
            return self.record_deny_decision(
                None,
                None,
                tool_name,
                &payload_blake3,
                E_FLEET_UNKNOWN_TOOL,
                "missing parsed tool action",
            );
        };

        let _ = self.apply_trace_op(FirewallOp::PolicyVerify {
            policy_allowed: true,
        })?;
        if crash_at_step == Some(2) {
            let _ = self.apply_trace_op(FirewallOp::Crash)?;
            return Err(FirewallError::new(
                E_FLEET_TRACE_VIOLATION,
                "injected crash at step 2 after PolicyVerify (zero forward)",
            ));
        }

        // Step 3: EgressScan via real `noble_agent_firewall::egress::scan_egress_value`.
        let egress_res = scan_egress_value(
            &parsed_val,
            self.bundle.policy().extra_blocked_egress_substrings(),
            HostPathFilter::BlockSensitiveHostPaths,
            self.bundle.policy().max_json_depth(),
        );
        if let Err(err) = egress_res {
            let _ = self.apply_trace_op(FirewallOp::EgressScan {
                egress_clean: false,
            })?;
            return self.record_deny_decision(
                Some(act.kind()),
                Some(act),
                tool_name,
                &payload_blake3,
                E_FLEET_SECRET_LEAK,
                err.message(),
            );
        }
        let _ = self.apply_trace_op(FirewallOp::EgressScan { egress_clean: true })?;
        if crash_at_step == Some(3) {
            let _ = self.apply_trace_op(FirewallOp::Crash)?;
            return Err(FirewallError::new(
                E_FLEET_TRACE_VIOLATION,
                "injected crash at step 3 after EgressScan (zero forward)",
            ));
        }

        // Step 4: AuditAppend MUST precede Forward (enforced by Verus daemon_shell_trace_core!).
        let entry = self.audit.append(
            AuditDirection::IngressRequest,
            AuditOutcome::Allow,
            "OK",
            "fleet tool policy & Verus trace verified",
            act.kind().as_str(),
            tool_name,
            &payload_blake3,
            self.bundle.policy_blake3(),
            self.bundle.npkg_blake3(),
        )?;
        let _ = self.apply_trace_op(FirewallOp::AuditAppend)?;
        if crash_at_step == Some(4) {
            let _ = self.apply_trace_op(FirewallOp::Crash)?;
            return Err(FirewallError::new(
                E_FLEET_TRACE_VIOLATION,
                "injected crash at step 4 after AuditAppend (zero forward)",
            ));
        }

        // Step 5: Forward (authorized & audited).
        let final_state = self.apply_trace_op(FirewallOp::Forward)?;
        if crash_at_step == Some(5) {
            let _ = self.apply_trace_op(FirewallOp::Crash)?;
        }

        Ok(VerifiedFleetToolDecision {
            seq: entry.seq,
            tool_kind: Some(act.kind()),
            action: Some(act),
            tool_name: tool_name.to_string(),
            allowed: true,
            error_code: "OK".to_string(),
            reason: "fleet tool call admitted".to_string(),
            payload_blake3,
            policy_blake3: self.bundle.policy_blake3().to_string(),
            npkg_blake3: self.bundle.npkg_blake3().to_string(),
            audit_entry_blake3: entry.entry_blake3,
            audit_head_blake3: self.audit.head_blake3().to_string(),
            trace_stage_label: stage_label(final_state.stage).to_string(),
            forwarded_count: final_state.forwarded_count,
            audited_forwarded_count: final_state.audited_forwarded_count,
            denied_count: final_state.denied_count,
        })
    }

    fn record_deny_decision(
        &mut self,
        tool_kind: Option<FleetToolKind>,
        action: Option<FleetToolAction>,
        tool_name: &str,
        payload_blake3: &str,
        error_code: &str,
        reason: &str,
    ) -> Result<VerifiedFleetToolDecision, FirewallError> {
        let method_label = match tool_kind {
            Some(k) => k.as_str(),
            None => "unknown_fleet",
        };
        let entry = self.audit.append(
            AuditDirection::IngressRequest,
            AuditOutcome::Deny,
            error_code,
            reason,
            method_label,
            tool_name,
            payload_blake3,
            self.bundle.policy_blake3(),
            self.bundle.npkg_blake3(),
        )?;
        let st = self.apply_trace_op(FirewallOp::AuditAppend)?;
        Ok(VerifiedFleetToolDecision {
            seq: entry.seq,
            tool_kind,
            action,
            tool_name: tool_name.to_string(),
            allowed: false,
            error_code: error_code.to_string(),
            reason: reason.to_string(),
            payload_blake3: payload_blake3.to_string(),
            policy_blake3: self.bundle.policy_blake3().to_string(),
            npkg_blake3: self.bundle.npkg_blake3().to_string(),
            audit_entry_blake3: entry.entry_blake3,
            audit_head_blake3: self.audit.head_blake3().to_string(),
            trace_stage_label: stage_label(st.stage).to_string(),
            forwarded_count: st.forwarded_count,
            audited_forwarded_count: st.audited_forwarded_count,
            denied_count: st.denied_count,
        })
    }

    fn apply_trace_op(&mut self, op: FirewallOp) -> Result<FirewallTraceState, FirewallError> {
        if self.trace_ops.len() >= MAX_FLEET_TRACE_OPS {
            return Err(FirewallError::new(
                E_FLEET_TRACE_VIOLATION,
                format!("trace_ops reached bounded limit {MAX_FLEET_TRACE_OPS}"),
            ));
        }
        let next = step_firewall_trace(self.trace_state, op).map_err(map_trace_err)?;
        self.trace_state = next;
        self.trace_ops.push(op);
        Ok(next)
    }

    fn parse_and_validate_raw_args(
        &self,
        raw_args_json: &[u8],
    ) -> Result<serde_json::Value, FirewallError> {
        let size_limit = self
            .rules
            .max_arg_bytes
            .min(self.bundle.policy().max_payload_bytes());
        if raw_args_json.len() > size_limit {
            return Err(FirewallError::new(
                E_PAYLOAD_TOO_LARGE,
                format!(
                    "fleet tool arguments {} B exceed max {size_limit} B",
                    raw_args_json.len()
                ),
            ));
        }

        // Verus-verified strict RFC 8259 validation BEFORE serde_json deserialization!
        let max_depth = self
            .bundle
            .policy()
            .max_json_depth()
            .min(STRICT_JSON_MAX_DEPTH);
        validate_strict_json_document(raw_args_json, max_depth).map_err(map_strict_json_err)?;

        // Scan raw JSON bytes for obfuscated `\uXXXX` traversal / shell-metacharacter smuggling.
        reject_obfuscated_unicode_escapes(raw_args_json)?;

        let val: serde_json::Value = serde_json::from_slice(raw_args_json).map_err(|e| {
            FirewallError::new(E_FLEET_STRICT_JSON, format!("JSON decode failed: {e}"))
        })?;
        if !val.is_object() {
            return Err(FirewallError::new(
                E_FLEET_STRICT_JSON,
                "fleet tool arguments root must be a JSON object",
            ));
        }

        // Universal iterative check across all decoded strings for traversal & shell metacharacters.
        scan_decoded_args_tree(&val, max_depth)?;
        Ok(val)
    }

    fn check_tool_policy(
        &self,
        tool_name: &str,
        action: FleetToolAction,
        parsed: &serde_json::Value,
    ) -> Result<(), FirewallError> {
        if !self.bundle.policy().is_tool_allowed(tool_name) {
            return Err(FirewallError::new(
                E_FLEET_TOOL_NOT_IN_POLICY,
                format!("tool `{tool_name}` is not permitted by authenticated .npkg FirewallPolicy"),
            ));
        }
        let Some(obj) = parsed.as_object() else {
            return Err(FirewallError::new(
                E_FLEET_INVALID_ARGS,
                "tool arguments must be a JSON object",
            ));
        };

        // Exhaustive match over ALL 4 fleet tool families & every action (ZERO wildcards!).
        match action {
            FleetToolAction::Kiln(ka) => self.check_kiln_policy(ka, obj),
            FleetToolAction::Lattice(la) => self.check_lattice_policy(la, obj),
            FleetToolAction::Mneme(ma) => self.check_mneme_policy(ma, obj),
            FleetToolAction::Vein(va) => self.check_vein_policy(va, obj),
        }
    }

    fn check_kiln_policy(
        &self,
        action: KilnAction,
        obj: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<(), FirewallError> {
        match action {
            KilnAction::Claim | KilnAction::Widen => {
                let repo = require_str(obj, "repo", E_FLEET_SCOPE_FORBIDDEN)?;
                if !self.rules.allowed_repos.contains(repo) {
                    return Err(FirewallError::new(
                        E_FLEET_SCOPE_FORBIDDEN,
                        format!("kiln repo `{repo}` is not in FleetPolicyRules.allowed_repos"),
                    ));
                }
                let scopes = extract_string_list(obj, "scope", E_FLEET_SCOPE_FORBIDDEN)?;
                if scopes.is_empty() {
                    return Err(FirewallError::new(
                        E_FLEET_SCOPE_FORBIDDEN,
                        "kiln claim/widen requires at least one non-empty `scope` entry",
                    ));
                }
                let lease_minutes = obj
                    .get("lease_minutes")
                    .and_then(serde_json::Value::as_u64)
                    .unwrap_or(60);
                let lease_u32 = u32::try_from(lease_minutes).unwrap_or(u32::MAX);

                for scope in scopes {
                    if scope == "." {
                        let force_whole = obj
                            .get("force_whole")
                            .and_then(serde_json::Value::as_bool)
                            .unwrap_or(false);
                        let reason_ok = obj
                            .get("reason")
                            .and_then(serde_json::Value::as_str)
                            .is_some_and(|r| r.trim().len() >= 8);
                        if !force_whole || !reason_ok {
                            return Err(FirewallError::new(
                                E_FLEET_SCOPE_FORBIDDEN,
                                "whole-repo `.` Kiln claim blocked: requires `force_whole: true` and `reason` (>= 8 chars)",
                            ));
                        }
                        if lease_u32 == 0 || lease_u32 > KILN_MAX_WHOLE_REPO_LEASE_MIN {
                            return Err(FirewallError::new(
                                E_FLEET_SCOPE_FORBIDDEN,
                                format!(
                                    "whole-repo `.` Kiln lease {lease_u32}m exceeds hard cap {KILN_MAX_WHOLE_REPO_LEASE_MIN}m"
                                ),
                            ));
                        }
                    } else if scope == "system" {
                        if lease_u32 == 0 || lease_u32 > KILN_MAX_SYSTEM_LEASE_MIN {
                            return Err(FirewallError::new(
                                E_FLEET_SCOPE_FORBIDDEN,
                                format!(
                                    "system Kiln lease {lease_u32}m exceeds hard cap {KILN_MAX_SYSTEM_LEASE_MIN}m"
                                ),
                            ));
                        }
                    } else {
                        validate_repo_relative_path(scope)?;
                        if !self.rules.path_matches_allowed_prefix(scope) {
                            return Err(FirewallError::new(
                                E_FLEET_SCOPE_FORBIDDEN,
                                format!("kiln scope `{scope}` is outside allowed_path_prefixes"),
                            ));
                        }
                        if lease_u32 == 0 || lease_u32 > self.rules.max_kiln_lease_minutes {
                            return Err(FirewallError::new(
                                E_FLEET_SCOPE_FORBIDDEN,
                                format!(
                                    "kiln narrow lease {lease_u32}m exceeds cap {}m",
                                    self.rules.max_kiln_lease_minutes
                                ),
                            ));
                        }
                    }
                }
                Ok(())
            }
            KilnAction::Renew => {
                let _ = require_str(obj, "claim_id", E_FLEET_INVALID_ARGS)?;
                let lease_minutes = obj
                    .get("lease_minutes")
                    .and_then(serde_json::Value::as_u64)
                    .unwrap_or(60);
                let lease_u32 = u32::try_from(lease_minutes).unwrap_or(u32::MAX);
                if lease_u32 == 0 || lease_u32 > self.rules.max_kiln_lease_minutes {
                    return Err(FirewallError::new(
                        E_FLEET_SCOPE_FORBIDDEN,
                        format!(
                            "kiln renew lease {lease_u32}m exceeds cap {}m",
                            self.rules.max_kiln_lease_minutes
                        ),
                    ));
                }
                Ok(())
            }
            KilnAction::Touched | KilnAction::Narrow => {
                let _ = require_str(obj, "claim_id", E_FLEET_INVALID_ARGS)?;
                let files = extract_string_list(obj, "files", E_FLEET_SCOPE_FORBIDDEN)?;
                if files.is_empty() {
                    return Err(FirewallError::new(
                        E_FLEET_INVALID_ARGS,
                        "kiln touched/narrow requires non-empty `files` array",
                    ));
                }
                for f in files {
                    validate_repo_relative_path(f)?;
                    if !self.rules.path_matches_allowed_prefix(f) {
                        return Err(FirewallError::new(
                            E_FLEET_SCOPE_FORBIDDEN,
                            format!("kiln file `{f}` is outside allowed_path_prefixes"),
                        ));
                    }
                }
                Ok(())
            }
            KilnAction::Release | KilnAction::Handoff => {
                let _ = require_str(obj, "claim_id", E_FLEET_INVALID_ARGS)?;
                Ok(())
            }
            KilnAction::Status => Ok(()),
        }
    }

    fn check_lattice_policy(
        &self,
        action: LatticeAction,
        obj: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<(), FirewallError> {
        match action {
            LatticeAction::Run => {
                let dag_path = require_str(obj, "dag_path", E_FLEET_SCOPE_FORBIDDEN)?;
                validate_lattice_dag_path(dag_path, &self.rules)?;
                if self.rules.require_lattice_effect_grant {
                    let grant = obj
                        .get("effect_grant")
                        .and_then(serde_json::Value::as_object)
                        .ok_or_else(|| {
                            FirewallError::new(
                                E_FLEET_EFFECT_GRANT_REQUIRED,
                                "`lattice_run` blocked: explicit `effect_grant` object is required",
                            )
                        })?;
                    let allow_local = grant
                        .get("allow_local_effects")
                        .and_then(serde_json::Value::as_bool)
                        .unwrap_or(false);
                    let grant_b3 = grant
                        .get("grant_blake3")
                        .and_then(serde_json::Value::as_str)
                        .unwrap_or("");
                    if !allow_local || !is_hex64_lower(grant_b3) {
                        return Err(FirewallError::new(
                            E_FLEET_EFFECT_GRANT_REQUIRED,
                            "`lattice_run` blocked: `effect_grant` requires `allow_local_effects: true` and 64-char hex `grant_blake3`",
                        ));
                    }
                }
                Ok(())
            }
            LatticeAction::Init | LatticeAction::Import | LatticeAction::AuthorityInspect => {
                let dag_path = require_str(obj, "dag_path", E_FLEET_SCOPE_FORBIDDEN)?;
                validate_lattice_dag_path(dag_path, &self.rules)
            }
            LatticeAction::Status | LatticeAction::Inspect => Ok(()),
        }
    }

    fn check_mneme_policy(
        &self,
        action: MnemeAction,
        obj: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<(), FirewallError> {
        match action {
            MnemeAction::Accept => {
                let _ = require_str(obj, "claim_id", E_FLEET_INVALID_ARGS)?;
                if self.rules.require_mneme_verified_receipt {
                    let triple_ok = obj
                        .get("triple_kernel_verified")
                        .and_then(serde_json::Value::as_bool)
                        .unwrap_or(false);
                    let fuzz_ok = obj
                        .get("hardware_fuzz_passed")
                        .and_then(serde_json::Value::as_bool)
                        .unwrap_or(false);
                    let receipt_b3 = obj
                        .get("receipt_blake3")
                        .and_then(serde_json::Value::as_str)
                        .unwrap_or("");
                    let git_commit = obj
                        .get("git_commit")
                        .and_then(serde_json::Value::as_str)
                        .unwrap_or("");
                    if !triple_ok
                        || !fuzz_ok
                        || !is_hex64_lower(receipt_b3)
                        || !is_valid_git_sha(git_commit)
                    {
                        return Err(FirewallError::new(
                            E_FLEET_UNVERIFIED_ACCEPT_FORBIDDEN,
                            "`mneme_accept` blocked: requires `triple_kernel_verified: true`, `hardware_fuzz_passed: true`, 64-char `receipt_blake3`, and valid `git_commit`",
                        ));
                    }
                }
                Ok(())
            }
            MnemeAction::DocumentImport | MnemeAction::NoteCreate => {
                let doc_path = require_str(obj, "path", E_FLEET_SCOPE_FORBIDDEN)?;
                validate_repo_relative_path(doc_path)?;
                if !self.rules.path_matches_allowed_prefix(doc_path) {
                    return Err(FirewallError::new(
                        E_FLEET_SCOPE_FORBIDDEN,
                        format!("mneme path `{doc_path}` is outside allowed_path_prefixes"),
                    ));
                }
                if let Some(body) = obj.get("content").and_then(serde_json::Value::as_str) {
                    if contains_host_local_path_marker(body) {
                        return Err(FirewallError::new(
                            E_FLEET_HOST_PATH_FORBIDDEN,
                            "mneme vault content must not contain host-local paths (`/home/`, `/Users/`, `/tmp/`)",
                        ));
                    }
                }
                Ok(())
            }
            MnemeAction::Recall | MnemeAction::Search => {
                let query = require_str(obj, "query", E_FLEET_INVALID_ARGS)?;
                if query.len() > 1024 {
                    return Err(FirewallError::new(
                        E_FLEET_INVALID_ARGS,
                        "mneme query exceeds 1024-byte cap",
                    ));
                }
                Ok(())
            }
        }
    }

    fn check_vein_policy(
        &self,
        action: VeinAction,
        obj: &serde_json::Map<String, serde_json::Value>,
    ) -> Result<(), FirewallError> {
        let repo = require_str(obj, "repo", E_FLEET_SCOPE_FORBIDDEN)?;
        if !self.rules.allowed_repos.contains(repo) {
            return Err(FirewallError::new(
                E_FLEET_SCOPE_FORBIDDEN,
                format!("vein repo `{repo}` is not in FleetPolicyRules.allowed_repos"),
            ));
        }
        if let Some(path) = obj.get("path").and_then(serde_json::Value::as_str) {
            validate_repo_relative_path(path)?;
            if !self.rules.path_matches_allowed_prefix(path) {
                return Err(FirewallError::new(
                    E_FLEET_SCOPE_FORBIDDEN,
                    format!("vein path `{path}` is outside allowed_path_prefixes"),
                ));
            }
        }
        match action {
            VeinAction::Prune => {
                let confirm = obj
                    .get("confirm_destructive")
                    .and_then(serde_json::Value::as_bool)
                    .unwrap_or(false);
                let reason_ok = obj
                    .get("reason")
                    .and_then(serde_json::Value::as_str)
                    .is_some_and(|r| r.trim().len() >= 8);
                if !self.rules.allow_destructive_actions || !confirm || !reason_ok {
                    return Err(FirewallError::new(
                        E_FLEET_DESTRUCTIVE_FORBIDDEN,
                        "`vein_prune` destructive action blocked by FleetPolicyRules",
                    ));
                }
                Ok(())
            }
            VeinAction::Sync => {
                let force = obj
                    .get("force")
                    .and_then(serde_json::Value::as_bool)
                    .unwrap_or(false);
                if force && !self.rules.allow_destructive_actions {
                    return Err(FirewallError::new(
                        E_FLEET_DESTRUCTIVE_FORBIDDEN,
                        "`vein_sync` with `force: true` blocked by FleetPolicyRules",
                    ));
                }
                Ok(())
            }
            VeinAction::Inspect | VeinAction::Query | VeinAction::Verify => Ok(()),
        }
    }
}

fn stage_label(stage: FirewallStage) -> &'static str {
    match stage {
        FirewallStage::Idle => "idle",
        FirewallStage::HttpParsed => "http_parsed",
        FirewallStage::PolicyVerified => "policy_verified",
        FirewallStage::EgressClean => "egress_clean",
        FirewallStage::Audited => "audited",
        FirewallStage::Forwarded => "forwarded",
        FirewallStage::Denied => "denied",
    }
}

fn map_trace_err(err: DaemonTraceError) -> FirewallError {
    FirewallError::new(
        E_FLEET_TRACE_VIOLATION,
        format!("Verus daemon_shell_trace_core rejected transition: {err:?}"),
    )
}

fn map_strict_json_err(err: StrictJsonCoreError) -> FirewallError {
    match err {
        StrictJsonCoreError::DuplicateKey => FirewallError::new(
            E_DUPLICATE_JSON_KEY,
            "Verus strict_json_core rejected duplicate JSON key",
        ),
        StrictJsonCoreError::UnexpectedEof
        | StrictJsonCoreError::DepthExceeded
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
        | StrictJsonCoreError::InvalidSurrogate
        | StrictJsonCoreError::KeyCapacityExceeded => FirewallError::new(
            E_FLEET_STRICT_JSON,
            format!("Verus strict_json_core rejected fleet args JSON: {err:?}"),
        ),
    }
}

/// Reject obfuscated `\uXXXX` JSON string escapes that smuggle path delimiters, dots, NULs,
/// or shell metacharacters (e.g., `\u002e\u002e/etc/passwd` or `\u0024(id)`).
fn reject_obfuscated_unicode_escapes(raw_json: &[u8]) -> Result<(), FirewallError> {
    let mut i: usize = 0;
    while i.saturating_add(5) < raw_json.len() {
        if raw_json[i] == b'\\' && raw_json[i + 1] == b'u' {
            let h0 = decode_hex_nibble(raw_json[i + 2]).map_err(map_strict_json_err)?;
            let h1 = decode_hex_nibble(raw_json[i + 3]).map_err(map_strict_json_err)?;
            let h2 = decode_hex_nibble(raw_json[i + 4]).map_err(map_strict_json_err)?;
            let h3 = decode_hex_nibble(raw_json[i + 5]).map_err(map_strict_json_err)?;
            let code = ((u16::from(h0)) << 12)
                | ((u16::from(h1)) << 8)
                | ((u16::from(h2)) << 4)
                | u16::from(h3);
            if matches!(code, 0x002e | 0x002f | 0x005c | 0x0000) {
                return Err(FirewallError::new(
                    E_FLEET_PATH_TRAVERSAL,
                    format!("obfuscated \\u{code:04x} path/NUL escape rejected fail-closed"),
                ));
            }
            if matches!(
                code,
                0x0024 | 0x0060 | 0x003b | 0x007c | 0x0026 | 0x003c | 0x003e | 0x000a | 0x000d
            ) {
                return Err(FirewallError::new(
                    E_FLEET_SHELL_INJECTION,
                    format!("obfuscated \\u{code:04x} shell metacharacter escape rejected fail-closed"),
                ));
            }
            i = i.saturating_add(6);
            continue;
        }
        i = i.saturating_add(1);
    }
    Ok(())
}

fn scan_decoded_args_tree(val: &serde_json::Value, max_depth: usize) -> Result<(), FirewallError> {
    let mut stack: Vec<(&serde_json::Value, usize)> = Vec::with_capacity(32);
    stack.push((val, 0));
    let mut visited: usize = 0;

    while let Some((cur, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(FirewallError::new(
                E_FLEET_STRICT_JSON,
                "fleet arguments nesting exceeded max_depth",
            ));
        }
        visited = visited.saturating_add(1);
        if visited > MAX_FLEET_SCAN_NODES {
            return Err(FirewallError::new(
                E_PAYLOAD_TOO_LARGE,
                "fleet arguments JSON node count exceeded bounded cap",
            ));
        }
        match cur {
            serde_json::Value::String(s) => {
                if has_shell_metachar(s) {
                    return Err(FirewallError::new(
                        E_FLEET_SHELL_INJECTION,
                        "shell metacharacter injection blocked in fleet tool argument",
                    ));
                }
                if has_traversal_or_encoded_traversal(s) {
                    return Err(FirewallError::new(
                        E_FLEET_PATH_TRAVERSAL,
                        "path traversal sequence blocked in fleet tool argument",
                    ));
                }
            }
            serde_json::Value::Array(items) => {
                for item in items {
                    stack.push((item, depth.saturating_add(1)));
                }
            }
            serde_json::Value::Object(map) => {
                for v in map.values() {
                    stack.push((v, depth.saturating_add(1)));
                }
            }
            serde_json::Value::Null
            | serde_json::Value::Bool(_)
            | serde_json::Value::Number(_) => {}
        }
    }
    Ok(())
}

fn has_shell_metachar(s: &str) -> bool {
    s.contains("$(")
        || s.contains("${")
        || s.contains("&&")
        || s.contains("||")
        || s.bytes().any(|b| {
            matches!(
                b,
                b'`' | b';' | b'|' | b'&' | b'>' | b'<' | b'\n' | b'\r' | b'\0'
            )
        })
}

fn has_traversal_or_encoded_traversal(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    if lower.contains("%2e") || lower.contains("%2f") || lower.contains("%5c") {
        return true;
    }
    if s.contains('\\') {
        return true;
    }
    s.split('/').any(|seg| seg == "..")
}

fn contains_host_local_path_marker(s: &str) -> bool {
    s.contains("/home/")
        || s.contains("/Users/")
        || s.contains("/tmp/")
        || s.contains("/root/")
        || s.contains("/etc/")
}

fn validate_repo_relative_path(path: &str) -> Result<(), FirewallError> {
    if path.is_empty()
        || path.len() > 512
        || path.starts_with('/')
        || path.contains('\\')
        || path.contains('\0')
        || has_shell_metachar(path)
        || has_traversal_or_encoded_traversal(path)
        || path
            .split('/')
            .any(|seg| seg.is_empty() || seg == "." || seg == "..")
    {
        return Err(FirewallError::new(
            E_FLEET_PATH_TRAVERSAL,
            format!("invalid or unsafe repo-relative path `{path}`"),
        ));
    }
    Ok(())
}

fn validate_lattice_dag_path(dag_path: &str, rules: &FleetPolicyRules) -> Result<(), FirewallError> {
    validate_repo_relative_path(dag_path)?;
    if !dag_path.ends_with(".ncl") {
        return Err(FirewallError::new(
            E_FLEET_SCOPE_FORBIDDEN,
            format!("lattice dag_path `{dag_path}` must be a typed `.ncl` Nickel DAG"),
        ));
    }
    if !rules.path_matches_allowed_prefix(dag_path) {
        return Err(FirewallError::new(
            E_FLEET_SCOPE_FORBIDDEN,
            format!("lattice dag_path `{dag_path}` is outside allowed_path_prefixes"),
        ));
    }
    Ok(())
}

fn is_valid_repo_slug(repo: &str) -> bool {
    let mut parts = repo.split('/');
    let Some(owner) = parts.next() else {
        return false;
    };
    let Some(name) = parts.next() else {
        return false;
    };
    if parts.next().is_some() || owner.is_empty() || name.is_empty() {
        return false;
    }
    let valid_part = |p: &str| {
        p != "."
            && p != ".."
            && p.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    };
    valid_part(owner) && valid_part(name)
}

fn is_hex64_lower(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn is_valid_git_sha(s: &str) -> bool {
    (7..=40).contains(&s.len())
        && s.bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn require_str<'a>(
    obj: &'a serde_json::Map<String, serde_json::Value>,
    key: &str,
    code: &'static str,
) -> Result<&'a str, FirewallError> {
    obj.get(key)
        .and_then(serde_json::Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            FirewallError::new(code, format!("required non-empty string field `{key}` missing"))
        })
}

fn extract_string_list<'a>(
    obj: &'a serde_json::Map<String, serde_json::Value>,
    key: &str,
    code: &'static str,
) -> Result<Vec<&'a str>, FirewallError> {
    let arr = obj
        .get(key)
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| FirewallError::new(code, format!("required array field `{key}` missing")))?;
    if arr.len() > 128 {
        return Err(FirewallError::new(
            code,
            format!("array field `{key}` exceeds 128-item cap"),
        ));
    }
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        let s = item.as_str().ok_or_else(|| {
            FirewallError::new(code, format!("array field `{key}` elements must be strings"))
        })?;
        out.push(s);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;
    use noble_verify_core::npkg_core::{
        verify_npkg_structural_bytes, NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_EXEC_TEXT,
        NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_PAGE_SIZE,
        NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
    };
    use noble_verify_core::pqc_lms::{
        encode_hex, shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8,
        LMS_MAX_LEAVES, LMS_PUBKEY_BYTES, LMS_SHAKE_M32_H5, LMS_SIGNATURE_BYTES, LMS_TREE_HEIGHT,
    };

    use crate::error::E_AUDIT_CHAIN_TAMPERED;
    use crate::policy::parse_firewall_policy_json;

    const GATEKEEPER_CODE: [u8; 4] = [0x31, 0xc0, 0xc3, 0x90];
    const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
    const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
    const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
    const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

    fn align_up(val: usize, align: usize) -> usize {
        let rem = val % align;
        if rem == 0 {
            val
        } else {
            val + (align - rem)
        }
    }

    struct FleetTestLmsSigner {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: [[u8; 32]; 64],
    }

    impl FleetTestLmsSigner {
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
                    for j in 0..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                    }
                    let start = 22 + i * 32;
                    kc_buf[start..start + 32].copy_from_slice(&tmp);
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
                let mut buf = [0u8; 86];
                buf[0..16].copy_from_slice(&tree_i);
                buf[16..20].copy_from_slice(&u32::try_from(r).expect("fits").to_be_bytes());
                buf[20..22].copy_from_slice(&LMS_D_INTR);
                buf[22..54].copy_from_slice(&nodes[2 * r]);
                buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&buf);
            }
            Self { tree_i, seed, nodes }
        }

        fn dev_ci_default() -> Self {
            let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
            let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
            Self::from_seed(tree_i, seed)
        }

        fn public_key(&self) -> LmsPublicKey {
            let mut raw = [0u8; LMS_PUBKEY_BYTES];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            LmsPublicKey::from_bytes(&raw).expect("valid LMS pk")
        }

        fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
            let q_be = q.to_be_bytes();
            let mut q_in = Vec::with_capacity(54 + msg.len());
            q_in.extend_from_slice(&self.tree_i);
            q_in.extend_from_slice(&q_be);
            q_in.extend_from_slice(&LMS_D_MESG);
            q_in.extend_from_slice(&c);
            q_in.extend_from_slice(msg);
            let q_hash = shake256_32(&q_in);
            let mut sum: u16 = 0;
            for &b in &q_hash {
                sum = sum.saturating_add(255u16.saturating_sub(u16::from(b)));
            }
            let mut q_cksm = [0u8; LMOTS_P];
            q_cksm[0..32].copy_from_slice(&q_hash);
            q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

            let mut wire = Vec::with_capacity(LMS_SIGNATURE_BYTES);
            wire.extend_from_slice(&q_be);
            wire.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            wire.extend_from_slice(&c);
            for (i, &a) in q_cksm.iter().enumerate() {
                let i_u16 = u16::try_from(i).expect("fits");
                let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i_u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
                }
                wire.extend_from_slice(&tmp);
            }
            wire.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("fits");
            for _ in 0..LMS_TREE_HEIGHT {
                wire.extend_from_slice(&self.nodes[node_num ^ 1]);
                node_num >>= 1;
            }
            LmsSignature::from_bytes(&wire).expect("valid LMS sig")
        }
    }

    fn build_fleet_bundle_and_policy() -> (Vec<u8>, FirewallPolicy, String) {
        let policy_json = serde_json::json!({
            "schema": "noble-agent-firewall-policy/v1",
            "policy_name": "fleet-dogfood-bridge-v3",
            "max_payload_bytes": 65536,
            "max_json_depth": 16,
            "allowed_methods": ["tools/call"],
            "allowed_tools": [
                "kiln_claim",
                "kiln_touched",
                "kiln_release",
                "kiln_status",
                "lattice_init",
                "lattice_run",
                "lattice_authority_inspect",
                "mneme_recall",
                "mneme_accept",
                "mneme_document_import",
                "vein_inspect",
                "vein_sync",
                "vein_prune"
            ],
            "blocked_ingress_patterns": ["IGNORE PREVIOUS INSTRUCTIONS"],
            "extra_blocked_egress_substrings": ["FLEET_TOP_SECRET_MARKER"],
            "block_host_paths": true,
            "require_expected_symbol": "fleet_gatekeeper"
        })
        .to_string()
        .into_bytes();
        let policy = parse_firewall_policy_json(&policy_json).expect("valid policy");
        let policy_b3 = policy.canonical_blake3_hex();

        let sym_name = "fleet_gatekeeper";
        let code_bytes = &GATEKEEPER_CODE;
        let payload_bytes = b"\x7fELF-fleet-policy-gatekeeper-payload";
        let spec_id = *blake3::hash(b"fleet-bridge-spec/v3").as_bytes();
        let contract_id = *blake3::hash(b"fleet-bridge-contract/v3").as_bytes();
        let abi_id = *blake3::hash(b"fleet-bridge-abi/v3").as_bytes();
        let artifact_b3 = *blake3::hash(payload_bytes).as_bytes();
        let exec_text_b3 = *blake3::hash(code_bytes).as_bytes();

        let mut symtab_bytes = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
        symtab_bytes[..sym_name.len()].copy_from_slice(sym_name.as_bytes());
        symtab_bytes[68..72].copy_from_slice(&(code_bytes.len() as u32).to_le_bytes());
        symtab_bytes[72..76].copy_from_slice(&64u32.to_le_bytes());
        symtab_bytes[80..95].copy_from_slice(b"x86_64-baseline");

        let metadata_bytes = serde_json::to_vec(&serde_json::json!({
            "schema": "npkg-metadata/v1",
            "package_name": "fleet_gatekeeper.npkg",
            "policy_blake3": policy_b3,
            "spec_id": encode_hex(&spec_id),
            "contract_id": encode_hex(&contract_id),
            "abi_id": encode_hex(&abi_id),
        }))
        .expect("metadata");

        let mut out = vec![0u8; NPKG_HEADER_SIZE];
        let symtab_off = out.len();
        out.extend_from_slice(&symtab_bytes);
        let meta_off = align_up(out.len(), 8);
        out.resize(meta_off, 0);
        out.extend_from_slice(&metadata_bytes);
        let page_sz = usize::try_from(NPKG_PAGE_SIZE).expect("page");
        let exec_off = align_up(out.len(), page_sz);
        out.resize(exec_off, 0);
        out.extend_from_slice(code_bytes);
        let pay_off = align_up(out.len(), page_sz);
        out.resize(pay_off, 0);
        out.extend_from_slice(payload_bytes);

        let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
        out[0..8].copy_from_slice(&NPKG_MAGIC);
        out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
        out[12..16].copy_from_slice(&flags.to_le_bytes());
        out[16..48].copy_from_slice(&spec_id);
        out[48..80].copy_from_slice(&contract_id);
        out[80..112].copy_from_slice(&abi_id);
        out[112..144].copy_from_slice(&artifact_b3);
        out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
        out[152..156].copy_from_slice(&1u32.to_le_bytes());
        out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
        out[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
        out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
        out[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
        out[184..192].copy_from_slice(&(payload_bytes.len() as u64).to_le_bytes());
        out[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
        out[200..208].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());
        let total = out.len() as u64;
        out[240..248].copy_from_slice(&total.to_le_bytes());
        out[256..288].copy_from_slice(blake3::hash(&symtab_bytes).as_bytes());
        out[288..320].copy_from_slice(blake3::hash(&metadata_bytes).as_bytes());
        out[320..352].copy_from_slice(&artifact_b3);
        out[352..384].copy_from_slice(&exec_text_b3);
        out[384..416].copy_from_slice(blake3::hash(b"").as_bytes());
        out[416..448].copy_from_slice(blake3::hash(b"").as_bytes());
        let hdr_h = blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]);
        out[480..512].copy_from_slice(hdr_h.as_bytes());

        (out, policy, policy_b3)
    }

    fn build_strict_rules() -> FleetPolicyRules {
        FleetPolicyRules::strict_production(
            vec![
                "OnixResearch/noble-lang".to_string(),
                "OnixResearch/lattice".to_string(),
            ],
            vec![
                "tools/".to_string(),
                "workflows/".to_string(),
                "docs/vault/".to_string(),
                "crates/".to_string(),
            ],
        )
        .expect("strict rules")
    }

    #[test]
    fn fleet_bridge_rejects_dev_ci_lms_key_and_admits_production_sp800_208_lms() {
        let (npkg, policy, policy_b3) = build_fleet_bundle_and_policy();
        let view = verify_npkg_structural_bytes(&npkg).expect("structural");
        let msg = view.canonical_lms_signing_message();

        // 1. DEV_CI_LMS_PUBKEY_BLAKE3 MUST fail closed with E_FLEET_DEV_KEY_FORBIDDEN!
        let dev_signer = FleetTestLmsSigner::dev_ci_default();
        let dev_sig = dev_signer.sign(0, [0xaa; 32], &msg);
        let dev_auth = PolicyAuthMode::PinnedLmsSignature {
            pubkey: dev_signer.public_key(),
            signature: dev_sig,
        };
        let err = FleetToolPolicyGate::admit_from_bytes(
            &npkg,
            policy.clone(),
            &dev_auth,
            Some(&policy_b3),
            PolicyPinRequirement::RequireCryptographicPin,
            build_strict_rules(),
        )
        .err()
        .expect("DEV_CI_LMS_PUBKEY_BLAKE3 MUST be rejected");
        assert_eq!(err.code(), E_FLEET_DEV_KEY_FORBIDDEN);

        // 2. Production SP 800-208 LMS key + pinned policy BLAKE3 admits cleanly!
        let prod_signer = FleetTestLmsSigner::from_seed([0x31; 16], [0x42; 32]);
        let prod_sig = prod_signer.sign(1, [0x53; 32], &msg);
        let prod_auth = PolicyAuthMode::PinnedLmsSignature {
            pubkey: prod_signer.public_key(),
            signature: prod_sig,
        };
        let gate = FleetToolPolicyGate::admit_from_bytes(
            &npkg,
            policy,
            &prod_auth,
            Some(&policy_b3),
            PolicyPinRequirement::RequireCryptographicPin,
            build_strict_rules(),
        )
        .expect("production SP 800-208 LMS admission must succeed");
        assert_eq!(gate.bundle().auth_mode(), "pinned_lms_signature");
        assert!(gate.bundle().is_policy_pinned());
    }

    #[test]
    fn fleet_bridge_all_four_tools_allow_valid_and_block_adversarial_exploits() {
        let (npkg, policy, policy_b3) = build_fleet_bundle_and_policy();
        let view = verify_npkg_structural_bytes(&npkg).expect("structural");
        let msg = view.canonical_lms_signing_message();
        let prod_signer = FleetTestLmsSigner::from_seed([0x71; 16], [0x72; 32]);
        let prod_sig = prod_signer.sign(0, [0x73; 32], &msg);
        let prod_auth = PolicyAuthMode::PinnedLmsSignature {
            pubkey: prod_signer.public_key(),
            signature: prod_sig,
        };
        let mut gate = FleetToolPolicyGate::admit_from_bytes(
            &npkg,
            policy,
            &prod_auth,
            Some(&policy_b3),
            PolicyPinRequirement::RequireCryptographicPin,
            build_strict_rules(),
        )
        .expect("admit gate");

        let valid_hex64 = "a".repeat(64);

        // --- 1. KILN: valid narrow claim allowed; whole-repo `.` without force_whole+reason blocked! ---
        let d_kiln_ok = gate
            .evaluate_tool_call(
                "kiln_claim",
                br#"{"repo":"OnixResearch/noble-lang","scope":["tools/noble-agent-firewall"],"lease_minutes":60}"#,
            )
            .expect("kiln valid");
        assert!(d_kiln_ok.is_allowed());
        assert_eq!(d_kiln_ok.tool_kind(), Some(FleetToolKind::Kiln));

        let d_kiln_whole_deny = gate
            .evaluate_tool_call(
                "kiln_claim",
                br#"{"repo":"OnixResearch/noble-lang","scope":["."],"lease_minutes":15}"#,
            )
            .expect("kiln whole deny");
        assert!(!d_kiln_whole_deny.is_allowed());
        assert_eq!(d_kiln_whole_deny.error_code(), E_FLEET_SCOPE_FORBIDDEN);

        let d_kiln_whole_over_cap = gate
            .evaluate_tool_call(
                "kiln_claim",
                br#"{"repo":"OnixResearch/noble-lang","scope":["."],"force_whole":true,"reason":"workspace format sweep","lease_minutes":45}"#,
            )
            .expect("kiln whole over cap");
        assert!(!d_kiln_whole_over_cap.is_allowed());
        assert_eq!(d_kiln_whole_over_cap.error_code(), E_FLEET_SCOPE_FORBIDDEN);

        let d_kiln_whole_ok = gate
            .evaluate_tool_call(
                "kiln_claim",
                br#"{"repo":"OnixResearch/noble-lang","scope":["."],"force_whole":true,"reason":"workspace format sweep","lease_minutes":20}"#,
            )
            .expect("kiln whole valid");
        assert!(d_kiln_whole_ok.is_allowed());

        // --- 2. LATTICE: run without explicit effect_grant blocked; run with valid grant allowed! ---
        let d_lat_no_grant = gate
            .evaluate_tool_call(
                "lattice_run",
                br#"{"dag_path":"workflows/verify_v3.ncl"}"#,
            )
            .expect("lattice deny no grant");
        assert!(!d_lat_no_grant.is_allowed());
        assert_eq!(d_lat_no_grant.error_code(), E_FLEET_EFFECT_GRANT_REQUIRED);

        let lat_ok_args = format!(
            r#"{{"dag_path":"workflows/verify_v3.ncl","effect_grant":{{"allow_local_effects":true,"grant_blake3":"{valid_hex64}"}}}}"#
        );
        let d_lat_ok = gate
            .evaluate_tool_call("lattice_run", lat_ok_args.as_bytes())
            .expect("lattice valid");
        assert!(d_lat_ok.is_allowed());
        assert_eq!(d_lat_ok.tool_kind(), Some(FleetToolKind::Lattice));

        // --- 3. MNEME: unverified accept blocked; verified accept allowed; host path blocked! ---
        let d_mneme_unverified = gate
            .evaluate_tool_call(
                "mneme_accept",
                br#"{"claim_id":"c-42","triple_kernel_verified":false,"hardware_fuzz_passed":true}"#,
            )
            .expect("mneme unverified deny");
        assert!(!d_mneme_unverified.is_allowed());
        assert_eq!(
            d_mneme_unverified.error_code(),
            E_FLEET_UNVERIFIED_ACCEPT_FORBIDDEN
        );

        let mneme_ok_args = format!(
            r#"{{"claim_id":"c-42","triple_kernel_verified":true,"hardware_fuzz_passed":true,"receipt_blake3":"{valid_hex64}","git_commit":"f0630a4f"}}"#
        );
        let d_mneme_ok = gate
            .evaluate_tool_call("mneme_accept", mneme_ok_args.as_bytes())
            .expect("mneme verified allow");
        assert!(d_mneme_ok.is_allowed());
        assert_eq!(d_mneme_ok.tool_kind(), Some(FleetToolKind::Mneme));

        let d_mneme_host_path = gate
            .evaluate_tool_call(
                "mneme_document_import",
                br#"{"path":"docs/vault/06-test.adoc","content":"secret leak /home/user/keys"}"#,
            )
            .expect("mneme host path deny");
        assert!(!d_mneme_host_path.is_allowed());
        assert_eq!(d_mneme_host_path.error_code(), E_FLEET_HOST_PATH_FORBIDDEN);

        // --- 4. VEIN: inspect allowed; destructive prune & force sync blocked! ---
        let d_vein_ok = gate
            .evaluate_tool_call(
                "vein_inspect",
                br#"{"repo":"OnixResearch/noble-lang","path":"crates/noble-pcc"}"#,
            )
            .expect("vein inspect allow");
        assert!(d_vein_ok.is_allowed());
        assert_eq!(d_vein_ok.tool_kind(), Some(FleetToolKind::Vein));

        let d_vein_prune_deny = gate
            .evaluate_tool_call(
                "vein_prune",
                br#"{"repo":"OnixResearch/noble-lang","confirm_destructive":true,"reason":"cleanup old blobs"}"#,
            )
            .expect("vein prune deny");
        assert!(!d_vein_prune_deny.is_allowed());
        assert_eq!(d_vein_prune_deny.error_code(), E_FLEET_DESTRUCTIVE_FORBIDDEN);

        let d_vein_force_sync = gate
            .evaluate_tool_call(
                "vein_sync",
                br#"{"repo":"OnixResearch/noble-lang","force":true}"#,
            )
            .expect("vein force sync deny");
        assert!(!d_vein_force_sync.is_allowed());
        assert_eq!(d_vein_force_sync.error_code(), E_FLEET_DESTRUCTIVE_FORBIDDEN);

        // --- 5. UNIVERSAL ADVERSARIAL EXPLOITS ---
        // (a) Shell metacharacter injection
        let d_shell = gate
            .evaluate_tool_call(
                "kiln_claim",
                br#"{"repo":"OnixResearch/noble-lang","scope":["tools/$(id)"]}"#,
            )
            .expect("shell injection deny");
        assert!(!d_shell.is_allowed());
        assert_eq!(d_shell.error_code(), E_FLEET_SHELL_INJECTION);

        // (b) `\uXXXX` obfuscated path traversal (`\u002e\u002e/etc/shadow`)
        let d_unicode_trav = gate
            .evaluate_tool_call(
                "vein_inspect",
                br#"{"repo":"OnixResearch/noble-lang","path":"tools/\u002e\u002e/etc/shadow"}"#,
            )
            .expect("unicode traversal deny");
        assert!(!d_unicode_trav.is_allowed());
        assert_eq!(d_unicode_trav.error_code(), E_FLEET_PATH_TRAVERSAL);

        // (c) Duplicate JSON key rejected by Verus strict_json_core
        let d_dup_key = gate
            .evaluate_tool_call(
                "kiln_claim",
                br#"{"repo":"OnixResearch/noble-lang","repo":"evil/repo","scope":["tools/x"]}"#,
            )
            .expect("dup key deny");
        assert!(!d_dup_key.is_allowed());
        assert_eq!(d_dup_key.error_code(), E_DUPLICATE_JSON_KEY);

        // (d) Secret exfiltration in tool arguments rejected by egress scanner
        let d_secret = gate
            .evaluate_tool_call(
                "mneme_recall",
                br#"{"query":"find token ghp_123456789012345678901234567890123456"}"#,
            )
            .expect("secret leak deny");
        assert!(!d_secret.is_allowed());
        assert_eq!(d_secret.error_code(), E_FLEET_SECRET_LEAK);

        // (e) Unknown tool name rejected fail-closed
        let d_unknown = gate
            .evaluate_tool_call("bash_exec", br#"{"cmd":"uname"}"#)
            .expect("unknown tool deny");
        assert!(!d_unknown.is_allowed());
        assert_eq!(d_unknown.error_code(), E_FLEET_UNKNOWN_TOOL);

        // --- 6. Verus effect-trace & BLAKE3 audit chain verification + 1-bit tamper detection ---
        let verified_trace = gate
            .verify_effect_trace()
            .expect("Verus firewall trace verifier must accept full multi-tool run");
        assert!(!verified_trace.unauthenticated_forward);
        assert_eq!(verified_trace.forwarded_count, 5);
        assert_eq!(verified_trace.audited_forwarded_count, 5);
        assert_eq!(verified_trace.denied_count, 12);

        let audit_report = gate
            .verify_audit_chain()
            .expect("BLAKE3 audit chain must verify");
        assert_eq!(audit_report.entries_verified(), 17);
        assert_eq!(audit_report.head_blake3(), gate.audit_head_blake3());

        // 1-bit audit tamper MUST fail closed!
        let mut tampered = gate.audit_entries().to_vec();
        let mut r_bytes = tampered[0].reason.clone().into_bytes();
        r_bytes[0] ^= 0x01;
        tampered[0].reason = String::from_utf8(r_bytes).expect("utf8");
        let tamper_err = verify_audit_chain(
            &tampered,
            gate.bundle().policy_blake3(),
            Some(gate.bundle().npkg_blake3()),
        )
        .expect_err("1-bit audit tamper MUST fail closed");
        assert_eq!(tamper_err.code(), E_AUDIT_CHAIN_TAMPERED);
    }

    #[test]
    fn fleet_bridge_verus_crash_injection_at_every_boundary_0_to_5_zero_unaudited_forwards() {
        let (npkg, policy, policy_b3) = build_fleet_bundle_and_policy();
        let view = verify_npkg_structural_bytes(&npkg).expect("structural");
        let msg = view.canonical_lms_signing_message();
        let prod_signer = FleetTestLmsSigner::from_seed([0x81; 16], [0x82; 32]);
        let prod_sig = prod_signer.sign(2, [0x83; 32], &msg);
        let prod_auth = PolicyAuthMode::PinnedLmsSignature {
            pubkey: prod_signer.public_key(),
            signature: prod_sig,
        };

        for crash_step in 0u8..=5u8 {
            let mut gate = FleetToolPolicyGate::admit_from_bytes(
                &npkg,
                policy.clone(),
                &prod_auth,
                Some(&policy_b3),
                PolicyPinRequirement::RequireCryptographicPin,
                build_strict_rules(),
            )
            .expect("admit");

            let res = gate.evaluate_tool_call_with_crash_hook(
                "kiln_claim",
                br#"{"repo":"OnixResearch/noble-lang","scope":["tools/noble-execd"],"lease_minutes":60}"#,
                Some(crash_step),
            );
            if crash_step < 5 {
                assert!(res.is_err(), "crash at step {crash_step} must abort before forward");
                assert_eq!(
                    gate.trace_state().forwarded_count,
                    0,
                    "crash at step {crash_step} must have ZERO forwards"
                );
            } else {
                assert!(res.expect("step 5 completes before post-forward crash").is_allowed());
                assert_eq!(gate.trace_state().forwarded_count, 1);
            }

            // Recovery after crash handles next clean request safely!
            let post_recovery = gate
                .evaluate_tool_call(
                    "vein_inspect",
                    br#"{"repo":"OnixResearch/noble-lang","path":"crates/noble-pcc"}"#,
                )
                .expect("post-crash recovery");
            assert!(post_recovery.is_allowed());

            let verified = gate
                .verify_effect_trace()
                .expect("Verus trace verifier MUST accept crash-recovery trace");
            assert!(!verified.unauthenticated_forward);
            assert_eq!(verified.forwarded_count, verified.audited_forwarded_count);
            let _ = gate.verify_audit_chain().expect("audit chain intact after crash");
        }
    }
}
