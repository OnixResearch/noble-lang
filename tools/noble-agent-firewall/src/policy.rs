#![forbid(unsafe_code)]
//! Fail-closed `.npkg` gatekeeper policy bundle authentication and strict firewall policy schema.
//!
//! Authentication modes (closed enum [`PolicyAuthMode`], ZERO classical Ed25519/RSA/ECDSA):
//! - SP 800-208 `LMS_SHAKE_M32_H5` public key (`noble-witness-check`)
//! - Keyless BLAKE3 `--pinned-spec-manifest` (`noble-witness-check`)
//! - Combined LMS + Pinned Spec Manifest (`noble-witness-check`)
//! - `noble-execd` Unix-domain-socket `LibraryAdmit` RPC
//!
//! [`VerifiedPolicyBundle`] has strictly private fields and implements ZERO `Deserialize`
//! and ZERO `Default`. A [`crate::engine::FirewallEngine`] cannot be constructed without it.

use std::collections::BTreeSet;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};

use noble_pcc::pqc_lms::LmsPublicKey;
use noble_witness_check::npkg::{
    verify_npkg_bytes_with_policy, NpkgAuthPolicy, NpkgReplayPolicy, NpkgVerifyPolicyRequest,
    PinnedSpecPolicy, NPKG_MAX_FILE_BYTES,
};
use serde::{Deserialize, Serialize};

use crate::error::{
    FirewallError, E_EXECD_DENIED, E_EXECD_PROTOCOL, E_IO, E_NPKG_ADMISSION_FAILED,
    E_POLICY_INVALID, E_POLICY_UNVERIFIED,
};
use crate::io::read_regular_file_bounded;
use crate::strict_json::parse_strict_json_object_bounded;

pub const POLICY_SCHEMA: &str = "noble-agent-firewall-policy/v1";
pub const MAX_POLICY_FILE_BYTES: u64 = 256 * 1024;
pub const MAX_ALLOWED_METHODS: usize = 64;
pub const MAX_ALLOWED_TOOLS: usize = 256;
pub const MAX_EGRESS_RULES: usize = 256;
pub const MAX_INGRESS_RULES: usize = 256;
pub const MAX_CONFIGURED_PAYLOAD_BYTES: usize = 1024 * 1024;
pub const MAX_CONFIGURED_JSON_DEPTH: usize = 32;
const POLICY_DIGEST_DOMAIN: &[u8] = b"noble-agent-firewall-policy-digest/v1\0";
const EXECD_MAX_REQ_BYTES: u32 = 64 * 1024;
const EXECD_MAX_RESP_BYTES: u32 = 4 * 1024 * 1024;
const EXECD_TIMEOUT_SECS: u64 = 30;

/// Untrusted JSON configuration deserialized ONLY after strict duplicate-key & depth validation.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedPolicyConfig {
    schema: String,
    policy_name: String,
    max_payload_bytes: usize,
    max_json_depth: usize,
    allowed_methods: Vec<String>,
    allowed_tools: Vec<String>,
    blocked_ingress_patterns: Vec<String>,
    extra_blocked_egress_substrings: Vec<String>,
    #[serde(rename = "block_host_paths")]
    is_block_host_paths: bool,
    #[serde(rename = "require_expected_symbol")]
    expected_npkg_symbol: Option<String>,
}

/// Validated, bounded, immutable firewall policy rules.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FirewallPolicy {
    policy_name: String,
    max_payload_bytes: usize,
    max_json_depth: usize,
    allowed_methods: BTreeSet<String>,
    allowed_tools: BTreeSet<String>,
    blocked_ingress_patterns: Vec<String>,
    extra_blocked_egress_substrings: Vec<String>,
    is_block_host_paths: bool,
    expected_npkg_symbol: Option<String>,
}

impl FirewallPolicy {
    pub fn policy_name(&self) -> &str {
        &self.policy_name
    }
    pub const fn max_payload_bytes(&self) -> usize {
        self.max_payload_bytes
    }
    pub const fn max_json_depth(&self) -> usize {
        self.max_json_depth
    }
    pub fn is_method_allowed(&self, method: &str) -> bool {
        self.allowed_methods.contains(method)
    }
    pub fn is_tool_allowed(&self, tool: &str) -> bool {
        self.allowed_tools.contains(tool)
    }
    pub fn blocked_ingress_patterns(&self) -> &[String] {
        &self.blocked_ingress_patterns
    }
    pub fn extra_blocked_egress_substrings(&self) -> &[String] {
        &self.extra_blocked_egress_substrings
    }
    pub const fn is_block_host_paths(&self) -> bool {
        self.is_block_host_paths
    }
    pub fn expected_npkg_symbol(&self) -> Option<&str> {
        self.expected_npkg_symbol.as_deref()
    }
    pub fn allowed_methods(&self) -> &BTreeSet<String> {
        &self.allowed_methods
    }
    pub fn allowed_tools(&self) -> &BTreeSet<String> {
        &self.allowed_tools
    }

    /// Compute canonical domain-separated BLAKE3 digest over EVERY field (zero `..` wildcards).
    pub fn canonical_blake3_hex(&self) -> String {
        let FirewallPolicy {
            policy_name,
            max_payload_bytes,
            max_json_depth,
            allowed_methods,
            allowed_tools,
            blocked_ingress_patterns,
            extra_blocked_egress_substrings,
            is_block_host_paths,
            expected_npkg_symbol,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(POLICY_DIGEST_DOMAIN);
        hash_str(&mut h, POLICY_SCHEMA);
        hash_str(&mut h, policy_name);
        hash_usize(&mut h, *max_payload_bytes);
        hash_usize(&mut h, *max_json_depth);
        hash_usize(&mut h, allowed_methods.len());
        for m in allowed_methods {
            hash_str(&mut h, m);
        }
        hash_usize(&mut h, allowed_tools.len());
        for t in allowed_tools {
            hash_str(&mut h, t);
        }
        hash_usize(&mut h, blocked_ingress_patterns.len());
        for p in blocked_ingress_patterns {
            hash_str(&mut h, p);
        }
        hash_usize(&mut h, extra_blocked_egress_substrings.len());
        for s in extra_blocked_egress_substrings {
            hash_str(&mut h, s);
        }
        h.update(&[if *is_block_host_paths { 1u8 } else { 0u8 }]);
        match expected_npkg_symbol {
            Some(sym) => {
                h.update(&[1u8]);
                hash_str(&mut h, sym);
            }
            None => {
                h.update(&[0u8]);
            }
        }
        h.finalize().to_hex().to_string()
    }
}

fn hash_usize(h: &mut blake3::Hasher, v: usize) {
    let mut le8 = [0u8; 8];
    let native = v.to_le_bytes();
    let copy_len = native.len().min(le8.len());
    le8[..copy_len].copy_from_slice(&native[..copy_len]);
    h.update(&le8);
}

fn hash_str(h: &mut blake3::Hasher, s: &str) {
    hash_usize(h, s.len());
    h.update(s.as_bytes());
}

/// Strictly parse and validate a `noble-agent-firewall-policy/v1` JSON document.
pub fn parse_firewall_policy_json(raw_bytes: &[u8]) -> Result<FirewallPolicy, FirewallError> {
    let val = parse_strict_json_object_bounded(
        raw_bytes,
        usize::try_from(MAX_POLICY_FILE_BYTES)
            .map_err(|_| FirewallError::new(E_POLICY_INVALID, "policy size cap overflow"))?,
        16,
    )?;
    let parsed: UntrustedPolicyConfig = serde_json::from_value(val).map_err(|e| {
        FirewallError::new(E_POLICY_INVALID, format!("policy JSON schema mismatch: {e}"))
    })?;
    let UntrustedPolicyConfig {
        schema,
        policy_name,
        max_payload_bytes,
        max_json_depth,
        allowed_methods,
        allowed_tools,
        blocked_ingress_patterns,
        extra_blocked_egress_substrings,
        is_block_host_paths,
        expected_npkg_symbol,
    } = parsed;

    if schema != POLICY_SCHEMA {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!("unexpected policy schema `{schema}` (expected `{POLICY_SCHEMA}`)"),
        ));
    }
    if policy_name.trim().is_empty() || policy_name.len() > 128 {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            "policy_name must be 1..=128 non-whitespace chars",
        ));
    }
    if max_payload_bytes < 64 || max_payload_bytes > MAX_CONFIGURED_PAYLOAD_BYTES {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!(
                "max_payload_bytes {max_payload_bytes} out of bounds [64..={MAX_CONFIGURED_PAYLOAD_BYTES}]"
            ),
        ));
    }
    if max_json_depth < 2 || max_json_depth > MAX_CONFIGURED_JSON_DEPTH {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!(
                "max_json_depth {max_json_depth} out of bounds [2..={MAX_CONFIGURED_JSON_DEPTH}]"
            ),
        ));
    }
    if allowed_methods.is_empty() || allowed_methods.len() > MAX_ALLOWED_METHODS {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!(
                "allowed_methods count {} out of bounds [1..={MAX_ALLOWED_METHODS}]",
                allowed_methods.len()
            ),
        ));
    }
    if allowed_tools.len() > MAX_ALLOWED_TOOLS {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!("allowed_tools count {} exceeds {MAX_ALLOWED_TOOLS}", allowed_tools.len()),
        ));
    }
    if blocked_ingress_patterns.len() > MAX_INGRESS_RULES {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!(
                "blocked_ingress_patterns count {} exceeds {MAX_INGRESS_RULES}",
                blocked_ingress_patterns.len()
            ),
        ));
    }
    if extra_blocked_egress_substrings.len() > MAX_EGRESS_RULES {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!(
                "extra_blocked_egress_substrings count {} exceeds {MAX_EGRESS_RULES}",
                extra_blocked_egress_substrings.len()
            ),
        ));
    }

    let mut method_set = BTreeSet::new();
    for m in allowed_methods {
        if m.trim().is_empty() || m != m.trim() || m.len() > 128 {
            return Err(FirewallError::new(
                E_POLICY_INVALID,
                format!("invalid method name `{m}` in allowed_methods"),
            ));
        }
        method_set.insert(m);
    }

    let mut tool_set = BTreeSet::new();
    for t in allowed_tools {
        if t.trim().is_empty() || t != t.trim() || t.len() > 128 {
            return Err(FirewallError::new(
                E_POLICY_INVALID,
                format!("invalid tool name `{t}` in allowed_tools"),
            ));
        }
        tool_set.insert(t);
    }

    Ok(FirewallPolicy {
        policy_name,
        max_payload_bytes,
        max_json_depth,
        allowed_methods: method_set,
        allowed_tools: tool_set,
        blocked_ingress_patterns,
        extra_blocked_egress_substrings,
        is_block_host_paths,
        expected_npkg_symbol,
    })
}

/// Closed authentication policy for the firewall's `.npkg` gatekeeper bundle.
/// NEVER permits unauthenticated operation and NEVER uses classical Ed25519/RSA/ECDSA.
#[derive(Clone, Debug)]
pub enum PolicyAuthMode {
    /// Post-quantum SP 800-208 `LMS_SHAKE_M32_H5` public key verification via `noble-witness-check`.
    LmsPubkey(LmsPublicKey),
    /// Keyless zero-trust BLAKE3 `--pinned-spec-manifest` verification via `noble-witness-check`.
    PinnedSpecZeroKey(PinnedSpecPolicy),
    /// Defense-in-depth: BOTH SP 800-208 LMS pubkey AND keyless pinned `spec_id` manifest.
    LmsPubkeyAndPinnedSpec {
        pubkey: LmsPublicKey,
        pinned_specs: PinnedSpecPolicy,
    },
    /// Delegates `.npkg` verification over Unix domain socket to `noble-execd` (`LibraryAdmit`).
    ExecdLibraryAdmit {
        socket_path: PathBuf,
        expected_npkg_blake3_hex: Option<String>,
    },
}

/// Sealed witness proving that both the `.npkg` gatekeeper bundle AND the firewall policy
/// passed fail-closed cryptographic admission (`Serialize` ONLY, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedPolicyBundle {
    auth_mode: String,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    verified_symbols: Vec<String>,
    policy_blake3: String,
    policy: FirewallPolicy,
}

impl VerifiedPolicyBundle {
    pub fn auth_mode(&self) -> &str {
        &self.auth_mode
    }
    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }
    pub fn header_blake3(&self) -> &str {
        &self.header_blake3
    }
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }
    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }
    pub fn abi_id(&self) -> &str {
        &self.abi_id
    }
    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }
    pub fn verified_symbols(&self) -> &[String] {
        &self.verified_symbols
    }
    pub fn policy_blake3(&self) -> &str {
        &self.policy_blake3
    }
    pub fn policy(&self) -> &FirewallPolicy {
        &self.policy
    }
}

/// Authenticate a gatekeeper `.npkg` policy bundle from disk (single bounded `O_NOFOLLOW` read)
/// together with its strict JSON firewall policy, failing closed before any request is accepted.
pub fn authenticate_policy_bundle_from_paths(
    npkg_path: &Path,
    policy_path: &Path,
    auth_mode: &PolicyAuthMode,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    let policy_bytes = read_regular_file_bounded(policy_path, MAX_POLICY_FILE_BYTES, "policy JSON")?;
    let policy = parse_firewall_policy_json(&policy_bytes)?;
    match auth_mode {
        PolicyAuthMode::ExecdLibraryAdmit {
            socket_path,
            expected_npkg_blake3_hex,
        } => authenticate_via_execd(
            socket_path,
            npkg_path,
            expected_npkg_blake3_hex.as_deref(),
            policy,
        ),
        PolicyAuthMode::LmsPubkey(_)
        | PolicyAuthMode::PinnedSpecZeroKey(_)
        | PolicyAuthMode::LmsPubkeyAndPinnedSpec { .. } => {
            let npkg_bytes =
                read_regular_file_bounded(npkg_path, NPKG_MAX_FILE_BYTES, "gatekeeper .npkg")?;
            authenticate_policy_bundle_bytes(&npkg_bytes, policy, auth_mode)
        }
    }
}

/// Authenticate in-memory `.npkg` gatekeeper bytes via `noble-witness-check` (SP 800-208 LMS
/// and/or keyless BLAKE3 pinned-spec-manifest) and bind the verified witness to `policy`.
pub fn authenticate_policy_bundle_bytes(
    npkg_bytes: &[u8],
    policy: FirewallPolicy,
    auth_mode: &PolicyAuthMode,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    let witness_auth = match auth_mode {
        PolicyAuthMode::LmsPubkey(pk) => NpkgAuthPolicy::LmsPubkey(pk),
        PolicyAuthMode::PinnedSpecZeroKey(ps) => NpkgAuthPolicy::PinnedSpecZeroKey(ps),
        PolicyAuthMode::LmsPubkeyAndPinnedSpec {
            pubkey,
            pinned_specs,
        } => NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
            pubkey,
            pinned_specs,
        },
        PolicyAuthMode::ExecdLibraryAdmit { .. } => {
            return Err(FirewallError::new(
                E_POLICY_UNVERIFIED,
                "ExecdLibraryAdmit requires a filesystem .npkg path via authenticate_policy_bundle_from_paths",
            ));
        }
    };

    let witness = verify_npkg_bytes_with_policy(&NpkgVerifyPolicyRequest {
        npkg_bytes,
        auth: witness_auth,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .map_err(|e| FirewallError::from_witness(&e))?;

    if !witness.admitted()
        || !witness.verified()
        || !witness.wx_clean()
        || witness.unverified_text_bytes() != 0
    {
        return Err(FirewallError::new(
            E_NPKG_ADMISSION_FAILED,
            "gatekeeper .npkg failed admission invariants (admitted/verified/W^X/0-unverified-RX)",
        ));
    }

    let computed_npkg_blake3 = blake3::hash(npkg_bytes).to_hex().to_string();
    if computed_npkg_blake3 != witness.npkg_blake3() {
        return Err(FirewallError::new(
            E_NPKG_ADMISSION_FAILED,
            "recomputed .npkg BLAKE3 disagreed with witness checker",
        ));
    }

    let mut verified_symbols = Vec::with_capacity(witness.symbols().len());
    for sym in witness.symbols() {
        verified_symbols.push(sym.name().to_string());
    }

    if let Some(req_sym) = policy.expected_npkg_symbol() {
        if !verified_symbols.iter().any(|s| s == req_sym) {
            return Err(FirewallError::new(
                E_POLICY_UNVERIFIED,
                format!(
                    "verified .npkg does not export required gatekeeper symbol `{req_sym}`"
                ),
            ));
        }
    }

    let policy_blake3 = policy.canonical_blake3_hex();
    Ok(VerifiedPolicyBundle {
        auth_mode: witness.auth_mode().to_string(),
        npkg_blake3: computed_npkg_blake3,
        header_blake3: witness.header_blake3().to_string(),
        spec_id: witness.spec_id().to_string(),
        contract_id: witness.contract_id().to_string(),
        abi_id: witness.abi_id().to_string(),
        artifact_blake3: witness.artifact_blake3().to_string(),
        verified_symbols,
        policy_blake3,
        policy,
    })
}

#[derive(Serialize)]
#[serde(tag = "action", rename_all = "snake_case")]
enum ExecdRequest {
    LibraryAdmit { npkg_path: String },
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdSymbolEntry {
    name: String,
    #[serde(rename = "offset")]
    _offset: u32,
    #[serde(rename = "size")]
    _size: u32,
    #[serde(rename = "stack_bound")]
    _stack_bound: u32,
    #[serde(rename = "isa")]
    _isa: String,
    #[serde(rename = "vaddr")]
    _vaddr: u64,
    #[serde(rename = "slice_blake3")]
    _slice_blake3: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdAdmitPayload {
    schema: String,
    #[serde(rename = "verified")]
    is_verified: bool,
    #[serde(rename = "admitted")]
    is_admitted: bool,
    #[serde(rename = "live_replayed")]
    _is_live_replayed: bool,
    #[serde(rename = "independent_kernel_verified")]
    _is_independent_kernel_verified: bool,
    #[serde(rename = "cache_hit")]
    _is_cache_hit: bool,
    #[serde(rename = "fsverity_enabled")]
    _is_fsverity_enabled: bool,
    npkg_blake3: String,
    header_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    #[serde(rename = "exec_text_off")]
    _exec_text_off: u64,
    #[serde(rename = "exec_text_len")]
    _exec_text_len: u64,
    #[serde(rename = "exec_text_blake3")]
    _exec_text_blake3: String,
    payload_cache_path: String,
    #[serde(rename = "executable_entry_vaddr")]
    _executable_entry_vaddr: Option<u64>,
    #[serde(rename = "symtab_json")]
    _symtab_json: String,
    symbols: Vec<ExecdSymbolEntry>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExecdDeniedPayload {
    #[serde(rename = "schema")]
    _schema: String,
    error_code: String,
    message: String,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum ExecdResponse {
    Admitted(ExecdAdmitPayload),
    Denied(ExecdDeniedPayload),
}

fn authenticate_via_execd(
    socket_path: &Path,
    npkg_path: &Path,
    expected_npkg_blake3_hex: Option<&str>,
    policy: FirewallPolicy,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    let path_str = npkg_path.to_str().ok_or_else(|| {
        FirewallError::new(E_POLICY_UNVERIFIED, "npkg_path must be valid UTF-8 for noble-execd")
    })?;
    let mut stream = std::os::unix::net::UnixStream::connect(socket_path).map_err(|e| {
        FirewallError::new(
            E_EXECD_DENIED,
            format!("cannot connect to noble-execd socket `{}`: {e}", socket_path.display()),
        )
    })?;
    let timeout = std::time::Duration::from_secs(EXECD_TIMEOUT_SECS);
    stream
        .set_read_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("failed setting socket read timeout: {e}")))?;
    stream
        .set_write_timeout(Some(timeout))
        .map_err(|e| FirewallError::new(E_IO, format!("failed setting socket write timeout: {e}")))?;

    let req = ExecdRequest::LibraryAdmit {
        npkg_path: path_str.to_string(),
    };
    let req_bytes = serde_json::to_vec(&req)
        .map_err(|e| FirewallError::new(E_EXECD_PROTOCOL, format!("RPC encode failed: {e}")))?;
    let req_len = u32::try_from(req_bytes.len())
        .map_err(|_| FirewallError::new(E_EXECD_PROTOCOL, "RPC request length exceeds u32"))?;
    if req_len == 0 || req_len > EXECD_MAX_REQ_BYTES {
        return Err(FirewallError::new(
            E_EXECD_PROTOCOL,
            format!("RPC request length {req_len} out of bounds"),
        ));
    }
    stream
        .write_all(&req_len.to_be_bytes())
        .map_err(|e| FirewallError::new(E_IO, format!("failed writing RPC length: {e}")))?;
    stream
        .write_all(&req_bytes)
        .map_err(|e| FirewallError::new(E_IO, format!("failed writing RPC body: {e}")))?;
    stream
        .flush()
        .map_err(|e| FirewallError::new(E_IO, format!("failed flushing RPC request: {e}")))?;

    let mut len_buf = [0u8; 4];
    stream
        .read_exact(&mut len_buf)
        .map_err(|e| FirewallError::new(E_EXECD_PROTOCOL, format!("failed reading RPC reply len: {e}")))?;
    let resp_len_u32 = u32::from_be_bytes(len_buf);
    if resp_len_u32 == 0 || resp_len_u32 > EXECD_MAX_RESP_BYTES {
        return Err(FirewallError::new(
            E_EXECD_PROTOCOL,
            format!("RPC response length {resp_len_u32} out of bounds"),
        ));
    }
    let resp_len = usize::try_from(resp_len_u32)
        .map_err(|_| FirewallError::new(E_EXECD_PROTOCOL, "RPC response length exceeds usize"))?;
    let mut resp_buf = vec![0u8; resp_len];
    stream
        .read_exact(&mut resp_buf)
        .map_err(|e| FirewallError::new(E_EXECD_PROTOCOL, format!("failed reading RPC reply body: {e}")))?;

    let strict_resp = parse_strict_json_object_bounded(&resp_buf, resp_len, 16)
        .map_err(|e| FirewallError::new(E_EXECD_PROTOCOL, format!("invalid noble-execd RPC JSON: {}", e.message())))?;
    let resp: ExecdResponse = serde_json::from_value(strict_resp)
        .map_err(|e| FirewallError::new(E_EXECD_PROTOCOL, format!("invalid noble-execd RPC JSON: {e}")))?;

    match resp {
        ExecdResponse::Denied(d) => Err(FirewallError::new(
            E_EXECD_DENIED,
            format!("noble-execd denied .npkg ({}): {}", d.error_code, d.message),
        )),
        ExecdResponse::Admitted(payload) => {
            if !payload.is_admitted
                || !payload.is_verified
                || payload.payload_cache_path.is_empty()
                || payload.schema != "noble-execd-rpc/v1"
            {
                return Err(FirewallError::new(
                    E_EXECD_DENIED,
                    "noble-execd returned incomplete or unverified LibraryAdmit verdict",
                ));
            }
            if let Some(expected_hex) = expected_npkg_blake3_hex {
                if payload.npkg_blake3 != expected_hex {
                    return Err(FirewallError::new(
                        E_EXECD_DENIED,
                        format!(
                            "noble-execd npkg_blake3 `{}` != pinned `{expected_hex}`",
                            payload.npkg_blake3
                        ),
                    ));
                }
            }
            let mut verified_symbols = Vec::with_capacity(payload.symbols.len());
            for s in payload.symbols {
                verified_symbols.push(s.name);
            }
            if let Some(req_sym) = policy.expected_npkg_symbol() {
                if !verified_symbols.iter().any(|s| s == req_sym) {
                    return Err(FirewallError::new(
                        E_POLICY_UNVERIFIED,
                        format!(
                            "noble-execd admitted .npkg missing required symbol `{req_sym}`"
                        ),
                    ));
                }
            }
            let policy_blake3 = policy.canonical_blake3_hex();
            Ok(VerifiedPolicyBundle {
                auth_mode: "noble_execd_library_admit".to_string(),
                npkg_blake3: payload.npkg_blake3,
                header_blake3: payload.header_blake3,
                spec_id: payload.spec_id,
                contract_id: payload.contract_id,
                abi_id: payload.abi_id,
                artifact_blake3: payload.artifact_blake3,
                verified_symbols,
                policy_blake3,
                policy,
            })
        }
    }
}
