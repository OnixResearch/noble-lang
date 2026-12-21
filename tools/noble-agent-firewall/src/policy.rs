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

use alloc::{
    borrow::ToOwned,
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};
#[cfg(feature = "posix-host")]
use std::path::{Path, PathBuf};

#[cfg(feature = "posix-host")]
use noble_pcc::pqc_lms::LmsPublicKey;
#[cfg(feature = "posix-host")]
use noble_verify_core::npkg_core::verify_npkg_structural_bytes;
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, NpkgAuthVerdict, NpkgCoreAuth,
};
use noble_verify_core::pqc_lms::{
    encode_hex, HssPublicKey as CoreHssPublicKey, HssSignature as CoreHssSignature,
    LmsPublicKey as CoreLmsPublicKey, LmsSignature as CoreLmsSignature,
};
#[cfg(feature = "posix-host")]
use noble_witness_check::npkg::{
    verify_npkg_bytes_with_policy, NpkgAuthPolicy, NpkgReplayPolicy, NpkgVerifyPolicyRequest,
    PinnedSpecPolicy, NPKG_MAX_FILE_BYTES,
};
use serde::{Deserialize, Serialize};

#[cfg(feature = "posix-host")]
use crate::error::E_NPKG_ADMISSION_FAILED;
use crate::error::{FirewallError, E_POLICY_INVALID, E_POLICY_UNVERIFIED};
#[cfg(feature = "posix-host")]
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
    /// Pure `#![no_std]` keyless zero-trust BLAKE3 pin verified directly via
    /// `noble_verify_core::npkg_core::verify_npkg_container_bytes` (constant-time `ct_root_eq`
    /// over `spec_id`, `exec_text_blake3`, and optional `artifact_blake3`).
    KeylessBlake3Pin {
        expected_spec_id: [u8; 32],
        expected_exec_text_blake3: [u8; 32],
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    /// Pure `#![no_std]` post-quantum SP 800-208 1-level LMS (`H5` / `H10`) signature verified
    /// directly via `noble_verify_core::npkg_core::verify_npkg_container_bytes` + `pqc_lms` over
    /// the canonical 9-field `"noble-lms-npkg/v1"` signing message.
    PinnedLmsSignature {
        pubkey: CoreLmsPublicKey,
        signature: CoreLmsSignature,
    },
    /// Pure `#![no_std]` post-quantum SP 800-208 2-level HSS (`L = 2`, `H5` / `H10`) signature
    /// verified directly via `noble_verify_core::npkg_core::verify_npkg_container_bytes` +
    /// `pqc_lms` over the canonical 9-field `"noble-lms-npkg/v1"` signing message.
    PinnedHssSignature {
        pubkey: CoreHssPublicKey,
        signature: CoreHssSignature,
    },
    /// Post-quantum SP 800-208 `LMS_SHAKE_M32_H5` public key verification via `noble-witness-check`.
    #[cfg(feature = "posix-host")]
    LmsPubkey(LmsPublicKey),
    /// Keyless zero-trust BLAKE3 `--pinned-spec-manifest` verification via `noble-witness-check`.
    #[cfg(feature = "posix-host")]
    PinnedSpecZeroKey(PinnedSpecPolicy),
    /// Defense-in-depth: BOTH SP 800-208 LMS pubkey AND keyless pinned `spec_id` manifest.
    #[cfg(feature = "posix-host")]
    LmsPubkeyAndPinnedSpec {
        pubkey: LmsPublicKey,
        pinned_specs: PinnedSpecPolicy,
    },
    /// Delegates `.npkg` verification over Unix domain socket to `noble-execd` (`LibraryAdmit`).
    #[cfg(feature = "posix-host")]
    ExecdLibraryAdmit {
        socket_path: PathBuf,
        expected_npkg_blake3_hex: Option<String>,
    },
}

/// Closed enum controlling whether an external `policy.json` MUST be cryptographically
/// pinned via either `--expected-policy-blake3` or the `.npkg` metadata `policy_blake3` field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyPinRequirement {
    /// Fail closed unless the policy BLAKE3 is explicitly pinned by caller or `.npkg` metadata.
    RequireCryptographicPin,
    /// Permit unpinned `policy.json` when caller explicitly opts in (still enforces any pin
    /// present in `--expected-policy-blake3` or `.npkg` metadata and rejects malformed metadata).
    AllowUnpinnedExplicit,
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
    policy_pinned: bool,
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
    pub const fn is_policy_pinned(&self) -> bool {
        self.policy_pinned
    }
    pub fn policy(&self) -> &FirewallPolicy {
        &self.policy
    }
}

fn ct_str_eq(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    let mut diff: u8 = 0;
    for (&x, &y) in ab.iter().zip(bb.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn check_expected_policy_blake3(
    policy_blake3: &str,
    expected_policy_blake3: Option<&str>,
) -> Result<bool, FirewallError> {
    let Some(expected) = expected_policy_blake3 else {
        return Ok(false);
    };
    let trimmed = expected.trim();
    if trimmed.len() != 64 || !trimmed.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(FirewallError::new(
            E_POLICY_INVALID,
            format!("--expected-policy-blake3 must be 64 lowercase hex chars, got `{trimmed}`"),
        ));
    }
    if !ct_str_eq(policy_blake3, trimmed) {
        return Err(FirewallError::new(
            E_POLICY_UNVERIFIED,
            format!(
                "policy BLAKE3 `{policy_blake3}` does not match pinned --expected-policy-blake3 `{trimmed}`"
            ),
        ));
    }
    Ok(true)
}

/// Strictly verify `.npkg` metadata JSON and optional `policy_blake3` binding.
///
/// Fails closed on ANY non-JSON, non-object, duplicate-key, null, malformed, or mismatched
/// `policy_blake3` metadata. Returns `Ok(true)` iff metadata explicitly pinned `policy_blake3`.
fn check_npkg_metadata_policy_binding(
    metadata_bytes: &[u8],
    policy_blake3: &str,
) -> Result<bool, FirewallError> {
    if metadata_bytes.is_empty() {
        return Ok(false);
    }
    let val = parse_strict_json_object_bounded(metadata_bytes, metadata_bytes.len(), 16).map_err(
        |e| {
            FirewallError::new(
                E_POLICY_UNVERIFIED,
                format!(
                    ".npkg metadata is not a valid strict JSON object (fail-closed): {}",
                    e.message()
                ),
            )
        },
    )?;
    let Some(obj) = val.as_object() else {
        return Err(FirewallError::new(
            E_POLICY_UNVERIFIED,
            ".npkg metadata must be a JSON object",
        ));
    };
    let Some(pinned_val) = obj.get("policy_blake3") else {
        return Ok(false);
    };
    let Some(pinned_hex) = pinned_val.as_str() else {
        return Err(FirewallError::new(
            E_POLICY_UNVERIFIED,
            ".npkg metadata `policy_blake3` must be a non-null 64-char lowercase hex string",
        ));
    };
    if pinned_hex.len() != 64
        || !pinned_hex
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(FirewallError::new(
            E_POLICY_UNVERIFIED,
            format!(".npkg metadata `policy_blake3` is malformed: `{pinned_hex}`"),
        ));
    }
    if !ct_str_eq(policy_blake3, pinned_hex) {
        return Err(FirewallError::new(
            E_POLICY_UNVERIFIED,
            format!(
                "policy BLAKE3 `{policy_blake3}` disagrees with .npkg metadata `policy_blake3` `{pinned_hex}`"
            ),
        ));
    }
    Ok(true)
}

fn enforce_policy_pin_requirement(
    policy_pinned: bool,
    requirement: PolicyPinRequirement,
) -> Result<(), FirewallError> {
    match requirement {
        PolicyPinRequirement::AllowUnpinnedExplicit => Ok(()),
        PolicyPinRequirement::RequireCryptographicPin => {
            if policy_pinned {
                Ok(())
            } else {
                Err(FirewallError::new(
                    E_POLICY_UNVERIFIED,
                    "policy.json is unauthenticated: supply --expected-policy-blake3 or pin `policy_blake3` in .npkg metadata",
                ))
            }
        }
    }
}

/// Authenticate a gatekeeper `.npkg` policy bundle from disk (single bounded no-follow read)
/// together with its strict JSON firewall policy, failing closed before any request is accepted.
#[cfg(feature = "posix-host")]
pub fn authenticate_policy_bundle_from_paths(
    npkg_path: &Path,
    policy_path: &Path,
    auth_mode: &PolicyAuthMode,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    authenticate_policy_bundle_from_paths_with_requirement(
        npkg_path,
        policy_path,
        auth_mode,
        None,
        PolicyPinRequirement::AllowUnpinnedExplicit,
    )
}

/// Authenticate a gatekeeper `.npkg` policy bundle from disk with an optional
/// `--expected-policy-blake3` cryptographic pin binding the external `policy.json`.
#[cfg(feature = "posix-host")]
pub fn authenticate_policy_bundle_from_paths_with_policy_pin(
    npkg_path: &Path,
    policy_path: &Path,
    auth_mode: &PolicyAuthMode,
    expected_policy_blake3: Option<&str>,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    authenticate_policy_bundle_from_paths_with_requirement(
        npkg_path,
        policy_path,
        auth_mode,
        expected_policy_blake3,
        PolicyPinRequirement::AllowUnpinnedExplicit,
    )
}

#[cfg(feature = "posix-host")]
fn parse_hex32_strict(hex: &str, label: &str) -> Result<[u8; 32], FirewallError> {
    let bytes = hex.as_bytes();
    if bytes.len() != 64 {
        return Err(FirewallError::new(
            E_POLICY_UNVERIFIED,
            format!("{label} must be 64 lowercase hex chars"),
        ));
    }
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 32 {
        let hi = match bytes[i * 2] {
            b'0'..=b'9' => bytes[i * 2] - b'0',
            b'a'..=b'f' => bytes[i * 2] - b'a' + 10,
            _ => {
                return Err(FirewallError::new(
                    E_POLICY_UNVERIFIED,
                    format!("{label} contains non-lowercase-hex byte"),
                ));
            }
        };
        let lo = match bytes[i * 2 + 1] {
            b'0'..=b'9' => bytes[i * 2 + 1] - b'0',
            b'a'..=b'f' => bytes[i * 2 + 1] - b'a' + 10,
            _ => {
                return Err(FirewallError::new(
                    E_POLICY_UNVERIFIED,
                    format!("{label} contains non-lowercase-hex byte"),
                ));
            }
        };
        out[i] = (hi << 4) | lo;
        i += 1;
    }
    Ok(out)
}

/// Authenticate a gatekeeper `.npkg` policy bundle from disk with explicit
/// [`PolicyPinRequirement`] enforcement.
#[cfg(feature = "posix-host")]
pub fn authenticate_policy_bundle_from_paths_with_requirement(
    npkg_path: &Path,
    policy_path: &Path,
    auth_mode: &PolicyAuthMode,
    expected_policy_blake3: Option<&str>,
    pin_requirement: PolicyPinRequirement,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    let policy_bytes = read_regular_file_bounded(policy_path, MAX_POLICY_FILE_BYTES, "policy JSON")?;
    let policy = parse_firewall_policy_json(&policy_bytes)?;
    let policy_blake3 = policy.canonical_blake3_hex();
    let cli_pinned = check_expected_policy_blake3(&policy_blake3, expected_policy_blake3)?;
    match auth_mode {
        PolicyAuthMode::ExecdLibraryAdmit {
            socket_path,
            expected_npkg_blake3_hex,
        } => {
            let admitted = crate::transport::request_execd_library_admit(
                socket_path,
                npkg_path,
                expected_npkg_blake3_hex.as_deref(),
            )?;
            let npkg_bytes =
                read_regular_file_bounded(npkg_path, NPKG_MAX_FILE_BYTES, "gatekeeper .npkg")?;
            let computed_npkg_hash = *blake3::hash(&npkg_bytes).as_bytes();
            let core_view = verify_npkg_structural_bytes(&npkg_bytes)
                .map_err(|e| FirewallError::from_verify_core(&e))?;
            let metadata_pinned =
                check_npkg_metadata_policy_binding(core_view.metadata_slice(), &policy_blake3)?;
            let policy_pinned = cli_pinned || metadata_pinned;
            let policy_b3_bytes = parse_hex32_strict(&policy_blake3, "policy_blake3")?;
            let pinned_policy_bytes = if let Some(exp) = expected_policy_blake3 {
                parse_hex32_strict(exp.trim(), "expected_policy_blake3")?
            } else {
                policy_b3_bytes
            };
            let binding = noble_pcc_core::firewall_http_core::ExecdAdmitDigestBinding {
                computed_npkg_blake3: computed_npkg_hash,
                admitted_npkg_blake3: parse_hex32_strict(
                    &admitted.npkg_blake3,
                    "admitted.npkg_blake3",
                )?,
                core_header_blake3: *core_view.header_blake3(),
                admitted_header_blake3: parse_hex32_strict(
                    &admitted.header_blake3,
                    "admitted.header_blake3",
                )?,
                core_spec_id: *core_view.spec_id(),
                admitted_spec_id: parse_hex32_strict(&admitted.spec_id, "admitted.spec_id")?,
                core_contract_id: *core_view.contract_id(),
                admitted_contract_id: parse_hex32_strict(
                    &admitted.contract_id,
                    "admitted.contract_id",
                )?,
                core_abi_id: *core_view.abi_id(),
                admitted_abi_id: parse_hex32_strict(&admitted.abi_id, "admitted.abi_id")?,
                core_artifact_blake3: *core_view.artifact_blake3(),
                admitted_artifact_blake3: parse_hex32_strict(
                    &admitted.artifact_blake3,
                    "admitted.artifact_blake3",
                )?,
                policy_blake3: policy_b3_bytes,
                has_pinned_policy_digest: policy_pinned,
                pinned_policy_blake3: pinned_policy_bytes,
                require_policy_pin: matches!(
                    pin_requirement,
                    PolicyPinRequirement::RequireCryptographicPin
                ),
            };
            noble_pcc_core::firewall_http_core::verify_execd_library_admit_binding(&binding)
                .map_err(|err| match err {
                    noble_pcc_core::firewall_http_core::HttpCoreError::ExecdNpkgDigestMismatch => {
                        FirewallError::new(
                            E_POLICY_UNVERIFIED,
                            format!(
                                "on-disk .npkg BLAKE3 `{}` disagrees with noble-execd admitted `{}`",
                                encode_hex(&computed_npkg_hash),
                                admitted.npkg_blake3
                            ),
                        )
                    }
                    noble_pcc_core::firewall_http_core::HttpCoreError::PolicyPinRequired => {
                        FirewallError::new(
                            E_POLICY_UNVERIFIED,
                            "policy.json is unauthenticated: supply --expected-policy-blake3 or pin `policy_blake3` in .npkg metadata",
                        )
                    }
                    _ => FirewallError::new(
                        E_POLICY_UNVERIFIED,
                        "on-disk .npkg container digests or policy pin disagreed with noble-execd LibraryAdmit response",
                    ),
                })?;
            if let Some(req_sym) = policy.expected_npkg_symbol() {
                if !admitted.verified_symbols.iter().any(|s| s == req_sym) {
                    return Err(FirewallError::new(
                        E_POLICY_UNVERIFIED,
                        format!(
                            "noble-execd admitted .npkg missing required symbol `{req_sym}`"
                        ),
                    ));
                }
            }
            Ok(VerifiedPolicyBundle {
                auth_mode: "noble_execd_library_admit".to_string(),
                npkg_blake3: admitted.npkg_blake3,
                header_blake3: admitted.header_blake3,
                spec_id: admitted.spec_id,
                contract_id: admitted.contract_id,
                abi_id: admitted.abi_id,
                artifact_blake3: admitted.artifact_blake3,
                verified_symbols: admitted.verified_symbols,
                policy_blake3,
                policy_pinned,
                policy,
            })
        }
        PolicyAuthMode::KeylessBlake3Pin {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        }
        | PolicyAuthMode::PinnedLmsSignature {
            pubkey: _,
            signature: _,
        }
        | PolicyAuthMode::PinnedHssSignature {
            pubkey: _,
            signature: _,
        }
        | PolicyAuthMode::LmsPubkey(_)
        | PolicyAuthMode::PinnedSpecZeroKey(_)
        | PolicyAuthMode::LmsPubkeyAndPinnedSpec {
            pubkey: _,
            pinned_specs: _,
        } => {
            let npkg_bytes =
                read_regular_file_bounded(npkg_path, NPKG_MAX_FILE_BYTES, "gatekeeper .npkg")?;
            authenticate_policy_bundle_bytes_with_requirement(
                &npkg_bytes,
                policy,
                auth_mode,
                expected_policy_blake3,
                pin_requirement,
            )
        }
    }
}

fn check_required_symbol(
    policy: &FirewallPolicy,
    verified_symbols: &[String],
) -> Result<(), FirewallError> {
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
    Ok(())
}

/// Pure `#![no_std]` container authentication directly on `noble_verify_core::npkg_core`
/// + `noble_verify_core::pqc_lms`, shared identically by bare-metal (`--no-default-features`)
/// and `posix-host` builds.
fn authenticate_policy_bundle_core_bytes(
    npkg_bytes: &[u8],
    policy: FirewallPolicy,
    core_auth: &NpkgCoreAuth<'_>,
    cli_pinned: bool,
    pin_requirement: PolicyPinRequirement,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    let view = verify_npkg_container_bytes(npkg_bytes, core_auth)
        .map_err(|e| FirewallError::from_verify_core(&e))?;

    let computed_npkg_blake3 = blake3::hash(npkg_bytes).to_hex().to_string();
    let mut verified_symbols = Vec::with_capacity(view.symbols().len());
    for sym in view.symbols() {
        verified_symbols.push(sym.name().to_owned());
    }
    check_required_symbol(&policy, &verified_symbols)?;

    let auth_label = match view.auth_verdict() {
        NpkgAuthVerdict::Unauthenticated => {
            return Err(FirewallError::new(
                E_NPKG_ADMISSION_FAILED,
                "gatekeeper .npkg bundle was not authenticated (no signature and no byte pin)",
            ))
        }
        NpkgAuthVerdict::KeylessBlake3Pin => "keyless_blake3_pin",
        NpkgAuthVerdict::LmsVerified(_) => "pinned_lms_signature",
        NpkgAuthVerdict::HssVerified(_) => "pinned_hss_signature",
    };

    let policy_blake3 = policy.canonical_blake3_hex();
    let metadata_pinned = check_npkg_metadata_policy_binding(view.metadata_slice(), &policy_blake3)?;
    let policy_pinned = cli_pinned || metadata_pinned;
    enforce_policy_pin_requirement(policy_pinned, pin_requirement)?;
    Ok(VerifiedPolicyBundle {
        auth_mode: auth_label.to_owned(),
        npkg_blake3: computed_npkg_blake3,
        header_blake3: encode_hex(view.header_blake3()),
        spec_id: encode_hex(view.spec_id()),
        contract_id: encode_hex(view.contract_id()),
        abi_id: encode_hex(view.abi_id()),
        artifact_blake3: encode_hex(view.artifact_blake3()),
        verified_symbols,
        policy_blake3,
        policy_pinned,
        policy,
    })
}

/// Authenticate in-memory `.npkg` gatekeeper bytes via `noble-verify-core` (keyless BLAKE3 pin
/// and SP 800-208 LMS/HSS in `#![no_std]`) or `noble-witness-check` (in `posix-host` mode),
/// and bind the verified witness to `policy`.
pub fn authenticate_policy_bundle_bytes(
    npkg_bytes: &[u8],
    policy: FirewallPolicy,
    auth_mode: &PolicyAuthMode,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    authenticate_policy_bundle_bytes_with_requirement(
        npkg_bytes,
        policy,
        auth_mode,
        None,
        PolicyPinRequirement::AllowUnpinnedExplicit,
    )
}

/// Authenticate in-memory `.npkg` gatekeeper bytes with an optional `--expected-policy-blake3`
/// cryptographic pin binding `policy`.
pub fn authenticate_policy_bundle_bytes_with_policy_pin(
    npkg_bytes: &[u8],
    policy: FirewallPolicy,
    auth_mode: &PolicyAuthMode,
    expected_policy_blake3: Option<&str>,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    authenticate_policy_bundle_bytes_with_requirement(
        npkg_bytes,
        policy,
        auth_mode,
        expected_policy_blake3,
        PolicyPinRequirement::AllowUnpinnedExplicit,
    )
}

/// Authenticate in-memory `.npkg` gatekeeper bytes with explicit [`PolicyPinRequirement`].
pub fn authenticate_policy_bundle_bytes_with_requirement(
    npkg_bytes: &[u8],
    policy: FirewallPolicy,
    auth_mode: &PolicyAuthMode,
    expected_policy_blake3: Option<&str>,
    pin_requirement: PolicyPinRequirement,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    let policy_blake3 = policy.canonical_blake3_hex();
    let cli_pinned = check_expected_policy_blake3(&policy_blake3, expected_policy_blake3)?;
    match auth_mode {
        PolicyAuthMode::KeylessBlake3Pin {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => authenticate_policy_bundle_core_bytes(
            npkg_bytes,
            policy,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: *expected_spec_id,
                expected_exec_text_blake3: *expected_exec_text_blake3,
                expected_artifact_blake3: *expected_artifact_blake3,
            },
            cli_pinned,
            pin_requirement,
        ),
        PolicyAuthMode::PinnedLmsSignature { pubkey, signature } => {
            authenticate_policy_bundle_core_bytes(
                npkg_bytes,
                policy,
                &NpkgCoreAuth::PinnedLmsSignature { pubkey, signature },
                cli_pinned,
                pin_requirement,
            )
        }
        PolicyAuthMode::PinnedHssSignature { pubkey, signature } => {
            authenticate_policy_bundle_core_bytes(
                npkg_bytes,
                policy,
                &NpkgCoreAuth::PinnedHssSignature { pubkey, signature },
                cli_pinned,
                pin_requirement,
            )
        }
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::LmsPubkey(pk) => authenticate_policy_bundle_witness_bytes(
            npkg_bytes,
            policy,
            NpkgAuthPolicy::LmsPubkey(pk),
            cli_pinned,
            pin_requirement,
        ),
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::PinnedSpecZeroKey(ps) => authenticate_policy_bundle_witness_bytes(
            npkg_bytes,
            policy,
            NpkgAuthPolicy::PinnedSpecZeroKey(ps),
            cli_pinned,
            pin_requirement,
        ),
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::LmsPubkeyAndPinnedSpec {
            pubkey,
            pinned_specs,
        } => authenticate_policy_bundle_witness_bytes(
            npkg_bytes,
            policy,
            NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
                pubkey,
                pinned_specs,
            },
            cli_pinned,
            pin_requirement,
        ),
        #[cfg(feature = "posix-host")]
        PolicyAuthMode::ExecdLibraryAdmit {
            socket_path: _,
            expected_npkg_blake3_hex: _,
        } => Err(FirewallError::new(
            E_POLICY_UNVERIFIED,
            "ExecdLibraryAdmit requires a filesystem .npkg path via authenticate_policy_bundle_from_paths",
        )),
    }
}

#[cfg(feature = "posix-host")]
fn authenticate_policy_bundle_witness_bytes(
    npkg_bytes: &[u8],
    policy: FirewallPolicy,
    witness_auth: NpkgAuthPolicy<'_>,
    cli_pinned: bool,
    pin_requirement: PolicyPinRequirement,
) -> Result<VerifiedPolicyBundle, FirewallError> {
    // Share the `#![no_std]` container verifier as an authoritative fail-closed structural
    // pre-check before delegating ELF64/receipt/approval verification to `noble-witness-check`.
    let core_view = verify_npkg_structural_bytes(npkg_bytes)
        .map_err(|e| FirewallError::from_verify_core(&e))?;

    let witness = verify_npkg_bytes_with_policy(&NpkgVerifyPolicyRequest {
        npkg_bytes,
        auth: witness_auth,
        manifest_override_json: None,
        symbol_receipts_override_json: None,
        replay_policy: NpkgReplayPolicy::StaticUnreplayed,
    })
    .map_err(|e| FirewallError::from_witness(&e))?;

    // This path asks for static authentication, never proof admission, so every text byte
    // is unverified (audit F7: the checker used to report 0) and the count is no condition.
    // Symbol coverage here means every exported symbol is authenticated.
    if !witness.authenticated()
        || witness.exported_symbol_count() == 0
        || witness.authenticated_symbol_count() != witness.exported_symbol_count()
        || !witness.wx_clean()
    {
        return Err(FirewallError::new(
            E_NPKG_ADMISSION_FAILED,
            "gatekeeper .npkg failed authentication, symbol coverage or W^X",
        ));
    }

    if encode_hex(core_view.header_blake3()) != witness.header_blake3()
        || encode_hex(core_view.spec_id()) != witness.spec_id()
        || encode_hex(core_view.contract_id()) != witness.contract_id()
        || encode_hex(core_view.abi_id()) != witness.abi_id()
        || encode_hex(core_view.artifact_blake3()) != witness.artifact_blake3()
    {
        return Err(FirewallError::new(
            E_NPKG_ADMISSION_FAILED,
            "noble-verify-core container digests disagreed with noble-witness-check witness",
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
        verified_symbols.push(sym.name().to_owned());
    }
    check_required_symbol(&policy, &verified_symbols)?;

    let policy_blake3 = policy.canonical_blake3_hex();
    let metadata_pinned =
        check_npkg_metadata_policy_binding(core_view.metadata_slice(), &policy_blake3)?;
    let policy_pinned = cli_pinned || metadata_pinned;
    enforce_policy_pin_requirement(policy_pinned, pin_requirement)?;
    Ok(VerifiedPolicyBundle {
        auth_mode: witness.auth_mode().to_owned(),
        npkg_blake3: computed_npkg_blake3,
        header_blake3: witness.header_blake3().to_owned(),
        spec_id: witness.spec_id().to_owned(),
        contract_id: witness.contract_id().to_owned(),
        abi_id: witness.abi_id().to_owned(),
        artifact_blake3: witness.artifact_blake3().to_owned(),
        verified_symbols,
        policy_blake3,
        policy_pinned,
        policy,
    })
}

#[cfg(test)]
pub(crate) fn build_test_minimal_npkg(
    metadata: &[u8],
) -> (Vec<u8>, [u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32]) {
    let exec_text = alloc::vec![0xC3u8; 16];
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let spec_id = [0x11u8; 32];
    let contract_id = [0x22u8; 32];
    let abi_id = [0x33u8; 32];
    let payload = b"policy-unit-payload";
    let artifact_b3 = *blake3::hash(payload).as_bytes();

    let mut sym_entry = alloc::vec![0u8; noble_verify_core::npkg_core::NPKG_SYMTAB_ENTRY_SIZE];
    sym_entry[..14].copy_from_slice(b"mcp_gatekeeper");
    sym_entry[64..68].copy_from_slice(&0u32.to_le_bytes());
    sym_entry[68..72].copy_from_slice(&16u32.to_le_bytes());
    sym_entry[72..76].copy_from_slice(&64u32.to_le_bytes());
    sym_entry[80..86].copy_from_slice(b"x86_64");

    let symtab_off = 512usize;
    let metadata_off = (symtab_off + sym_entry.len() + 7) & !7;
    let exec_off = 4096usize;
    let mut npkg = alloc::vec![0u8; exec_off];
    npkg[symtab_off..symtab_off + sym_entry.len()].copy_from_slice(&sym_entry);
    npkg[metadata_off..metadata_off + metadata.len()].copy_from_slice(metadata);
    npkg.extend_from_slice(&exec_text);
    let payload_off = (npkg.len() + 4095) & !4095;
    npkg.resize(payload_off, 0);
    npkg.extend_from_slice(payload);
    let total_len = npkg.len() as u64;

    let flags: u32 = noble_verify_core::npkg_core::NPKG_FLAG_HAS_EXEC_TEXT
        | noble_verify_core::npkg_core::NPKG_FLAG_ELF_DYN;
    npkg[0..8].copy_from_slice(b"NPKG\x01\x00\x00\x00");
    npkg[8..12].copy_from_slice(&1u32.to_le_bytes());
    npkg[12..16].copy_from_slice(&flags.to_le_bytes());
    npkg[16..48].copy_from_slice(&spec_id);
    npkg[48..80].copy_from_slice(&contract_id);
    npkg[80..112].copy_from_slice(&abi_id);
    npkg[112..144].copy_from_slice(&artifact_b3);
    npkg[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    npkg[152..156].copy_from_slice(&1u32.to_le_bytes());
    npkg[156..160]
        .copy_from_slice(&(noble_verify_core::npkg_core::NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    npkg[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    npkg[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    npkg[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    npkg[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    npkg[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
    npkg[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    npkg[240..248].copy_from_slice(&total_len.to_le_bytes());
    npkg[256..288].copy_from_slice(blake3::hash(&sym_entry).as_bytes());
    npkg[288..320].copy_from_slice(blake3::hash(metadata).as_bytes());
    npkg[320..352].copy_from_slice(&artifact_b3);
    npkg[352..384].copy_from_slice(&exec_b3);
    npkg[384..416].copy_from_slice(blake3::hash(b"").as_bytes());
    npkg[416..448].copy_from_slice(blake3::hash(b"").as_bytes());
    let hdr_b3 = *blake3::hash(&npkg[0..480]).as_bytes();
    npkg[480..512].copy_from_slice(&hdr_b3);

    (npkg, hdr_b3, spec_id, contract_id, abi_id, artifact_b3, exec_b3)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_minimal_npkg_with_metadata(metadata: &[u8]) -> (Vec<u8>, [u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32], [u8; 32]) {
        build_test_minimal_npkg(metadata)
    }

    #[test]
    fn metadata_policy_binding_fails_closed_on_non_json_null_and_strict_unpinned() {
        let policy = parse_firewall_policy_json(
            br#"{"schema":"noble-agent-firewall-policy/v1","policy_name":"policy-unit","max_payload_bytes":4096,"max_json_depth":8,"allowed_methods":["ping"],"allowed_tools":[],"blocked_ingress_patterns":[],"extra_blocked_egress_substrings":[],"block_host_paths":true,"require_expected_symbol":"mcp_gatekeeper"}"#,
        )
        .expect("policy");
        let policy_b3 = policy.canonical_blake3_hex();

        // 1. Non-JSON metadata MUST fail closed (never silently ignored).
        let err = check_npkg_metadata_policy_binding(b"not-valid-json{{{", &policy_b3)
            .expect_err("non-JSON metadata MUST fail closed");
        assert_eq!(err.code(), E_POLICY_UNVERIFIED);

        // 2. Explicit `"policy_blake3": null` MUST fail closed.
        let err_null =
            check_npkg_metadata_policy_binding(br#"{"schema":"v1","policy_blake3":null}"#, &policy_b3)
                .expect_err("null policy_blake3 MUST fail closed");
        assert_eq!(err_null.code(), E_POLICY_UNVERIFIED);

        // 3. RequireCryptographicPin rejects unpinned policy.json.
        let (npkg_unpinned, _hdr, spec_id, _cid, _aid, art_b3, exec_b3) =
            build_minimal_npkg_with_metadata(br#"{"schema":"npkg-metadata/v1"}"#);
        let auth = PolicyAuthMode::KeylessBlake3Pin {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: exec_b3,
            expected_artifact_blake3: Some(art_b3),
        };
        let err_unpinned = authenticate_policy_bundle_bytes_with_requirement(
            &npkg_unpinned,
            policy.clone(),
            &auth,
            None,
            PolicyPinRequirement::RequireCryptographicPin,
        )
        .expect_err("RequireCryptographicPin MUST reject unpinned policy.json");
        assert_eq!(err_unpinned.code(), E_POLICY_UNVERIFIED);

        // 4. Matching metadata policy_blake3 satisfies RequireCryptographicPin.
        let pinned_meta = format!(r#"{{"schema":"npkg-metadata/v1","policy_blake3":"{policy_b3}"}}"#);
        let (npkg_pinned, _hdr2, spec_id2, _cid2, _aid2, art_b3_2, exec_b3_2) =
            build_minimal_npkg_with_metadata(pinned_meta.as_bytes());
        let bundle = authenticate_policy_bundle_bytes_with_requirement(
            &npkg_pinned,
            policy,
            &PolicyAuthMode::KeylessBlake3Pin {
                expected_spec_id: spec_id2,
                expected_exec_text_blake3: exec_b3_2,
                expected_artifact_blake3: Some(art_b3_2),
            },
            None,
            PolicyPinRequirement::RequireCryptographicPin,
        )
        .expect("metadata-pinned policy must pass RequireCryptographicPin");
        assert!(bundle.is_policy_pinned());
    }

    #[cfg(feature = "posix-host")]
    #[test]
    fn execd_library_admit_rejects_mismatched_policy_metadata_fail_closed() {
        use std::io::{Read as _, Write as _};
        use std::os::unix::net::UnixListener;

        let dir = std::env::temp_dir().join(format!(
            "noble-afw-execd-meta-mismatch-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("mkdir");

        let policy_path = dir.join("policy.json");
        std::fs::write(
            &policy_path,
            br#"{"schema":"noble-agent-firewall-policy/v1","policy_name":"execd-unit","max_payload_bytes":4096,"max_json_depth":8,"allowed_methods":["ping"],"allowed_tools":[],"blocked_ingress_patterns":[],"extra_blocked_egress_substrings":[],"block_host_paths":true,"require_expected_symbol":"mcp_gatekeeper"}"#,
        )
        .expect("write policy");

        let wrong_policy_b3 = "0".repeat(64);
        let meta = format!(r#"{{"schema":"npkg-metadata/v1","policy_blake3":"{wrong_policy_b3}"}}"#);
        let (npkg_bytes, hdr_b3, spec_id, contract_id, abi_id, art_b3, exec_b3) =
            build_minimal_npkg_with_metadata(meta.as_bytes());
        let npkg_b3 = blake3::hash(&npkg_bytes).to_hex().to_string();
        let npkg_path = dir.join("gatekeeper.npkg");
        std::fs::write(&npkg_path, &npkg_bytes).expect("write npkg");

        let sock_path = dir.join("execd.sock");
        let listener = UnixListener::bind(&sock_path).expect("bind mock execd");
        let npkg_b3_srv = npkg_b3.clone();
        let srv = std::thread::spawn(move || {
            let (mut conn, _) = listener.accept().expect("accept");
            let mut len_buf = [0u8; 4];
            conn.read_exact(&mut len_buf).expect("read len");
            let req_len = u32::from_be_bytes(len_buf) as usize;
            let mut req_buf = vec![0u8; req_len];
            conn.read_exact(&mut req_buf).expect("read req");
            let resp = serde_json::json!({
                "kind": "admitted",
                "schema": "noble-execd-rpc/v2",
                "authenticated": true,
                "execution_authorized": true,
                "live_replayed": false,
                "independent_kernel_verified": false,
                "cache_hit": true,
                "fsverity_enabled": false,
                "npkg_blake3": npkg_b3_srv,
                "header_blake3": encode_hex(&hdr_b3),
                "spec_id": encode_hex(&spec_id),
                "contract_id": encode_hex(&contract_id),
                "abi_id": encode_hex(&abi_id),
                "artifact_blake3": encode_hex(&art_b3),
                "exec_text_off": 4096,
                "exec_text_len": 16,
                "exec_text_blake3": encode_hex(&exec_b3),
                "payload_cache_path": "/var/cache/noble-exec/test.elf",
                "executable_entry_vaddr": null,
                "symtab_json": "[]",
                "symbols": [{
                    "name": "mcp_gatekeeper",
                    "offset": 0,
                    "size": 16,
                    "stack_bound": 64,
                    "isa": "x86_64",
                    "vaddr": 4096,
                    "slice_blake3": encode_hex(&exec_b3),
                }]
            });
            let resp_bytes = serde_json::to_vec(&resp).expect("encode resp");
            let resp_len = u32::try_from(resp_bytes.len()).expect("len");
            conn.write_all(&resp_len.to_be_bytes()).expect("write len");
            conn.write_all(&resp_bytes).expect("write body");
            conn.flush().expect("flush");
        });

        let err = authenticate_policy_bundle_from_paths(
            &npkg_path,
            &policy_path,
            &PolicyAuthMode::ExecdLibraryAdmit {
                socket_path: sock_path,
                expected_npkg_blake3_hex: Some(npkg_b3),
            },
        )
        .expect_err("ExecdLibraryAdmit with mismatched policy_blake3 metadata MUST be rejected");
        assert_eq!(err.code(), E_POLICY_UNVERIFIED);

        srv.join().expect("join mock execd");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
