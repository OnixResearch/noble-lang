#![forbid(unsafe_code)]
//! BLAKE3-chained tamper-evident audit log for `noble-agent-firewall`.
//!
//! Every ingress and egress decision produces an [`AuditChainEntry`] chained with
//! domain-separated BLAKE3 over EVERY field (zero `..` struct wildcards!).

use std::io::Write as _;
#[cfg(unix)]
use std::os::unix::fs::OpenOptionsExt as _;

use serde::{Deserialize, Serialize};

use crate::error::{
    FirewallError, E_AUDIT_CAPACITY, E_AUDIT_CHAIN_TAMPERED, E_IO, E_NOT_REGULAR_FILE,
    E_SYMLINK_REJECTED,
};
use crate::strict_json::parse_strict_json_object_bounded;

#[cfg(target_os = "linux")]
const O_NOFOLLOW_FLAG: i32 = 0o400_000;

#[cfg(target_os = "linux")]
const ELOOP_ERRNO: i32 = 40;

const MAX_AUDIT_LINE_BYTES: usize = 64 * 1024;

pub const AUDIT_CHAIN_SCHEMA: &str = "noble-agent-firewall-audit/v1";
const AUDIT_HASH_DOMAIN: &[u8] = b"noble-agent-firewall-audit-entry/v1\0";
pub const GENESIS_PREV_HASH_HEX: &str =
    "0000000000000000000000000000000000000000000000000000000000000000";

/// Maximum entries retained in the in-memory bounded audit chain.
pub const MAX_IN_MEMORY_AUDIT_ENTRIES: usize = 65_536;

/// Closed enum for decision outcomes recorded in the audit chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AuditOutcome {
    Allow,
    Deny,
}

impl AuditOutcome {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Allow => "allow",
            Self::Deny => "deny",
        }
    }
}

/// Closed enum for inspection direction recorded in the audit chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AuditDirection {
    IngressRequest,
    EgressResponse,
}

impl AuditDirection {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::IngressRequest => "ingress_request",
            Self::EgressResponse => "egress_response",
        }
    }
}

/// Immutable BLAKE3-chained audit entry.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AuditChainEntry {
    pub schema: String,
    pub seq: u64,
    pub direction: AuditDirection,
    pub outcome: AuditOutcome,
    pub error_code: String,
    pub reason: String,
    pub method: String,
    pub tool_name: String,
    pub payload_blake3: String,
    pub policy_blake3: String,
    pub npkg_blake3: String,
    pub prev_entry_blake3: String,
    pub entry_blake3: String,
}

/// Explicit input struct for computing an entry's canonical BLAKE3 chain hash.
pub struct AuditHashFields<'a> {
    pub schema: &'a str,
    pub seq: u64,
    pub direction: AuditDirection,
    pub outcome: AuditOutcome,
    pub error_code: &'a str,
    pub reason: &'a str,
    pub method: &'a str,
    pub tool_name: &'a str,
    pub payload_blake3: &'a str,
    pub policy_blake3: &'a str,
    pub npkg_blake3: &'a str,
    pub prev_entry_blake3: &'a str,
}

/// Compute the deterministic domain-separated BLAKE3 digest over EVERY field of an audit entry.
/// Destructures every field explicitly (ZERO `..` wildcards) so adding a field is a compile error.
pub fn compute_audit_entry_blake3(fields: &AuditHashFields<'_>) -> String {
    let AuditHashFields {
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
    } = fields;

    let mut hasher = blake3::Hasher::new();
    hasher.update(AUDIT_HASH_DOMAIN);
    hash_len_prefixed(&mut hasher, schema.as_bytes());
    hasher.update(&seq.to_le_bytes());
    hash_len_prefixed(&mut hasher, direction.as_str().as_bytes());
    hash_len_prefixed(&mut hasher, outcome.as_str().as_bytes());
    hash_len_prefixed(&mut hasher, error_code.as_bytes());
    hash_len_prefixed(&mut hasher, reason.as_bytes());
    hash_len_prefixed(&mut hasher, method.as_bytes());
    hash_len_prefixed(&mut hasher, tool_name.as_bytes());
    hash_len_prefixed(&mut hasher, payload_blake3.as_bytes());
    hash_len_prefixed(&mut hasher, policy_blake3.as_bytes());
    hash_len_prefixed(&mut hasher, npkg_blake3.as_bytes());
    hash_len_prefixed(&mut hasher, prev_entry_blake3.as_bytes());
    hasher.finalize().to_hex().to_string()
}

fn hash_len_prefixed(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let mut len_bytes = [0u8; 8];
    let native = bytes.len().to_le_bytes();
    let copy_len = native.len().min(len_bytes.len());
    len_bytes[..copy_len].copy_from_slice(&native[..copy_len]);
    hasher.update(&len_bytes);
    hasher.update(bytes);
}

/// Sealed report minted SOLELY by [`verify_audit_chain`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedAuditChainReport {
    entries_verified: usize,
    head_blake3: String,
    policy_blake3: String,
    npkg_blake3: String,
}

impl VerifiedAuditChainReport {
    pub const fn entries_verified(&self) -> usize {
        self.entries_verified
    }
    pub fn head_blake3(&self) -> &str {
        &self.head_blake3
    }
    pub fn policy_blake3(&self) -> &str {
        &self.policy_blake3
    }
    pub fn npkg_blake3(&self) -> &str {
        &self.npkg_blake3
    }
}

/// Verify an entire slice of [`AuditChainEntry`] records from genesis (`seq = 0`) to tip,
/// rejecting any 1-bit tamper, reordering, gap, policy-digest mismatch, or hash mismatch.
pub fn verify_audit_chain(
    entries: &[AuditChainEntry],
    expected_policy_blake3: &str,
    expected_npkg_blake3: Option<&str>,
) -> Result<VerifiedAuditChainReport, FirewallError> {
    let mut expected_prev = GENESIS_PREV_HASH_HEX.to_string();
    let mut observed_npkg = String::new();

    for (idx, entry) in entries.iter().enumerate() {
        let AuditChainEntry {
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
            entry_blake3,
        } = entry;

        if schema != AUDIT_CHAIN_SCHEMA {
            return Err(FirewallError::new(
                E_AUDIT_CHAIN_TAMPERED,
                format!("entry {idx}: unexpected schema `{schema}`"),
            ));
        }
        let expected_seq = u64::try_from(idx).map_err(|_| {
            FirewallError::new(E_AUDIT_CHAIN_TAMPERED, "audit entry index exceeds u64")
        })?;
        if *seq != expected_seq {
            return Err(FirewallError::new(
                E_AUDIT_CHAIN_TAMPERED,
                format!("entry {idx}: seq mismatch (got {seq}, expected {expected_seq})"),
            ));
        }
        if policy_blake3 != expected_policy_blake3 {
            return Err(FirewallError::new(
                E_AUDIT_CHAIN_TAMPERED,
                format!("entry {idx}: policy_blake3 `{policy_blake3}` != expected `{expected_policy_blake3}`"),
            ));
        }
        if let Some(exp_npkg) = expected_npkg_blake3 {
            if npkg_blake3 != exp_npkg {
                return Err(FirewallError::new(
                    E_AUDIT_CHAIN_TAMPERED,
                    format!("entry {idx}: npkg_blake3 `{npkg_blake3}` != expected `{exp_npkg}`"),
                ));
            }
        }
        if idx == 0 {
            observed_npkg = npkg_blake3.clone();
        } else if npkg_blake3 != &observed_npkg {
            return Err(FirewallError::new(
                E_AUDIT_CHAIN_TAMPERED,
                format!("entry {idx}: npkg_blake3 drifted mid-chain"),
            ));
        }
        if prev_entry_blake3 != &expected_prev {
            return Err(FirewallError::new(
                E_AUDIT_CHAIN_TAMPERED,
                format!(
                    "entry {idx}: prev_entry_blake3 `{prev_entry_blake3}` != expected `{expected_prev}`"
                ),
            ));
        }
        let recomputed = compute_audit_entry_blake3(&AuditHashFields {
            schema,
            seq: *seq,
            direction: *direction,
            outcome: *outcome,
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
            return Err(FirewallError::new(
                E_AUDIT_CHAIN_TAMPERED,
                format!(
                    "entry {idx}: entry_blake3 `{entry_blake3}` != recomputed `{recomputed}`"
                ),
            ));
        }
        expected_prev = recomputed;
    }

    Ok(VerifiedAuditChainReport {
        entries_verified: entries.len(),
        head_blake3: expected_prev,
        policy_blake3: expected_policy_blake3.to_string(),
        npkg_blake3: observed_npkg,
    })
}

/// Append-only BLAKE3-chained audit log with bounded in-memory retention and optional NDJSON sink.
pub struct AuditLogChain {
    entries: Vec<AuditChainEntry>,
    head_blake3: String,
    next_seq: u64,
    max_entries: usize,
    sink_path: Option<std::path::PathBuf>,
}

impl AuditLogChain {
    pub fn new(sink_path: Option<std::path::PathBuf>, max_entries: usize) -> Self {
        let bounded_cap = max_entries.clamp(1, MAX_IN_MEMORY_AUDIT_ENTRIES);
        Self {
            entries: Vec::with_capacity(bounded_cap.min(256)),
            head_blake3: GENESIS_PREV_HASH_HEX.to_string(),
            next_seq: 0,
            max_entries: bounded_cap,
            sink_path,
        }
    }

    pub fn entries(&self) -> &[AuditChainEntry] {
        &self.entries
    }

    pub fn head_blake3(&self) -> &str {
        &self.head_blake3
    }

    pub fn append(
        &mut self,
        direction: AuditDirection,
        outcome: AuditOutcome,
        error_code: &str,
        reason: &str,
        method: &str,
        tool_name: &str,
        payload_blake3: &str,
        policy_blake3: &str,
        npkg_blake3: &str,
    ) -> Result<AuditChainEntry, FirewallError> {
        if self.entries.len() >= self.max_entries {
            return Err(FirewallError::new(
                E_AUDIT_CAPACITY,
                format!("audit log reached bounded capacity {}", self.max_entries),
            ));
        }
        let seq = self.next_seq;
        let prev_entry_blake3 = self.head_blake3.clone();
        let entry_blake3 = compute_audit_entry_blake3(&AuditHashFields {
            schema: AUDIT_CHAIN_SCHEMA,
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
            prev_entry_blake3: &prev_entry_blake3,
        });
        let entry = AuditChainEntry {
            schema: AUDIT_CHAIN_SCHEMA.to_string(),
            seq,
            direction,
            outcome,
            error_code: error_code.to_string(),
            reason: reason.to_string(),
            method: method.to_string(),
            tool_name: tool_name.to_string(),
            payload_blake3: payload_blake3.to_string(),
            policy_blake3: policy_blake3.to_string(),
            npkg_blake3: npkg_blake3.to_string(),
            prev_entry_blake3,
            entry_blake3: entry_blake3.clone(),
        };

        if let Some(ref path) = self.sink_path {
            let line = serde_json::to_string(&entry).map_err(|e| {
                FirewallError::new(E_IO, format!("failed serializing audit entry: {e}"))
            })?;
            let mut opts = std::fs::OpenOptions::new();
            opts.create(true).append(true);
            #[cfg(unix)]
            {
                opts.mode(0o600);
            }
            #[cfg(target_os = "linux")]
            {
                opts.custom_flags(O_NOFOLLOW_FLAG);
            }
            let mut file = opts.open(path).map_err(|e| {
                #[cfg(target_os = "linux")]
                if e.raw_os_error() == Some(ELOOP_ERRNO) {
                    return FirewallError::new(
                        E_SYMLINK_REJECTED,
                        format!("refusing symlink audit sink `{}`", path.display()),
                    );
                }
                FirewallError::new(
                    E_IO,
                    format!("failed opening audit sink `{}`: {e}", path.display()),
                )
            })?;
            let meta = file.metadata().map_err(|e| {
                FirewallError::new(
                    E_IO,
                    format!("fstat failed for audit sink `{}`: {e}", path.display()),
                )
            })?;
            if !meta.file_type().is_file() {
                return Err(FirewallError::new(
                    E_NOT_REGULAR_FILE,
                    format!("audit sink `{}` is not a regular file", path.display()),
                ));
            }
            if seq == 0 && meta.len() > 0 {
                return Err(FirewallError::new(
                    E_AUDIT_CHAIN_TAMPERED,
                    format!(
                        "refusing to fork new genesis (seq=0) onto non-empty audit sink `{}` ({} B)",
                        path.display(),
                        meta.len()
                    ),
                ));
            }
            writeln!(file, "{line}").map_err(|e| {
                FirewallError::new(
                    E_IO,
                    format!("failed writing audit sink `{}`: {e}", path.display()),
                )
            })?;
            file.flush().map_err(|e| {
                FirewallError::new(
                    E_IO,
                    format!("failed flushing audit sink `{}`: {e}", path.display()),
                )
            })?;
        }

        self.head_blake3 = entry_blake3;
        self.next_seq = self.next_seq.saturating_add(1);
        self.entries.push(entry.clone());
        Ok(entry)
    }
}

/// Parse an NDJSON audit log file and verify its complete BLAKE3 hash chain.
pub fn parse_and_verify_audit_ndjson(
    raw_ndjson: &str,
    expected_policy_blake3: &str,
    expected_npkg_blake3: Option<&str>,
) -> Result<VerifiedAuditChainReport, FirewallError> {
    let mut entries = Vec::new();
    for (line_no, raw_line) in raw_ndjson.lines().enumerate() {
        let trimmed = raw_line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if entries.len() >= MAX_IN_MEMORY_AUDIT_ENTRIES {
            return Err(FirewallError::new(
                E_AUDIT_CAPACITY,
                format!("audit NDJSON exceeds max {MAX_IN_MEMORY_AUDIT_ENTRIES} entries"),
            ));
        }
        let strict_val =
            parse_strict_json_object_bounded(trimmed.as_bytes(), MAX_AUDIT_LINE_BYTES, 8)
                .map_err(|e| {
                    FirewallError::new(
                        E_AUDIT_CHAIN_TAMPERED,
                        format!(
                            "audit line {} failed strict JSON parse ({}): {}",
                            line_no.saturating_add(1),
                            e.code(),
                            e.message()
                        ),
                    )
                })?;
        let entry: AuditChainEntry = serde_json::from_value(strict_val).map_err(|e| {
            FirewallError::new(
                E_AUDIT_CHAIN_TAMPERED,
                format!("audit line {} invalid JSON: {e}", line_no.saturating_add(1)),
            )
        })?;
        entries.push(entry);
    }
    verify_audit_chain(&entries, expected_policy_blake3, expected_npkg_blake3)
}
