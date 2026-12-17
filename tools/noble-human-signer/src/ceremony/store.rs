#![forbid(unsafe_code)]
//! Crash-safe `0o600` / `O_NOFOLLOW` secret storage and monotonic leaf-index anti-reuse
//! persistence (`state.json` + append-only BLAKE3-chained `leaf_journal.ndjson`).

use std::fs::OpenOptions;
use std::io::Write;
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::Path;

use noble_verify_core::pqc_lms::LmsTreeHeight;
use serde::{Deserialize, Serialize};

use crate::ceremony::{
    validate_ceremony_identifier, CEREMONY_JOURNAL_SCHEMA, CEREMONY_KEY_SCHEMA,
    CEREMONY_STATE_SCHEMA, E_CEREMONY_EXHAUSTED, E_CEREMONY_LEAF_REUSE, E_CEREMONY_STATE_CORRUPT,
};
use crate::hss_signer::{
    acquire_key_dir_lock, atomic_write_file, current_utc_rfc3339, enforce_not_in_git_repo,
    ensure_private_key_dir, read_secret_file, GitRepoKeyGuard, SignerError, ZeroizingString,
    ZeroizingVec, E_SIGNER_BAD_JSON, E_SIGNER_INSECURE_PERMS, E_SIGNER_IO,
    E_SIGNER_SYMLINK_FORBIDDEN,
};

pub const CEREMONY_KEY_FILE: &str = "ceremony_key.json";
pub const CEREMONY_STATE_FILE: &str = "state.json";
pub const CEREMONY_JOURNAL_FILE: &str = "leaf_journal.ndjson";

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const O_NOFOLLOW: i32 = 0x20000;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const O_NOFOLLOW: i32 = 0o100_000;
#[cfg(target_os = "macos")]
const O_NOFOLLOW: i32 = 0x0100;

#[cfg(target_os = "linux")]
const O_NONBLOCK: i32 = 0o4_000;
#[cfg(target_os = "macos")]
const O_NONBLOCK: i32 = 0x0004;

#[cfg(target_os = "linux")]
const ELOOP_ERRNO: i32 = 40;
#[cfg(target_os = "macos")]
const ELOOP_ERRNO: i32 = 62;

/// Immutable LMS secret material stored in `<dir>/ceremony_key.json` (`0o600`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct StoredCeremonyKey {
    pub schema: String,
    pub key_role: String,
    pub ceremony_id: String,
    pub owner: String,
    #[serde(with = "crate::serde_lms::height")]
    pub height: LmsTreeHeight,
    pub tree_i_hex: String,
    pub seed_hex: String,
    pub lms_pubkey_hex: String,
    pub pubkey_blake3: String,
    pub tree_nodes_hex: Vec<String>,
    pub created_at_utc: String,
}

/// Single recorded OTS leaf consumption inside `state.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IssuedLeafRecord {
    pub leaf_index: u32,
    pub target_id: String,
    pub target_digest_blake3: String,
    pub issued_at_utc: String,
    pub chain_blake3: String,
}

/// Deterministic monotonic leaf-index state stored in `<dir>/state.json` (`0o600`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CeremonyLeafState {
    pub schema: String,
    pub pubkey_blake3: String,
    #[serde(with = "crate::serde_lms::height")]
    pub height: LmsTreeHeight,
    pub max_leaves: u32,
    pub next_leaf_index: u32,
    pub state_chain_blake3: String,
    pub issued_leaves: Vec<IssuedLeafRecord>,
    pub last_updated_utc: String,
}

/// Append-only BLAKE3-chained monotonic journal entry (`<dir>/leaf_journal.ndjson`, `0o600`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct LeafJournalEntry {
    pub schema: String,
    pub pubkey_blake3: String,
    pub reserved_leaf_index: u32,
    pub next_leaf_index: u32,
    pub target_id: String,
    pub target_digest_blake3: String,
    pub prev_chain_blake3: String,
    pub chain_blake3: String,
    pub recorded_at_utc: String,
}

pub(crate) fn initial_chain_digest(pubkey_blake3: &str, height: LmsTreeHeight) -> String {
    let seed = format!(
        "noble-ceremony-chain-init/v1\n{}:{pubkey_blake3}\n{}\n",
        pubkey_blake3.len(),
        height.height()
    );
    blake3::hash(seed.as_bytes()).to_hex().to_string()
}

pub(crate) fn step_chain_digest(
    prev_chain_blake3: &str,
    leaf_index: u32,
    target_id: &str,
    target_digest_blake3: &str,
) -> String {
    let payload = format!(
        "noble-ceremony-chain-step/v1\n{}:{prev_chain_blake3}\n{leaf_index}\n{}:{target_id}\n{}:{target_digest_blake3}\n",
        prev_chain_blake3.len(),
        target_id.len(),
        target_digest_blake3.len(),
    );
    blake3::hash(payload.as_bytes()).to_hex().to_string()
}

/// Read current monotonic state from `<key_dir>/state.json` (read-only inspection).
pub fn read_ceremony_leaf_state(
    key_dir: &Path,
    guard: GitRepoKeyGuard,
) -> Result<CeremonyLeafState, SignerError> {
    enforce_not_in_git_repo(key_dir, guard)?;
    let raw = read_secret_file(&key_dir.join(CEREMONY_STATE_FILE))?;
    let state: CeremonyLeafState = serde_json::from_str(&raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse ceremony state.json: {e}")))?;
    if state.schema != CEREMONY_STATE_SCHEMA {
        return Err(SignerError::new(
            E_CEREMONY_STATE_CORRUPT,
            format!("unexpected ceremony state schema `{}`", state.schema),
        ));
    }
    Ok(state)
}

pub(crate) fn write_initial_key_and_state(
    key_dir: &Path,
    stored_key: &StoredCeremonyKey,
    initial_state: &CeremonyLeafState,
) -> Result<String, SignerError> {
    let key_json = ZeroizingVec::new(
        serde_json::to_vec_pretty(stored_key)
            .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize ceremony key: {e}")))?,
    );
    let state_json = serde_json::to_vec_pretty(initial_state)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize ceremony state: {e}")))?;
    let state_blake3 = blake3::hash(&state_json).to_hex().to_string();

    atomic_write_file(&key_dir.join(CEREMONY_KEY_FILE), key_json.as_slice(), 0o600)?;
    atomic_write_file(&key_dir.join(CEREMONY_STATE_FILE), &state_json, 0o600)?;
    atomic_write_file(&key_dir.join(CEREMONY_JOURNAL_FILE), b"", 0o600)?;
    Ok(state_blake3)
}

pub(crate) fn load_stored_key(
    key_dir: &Path,
    expected_role: &str,
) -> Result<StoredCeremonyKey, SignerError> {
    let raw = ZeroizingString::new(read_secret_file(&key_dir.join(CEREMONY_KEY_FILE))?);
    let key: StoredCeremonyKey = serde_json::from_str(raw.as_str())
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse ceremony_key.json: {e}")))?;
    if key.schema != CEREMONY_KEY_SCHEMA || key.key_role != expected_role {
        return Err(SignerError::new(
            E_CEREMONY_STATE_CORRUPT,
            format!(
                "ceremony_key.json schema/role mismatch (got `{}` / `{}`, expected `{CEREMONY_KEY_SCHEMA}` / `{expected_role}`)",
                key.schema, key.key_role
            ),
        ));
    }
    Ok(key)
}

/// Replay `leaf_journal.ndjson` and return `(expected_next_leaf_index, latest_chain_blake3, tail)`.
fn replay_leaf_journal_with_tail(
    journal_path: &Path,
    pubkey_blake3: &str,
    height: LmsTreeHeight,
) -> Result<(u32, String, Option<LeafJournalEntry>), SignerError> {
    let raw = read_secret_file(journal_path)?;
    let mut expected_leaf = 0u32;
    let mut chain = initial_chain_digest(pubkey_blake3, height);
    let mut last_entry: Option<LeafJournalEntry> = None;
    for (line_no, line) in raw.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let entry: LeafJournalEntry = serde_json::from_str(line).map_err(|e| {
            SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                format!("corrupt leaf_journal.ndjson line {}: {e}", line_no.saturating_add(1)),
            )
        })?;
        let LeafJournalEntry {
            ref schema,
            pubkey_blake3: ref entry_pk_b3,
            reserved_leaf_index,
            next_leaf_index,
            ref target_id,
            ref target_digest_blake3,
            ref prev_chain_blake3,
            ref chain_blake3,
            recorded_at_utc: _,
        } = entry;
        if schema != CEREMONY_JOURNAL_SCHEMA || entry_pk_b3 != pubkey_blake3 {
            return Err(SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                "leaf_journal.ndjson metadata disagrees with ceremony key",
            ));
        }
        if reserved_leaf_index != expected_leaf
            || next_leaf_index != expected_leaf.saturating_add(1)
            || prev_chain_blake3 != &chain
        {
            return Err(SignerError::new(
                E_CEREMONY_LEAF_REUSE,
                format!(
                    "leaf_journal.ndjson discontinuity at leaf {reserved_leaf_index} (expected {expected_leaf})"
                ),
            ));
        }
        let recomputed = step_chain_digest(
            prev_chain_blake3,
            reserved_leaf_index,
            target_id,
            target_digest_blake3,
        );
        if &recomputed != chain_blake3 {
            return Err(SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                format!("leaf_journal.ndjson hash-chain tamper at leaf {reserved_leaf_index}"),
            ));
        }
        expected_leaf = next_leaf_index;
        chain = chain_blake3.clone();
        last_entry = Some(entry);
    }
    Ok((expected_leaf, chain, last_entry))
}

/// Replay `leaf_journal.ndjson` and return `(expected_next_leaf_index, latest_chain_blake3)`.
fn replay_leaf_journal(
    journal_path: &Path,
    pubkey_blake3: &str,
    height: LmsTreeHeight,
) -> Result<(u32, String), SignerError> {
    let (next, chain, _tail) = replay_leaf_journal_with_tail(journal_path, pubkey_blake3, height)?;
    Ok((next, chain))
}

fn append_journal_entry(journal_path: &Path, entry: &LeafJournalEntry) -> Result<(), SignerError> {
    let mut line = serde_json::to_vec(entry)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize journal entry: {e}")))?;
    line.push(b'\n');
    let mut file = OpenOptions::new()
        .append(true)
        .custom_flags(O_NOFOLLOW | O_NONBLOCK)
        .open(journal_path)
        .map_err(|e| {
            if e.raw_os_error() == Some(ELOOP_ERRNO) {
                return SignerError::new(
                    E_SIGNER_SYMLINK_FORBIDDEN,
                    format!("refusing symlink journal `{}`", journal_path.display()),
                );
            }
            SignerError::new(
                E_SIGNER_IO,
                format!("open leaf_journal.ndjson for append: {e}"),
            )
        })?;
    let meta = file.metadata().map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("fstat leaf_journal.ndjson failed: {e}"),
        )
    })?;
    if !meta.file_type().is_file() {
        return Err(SignerError::new(
            E_SIGNER_IO,
            format!("leaf_journal.ndjson `{}` is not a regular file", journal_path.display()),
        ));
    }
    let mode = meta.permissions().mode() & 0o777;
    if (mode & 0o077) != 0 {
        return Err(SignerError::new(
            E_SIGNER_INSECURE_PERMS,
            format!("leaf_journal.ndjson has insecure permissions 0o{:03o} (must be 0o600)", mode),
        ));
    }
    file.write_all(&line)
        .and_then(|()| file.sync_all())
        .map_err(|e| SignerError::new(E_SIGNER_IO, format!("fsync leaf_journal.ndjson: {e}")))
}

/// Validate strict leaf monotonicity against `state.json`, `leaf_journal.ndjson`, and any
/// caller-supplied `expected_leaf_index`, then durably advance both BEFORE any OTS signing.
pub(crate) fn reserve_next_leaf_monotonic(
    key_dir: &Path,
    pubkey_blake3: &str,
    height: LmsTreeHeight,
    target_id: &str,
    target_digest_blake3: &str,
    expected_leaf_index: Option<u32>,
    timestamp_utc: &str,
) -> Result<(u32, String), SignerError> {
    validate_ceremony_identifier("target_id", target_id)?;
    let state_path = key_dir.join(CEREMONY_STATE_FILE);
    let journal_path = key_dir.join(CEREMONY_JOURNAL_FILE);
    let state_raw = read_secret_file(&state_path)?;
    let state: CeremonyLeafState = serde_json::from_str(&state_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse state.json: {e}")))?;
    let CeremonyLeafState {
        schema,
        pubkey_blake3: state_pk_b3,
        height: state_height,
        max_leaves,
        next_leaf_index,
        state_chain_blake3,
        mut issued_leaves,
        last_updated_utc: _,
    } = state;

    let expected_max = height.max_leaves();
    if schema != CEREMONY_STATE_SCHEMA
        || state_pk_b3 != pubkey_blake3
        || state_height != height
        || max_leaves != expected_max
    {
        return Err(SignerError::new(
            E_CEREMONY_STATE_CORRUPT,
            "state.json metadata disagrees with ceremony_key.json",
        ));
    }

    let (journal_next, journal_chain) = replay_leaf_journal(&journal_path, pubkey_blake3, height)?;
    if next_leaf_index < journal_next || state_chain_blake3 != journal_chain {
        return Err(SignerError::new(
            E_CEREMONY_LEAF_REUSE,
            format!(
                "state.json rollback detected: state next_leaf_index={next_leaf_index}, journal high-water={journal_next}"
            ),
        ));
    }
    if next_leaf_index != journal_next {
        return Err(SignerError::new(
            E_CEREMONY_STATE_CORRUPT,
            format!(
                "state.json next_leaf_index={next_leaf_index} disagrees with journal high-water={journal_next}"
            ),
        ));
    }
    let issued_len = u32::try_from(issued_leaves.len()).unwrap_or(u32::MAX);
    if issued_len != next_leaf_index
        || issued_leaves.iter().any(|rec| rec.leaf_index >= next_leaf_index)
    {
        return Err(SignerError::new(
            E_CEREMONY_LEAF_REUSE,
            format!(
                "leaf index reuse/inconsistency: next_leaf_index={next_leaf_index}, issued_leaves={issued_len}"
            ),
        ));
    }
    if let Some(req_leaf) = expected_leaf_index {
        if req_leaf != next_leaf_index {
            return Err(SignerError::new(
                E_CEREMONY_LEAF_REUSE,
                format!(
                    "expected_leaf_index={req_leaf} disagrees with current monotonic next_leaf_index={next_leaf_index}"
                ),
            ));
        }
    }
    if next_leaf_index >= max_leaves {
        return Err(SignerError::new(
            E_CEREMONY_EXHAUSTED,
            format!("all {max_leaves} OTS leaves exhausted (next_leaf_index={next_leaf_index})"),
        ));
    }

    let reserved_q = next_leaf_index;
    let new_next = reserved_q.saturating_add(1);
    let new_chain = step_chain_digest(&state_chain_blake3, reserved_q, target_id, target_digest_blake3);

    // Crash-safety barrier: append+fsync journal AND atomically update+fsync state.json BEFORE signing!
    let journal_entry = LeafJournalEntry {
        schema: CEREMONY_JOURNAL_SCHEMA.to_string(),
        pubkey_blake3: pubkey_blake3.to_string(),
        reserved_leaf_index: reserved_q,
        next_leaf_index: new_next,
        target_id: target_id.to_string(),
        target_digest_blake3: target_digest_blake3.to_string(),
        prev_chain_blake3: state_chain_blake3,
        chain_blake3: new_chain.clone(),
        recorded_at_utc: timestamp_utc.to_string(),
    };
    append_journal_entry(&journal_path, &journal_entry)?;

    issued_leaves.push(IssuedLeafRecord {
        leaf_index: reserved_q,
        target_id: target_id.to_string(),
        target_digest_blake3: target_digest_blake3.to_string(),
        issued_at_utc: timestamp_utc.to_string(),
        chain_blake3: new_chain.clone(),
    });
    let updated_state = CeremonyLeafState {
        schema: CEREMONY_STATE_SCHEMA.to_string(),
        pubkey_blake3: pubkey_blake3.to_string(),
        height,
        max_leaves,
        next_leaf_index: new_next,
        state_chain_blake3: new_chain.clone(),
        issued_leaves,
        last_updated_utc: timestamp_utc.to_string(),
    };
    let updated_bytes = serde_json::to_vec_pretty(&updated_state)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize updated state: {e}")))?;
    atomic_write_file(&state_path, &updated_bytes, 0o600)?;

    Ok((reserved_q, new_chain))
}

/// Audited outcome of 1-step forward-burn crash recovery on a ceremony key directory.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum CeremonyCrashRecoveryOutcome {
    AlreadyConsistent {
        next_leaf_index: u32,
        state_chain_blake3: String,
    },
    ForwardBurnedUncommittedLeaf {
        burned_leaf_index: u32,
        recovered_next_leaf_index: u32,
        burned_target_id: String,
        state_chain_blake3: String,
    },
}

/// Audited 1-step forward-burn crash recovery for ceremony keys (`root` or `delegate`):
///
/// If a crash occurred strictly between fsyncing `leaf_journal.ndjson` and atomically replacing
/// `state.json`, `leaf_journal.ndjson` is verified intact, strictly **1 leaf** ahead of
/// `state.json`, AND its trailing entry's `prev_chain_blake3` matches `state.json`'s
/// `state_chain_blake3`. The uncommitted leaf is permanently burned (NEVER reused) by atomically
/// advancing `state.json` forward. Any gap `> 1`, rollback, or hash-chain tamper fails closed!
pub fn recover_ceremony_state_forward_burn(
    key_dir: &Path,
    expected_role: &str,
    git_guard: GitRepoKeyGuard,
) -> Result<CeremonyCrashRecoveryOutcome, SignerError> {
    enforce_not_in_git_repo(key_dir, git_guard)?;
    ensure_private_key_dir(key_dir)?;
    let _lock = acquire_key_dir_lock(key_dir)?;

    let key = load_stored_key(key_dir, expected_role)?;
    let pubkey_blake3 = key.pubkey_blake3.as_str();
    let height = key.height;
    let state_path = key_dir.join(CEREMONY_STATE_FILE);
    let journal_path = key_dir.join(CEREMONY_JOURNAL_FILE);
    let state_raw = read_secret_file(&state_path)?;
    let state: CeremonyLeafState = serde_json::from_str(&state_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse state.json: {e}")))?;
    let CeremonyLeafState {
        schema,
        pubkey_blake3: state_pk_b3,
        height: state_height,
        max_leaves,
        next_leaf_index,
        state_chain_blake3,
        mut issued_leaves,
        last_updated_utc: _,
    } = state;

    let expected_max = height.max_leaves();
    if schema != CEREMONY_STATE_SCHEMA
        || state_pk_b3 != pubkey_blake3
        || state_height != height
        || max_leaves != expected_max
    {
        return Err(SignerError::new(
            E_CEREMONY_STATE_CORRUPT,
            "state.json metadata disagrees with ceremony_key.json",
        ));
    }
    let issued_len = u32::try_from(issued_leaves.len()).unwrap_or(u32::MAX);
    if issued_len != next_leaf_index
        || issued_leaves.iter().any(|rec| rec.leaf_index >= next_leaf_index)
    {
        return Err(SignerError::new(
            E_CEREMONY_LEAF_REUSE,
            format!(
                "leaf index inconsistency: next_leaf_index={next_leaf_index}, issued_leaves={issued_len}"
            ),
        ));
    }

    let (journal_next, journal_chain, tail_entry) =
        replay_leaf_journal_with_tail(&journal_path, pubkey_blake3, height)?;

    let recovery_input = noble_pcc_core::ceremony_journal_core::CeremonyRecoveryInput {
        state_next_leaf: next_leaf_index,
        journal_next_leaf: journal_next,
        max_leaves: expected_max,
        has_tail_entry: tail_entry.is_some(),
        tail_reserved_leaf: tail_entry.as_ref().map_or(0, |e| e.reserved_leaf_index),
        state_chain_matches_journal: state_chain_blake3 == journal_chain,
        tail_prev_chain_matches_state: tail_entry
            .as_ref()
            .is_some_and(|e| e.prev_chain_blake3 == state_chain_blake3),
        tail_chain_matches_journal: tail_entry
            .as_ref()
            .is_some_and(|e| e.chain_blake3 == journal_chain),
    };
    let decision = noble_pcc_core::ceremony_journal_core::decide_ceremony_forward_burn(
        recovery_input,
    )
    .map_err(|err| match err {
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::EmptyJournalDisagreement => {
            SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                "state.json disagrees with empty leaf_journal.ndjson",
            )
        }
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::InvalidMaxLeaves
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::StateCursorOutOfRange
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::JournalCursorOutOfRange
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::HssCursorInvalid => {
            SignerError::new(
                E_CEREMONY_STATE_CORRUPT,
                "ceremony cursor out of range during Verus crash-recovery validation",
            )
        }
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::ChainLinkMismatch
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::GapExceedsOneStep
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::RollbackOrStateAhead
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::TailLeafMismatch => {
            SignerError::new(
                E_CEREMONY_LEAF_REUSE,
                format!(
                    "refusing ceremony crash recovery: state next_leaf_index={next_leaf_index} is not strictly 1 leaf behind journal high-water={journal_next} with matching prev_chain_blake3"
                ),
            )
        }
    })?;

    match decision {
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryDecision::AlreadyConsistent {
            next_leaf_index: consistent_next,
        } => {
            return Ok(CeremonyCrashRecoveryOutcome::AlreadyConsistent {
                next_leaf_index: consistent_next,
                state_chain_blake3,
            });
        }
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryDecision::ForwardBurnOneLeaf {
            burned_leaf_index,
            recovered_next_leaf_index,
        } => {
            let Some(last_entry) = tail_entry else {
                return Err(SignerError::new(
                    E_CEREMONY_STATE_CORRUPT,
                    "state.json disagrees with empty leaf_journal.ndjson",
                ));
            };
            issued_leaves.push(IssuedLeafRecord {
                leaf_index: burned_leaf_index,
                target_id: last_entry.target_id.clone(),
                target_digest_blake3: last_entry.target_digest_blake3,
                issued_at_utc: last_entry.recorded_at_utc,
                chain_blake3: journal_chain.clone(),
            });
            let recovered_state = CeremonyLeafState {
                schema: CEREMONY_STATE_SCHEMA.to_string(),
                pubkey_blake3: pubkey_blake3.to_string(),
                height,
                max_leaves,
                next_leaf_index: recovered_next_leaf_index,
                state_chain_blake3: journal_chain.clone(),
                issued_leaves,
                last_updated_utc: current_utc_rfc3339(),
            };
            let recovered_bytes = serde_json::to_vec_pretty(&recovered_state).map_err(|e| {
                SignerError::new(E_SIGNER_BAD_JSON, format!("serialize recovered state: {e}"))
            })?;
            atomic_write_file(&state_path, &recovered_bytes, 0o600)?;

            Ok(CeremonyCrashRecoveryOutcome::ForwardBurnedUncommittedLeaf {
                burned_leaf_index,
                recovered_next_leaf_index,
                burned_target_id: last_entry.target_id,
                state_chain_blake3: journal_chain,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::sync::atomic::{AtomicU64, Ordering};

    static STORE_TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn r2_p1_19_ceremony_store_forward_burn_recovers_1_step_and_rejects_gt1_gap() {
        let dir = std::env::temp_dir().join(format!(
            "noble-ceremony-store-r2-{}-{}",
            std::process::id(),
            STORE_TEST_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        let root_dir = dir.join("root");
        let init_rep = crate::ceremony::ops::ceremony_init(&crate::ceremony::ops::CeremonyInitRequest {
            root_dir: root_dir.clone(),
            height: LmsTreeHeight::H5,
            owner: "Britton".to_string(),
            ceremony_id: "cid-crash-test".to_string(),
            out_root_pubkey: dir.join("root_pub.json"),
            out_transcript: dir.join("transcript.json"),
            git_guard: GitRepoKeyGuard::AllowTempForTest,
        })
        .expect("init ceremony key dir");
        let pk_b3 = init_rep.root_pubkey.root_pubkey_blake3;

        let state_path = root_dir.join(CEREMONY_STATE_FILE);
        let state_at_0 = fs::read(&state_path).unwrap();

        // Reserve leaf 0 cleanly.
        let (q0, _) = reserve_next_leaf_monotonic(
            &root_dir,
            &pk_b3,
            LmsTreeHeight::H5,
            "del-0",
            &"11".repeat(32),
            Some(0),
            "2026-12-16T00:00:00Z",
        )
        .expect("reserve leaf 0");
        assert_eq!(q0, 0);

        // Simulate crash between journal fsync and state.json rename (state at 0, journal at 1).
        fs::write(&state_path, &state_at_0).unwrap();
        fs::set_permissions(&state_path, fs::Permissions::from_mode(0o600)).unwrap();

        // Normal reservation MUST still refuse unaudited mismatch.
        let err = reserve_next_leaf_monotonic(
            &root_dir,
            &pk_b3,
            LmsTreeHeight::H5,
            "del-1",
            &"22".repeat(32),
            None,
            "2026-12-16T00:00:01Z",
        )
        .expect_err("unaudited mismatch must fail closed");
        assert_eq!(err.code, E_CEREMONY_LEAF_REUSE);

        // Audited 1-step forward-burn recovery burns leaf 0 and advances state to 1!
        let outcome = recover_ceremony_state_forward_burn(
            &root_dir,
            "ceremony_root",
            GitRepoKeyGuard::AllowTempForTest,
        )
        .expect("1-step forward-burn recovery must succeed");
        match outcome {
            CeremonyCrashRecoveryOutcome::ForwardBurnedUncommittedLeaf {
                burned_leaf_index,
                recovered_next_leaf_index,
                burned_target_id,
                state_chain_blake3: _,
            } => {
                assert_eq!(burned_leaf_index, 0);
                assert_eq!(recovered_next_leaf_index, 1);
                assert_eq!(burned_target_id, "del-0");
            }
            other => panic!("expected ForwardBurnedUncommittedLeaf, got {other:?}"),
        }

        // Next reservation uses leaf 1 (leaf 0 is NEVER reused!).
        let (q1, _) = reserve_next_leaf_monotonic(
            &root_dir,
            &pk_b3,
            LmsTreeHeight::H5,
            "del-1",
            &"22".repeat(32),
            Some(1),
            "2026-12-16T00:00:02Z",
        )
        .expect("leaf 1 must succeed after recovery");
        assert_eq!(q1, 1);

        // Gap > 1 (state at 0, journal at 2) MUST fail closed even in recovery!
        fs::write(&state_path, &state_at_0).unwrap();
        fs::set_permissions(&state_path, fs::Permissions::from_mode(0o600)).unwrap();
        let gap2_err = recover_ceremony_state_forward_burn(
            &root_dir,
            "ceremony_root",
            GitRepoKeyGuard::AllowTempForTest,
        )
        .expect_err("gap > 1 MUST fail closed");
        assert_eq!(gap2_err.code, E_CEREMONY_LEAF_REUSE);

        // Forged state_chain_blake3 even at 1-step behind (or matching leaf) MUST fail closed!
        let mut tampered_state: CeremonyLeafState = serde_json::from_slice(&state_at_0).unwrap();
        tampered_state.state_chain_blake3 = "ff".repeat(32);
        let tampered_bytes = serde_json::to_vec_pretty(&tampered_state).unwrap();
        fs::write(&state_path, &tampered_bytes).unwrap();
        fs::set_permissions(&state_path, fs::Permissions::from_mode(0o600)).unwrap();
        let chain_err = recover_ceremony_state_forward_burn(
            &root_dir,
            "ceremony_root",
            GitRepoKeyGuard::AllowTempForTest,
        )
        .expect_err("forged state_chain_blake3 MUST fail closed");
        assert_eq!(chain_err.code, E_CEREMONY_LEAF_REUSE);

        let _ = fs::remove_dir_all(&dir);
    }
}
