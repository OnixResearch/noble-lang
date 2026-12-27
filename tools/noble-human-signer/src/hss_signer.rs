#![forbid(unsafe_code)]
//! Core stateful 2-level NIST SP 800-208 HSS/LMS keygen, crash-safe leaf advancement,
//! child-tree rollover, and detached spec dossier approval signing/verification.

use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

pub use crate::SignerError;

use noble_pcc_core::hss_state_core::{
    advance_hss_leaf_cursor, validate_hss_leaf_cursor, verify_child_cache_matches_l0,
    verify_journal_matches_cursor, HssLeafCursor, HssStateError,
};
use noble_verify_core::pqc_lms::{
    canonical_approval_signing_message, decode_hex, encode_hex, shake256_32, verify_hss_signature,
    verify_lms_signature, HssPublicKey, HssSignature, LmsPublicKey, LmsSignature, LmsTreeHeight,
    VerifiedHssAudit, HSS_L2_LEVELS, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_MSG_BYTES,
};
use serde::{Deserialize, Serialize};

pub const PUBKEY_EXPORT_SCHEMA: &str = "noble-human-signer-pubkey/v1";
pub const HSS_DOSSIER_APPROVAL_SCHEMA: &str = "noble-spec-dossier-hss-approval/v1";
pub const ROOT_KEY_SCHEMA: &str = "noble-human-signer-root-key/v1";
pub const STATE_SCHEMA: &str = "noble-human-signer-state/v1";
pub const CHILD_CACHE_SCHEMA: &str = "noble-human-signer-child-cache/v1";
pub const HSS_JOURNAL_SCHEMA: &str = "noble-human-signer-leaf-journal/v1";

pub const E_SIGNER_KEY_IN_GIT_REPO: &str = "E_SIGNER_KEY_IN_GIT_REPO";
pub const E_HSS_KEY_EXHAUSTED: &str = "E_HSS_KEY_EXHAUSTED";
pub const E_SIGNER_INSECURE_PERMS: &str = "E_SIGNER_INSECURE_PERMS";
pub const E_SIGNER_SYMLINK_FORBIDDEN: &str = "E_SIGNER_SYMLINK_FORBIDDEN";
pub const E_SIGNER_LOCK_BUSY: &str = "E_SIGNER_LOCK_BUSY";
pub const E_SIGNER_KEY_ALREADY_EXISTS: &str = "E_SIGNER_KEY_ALREADY_EXISTS";
pub const E_SIGNER_IO: &str = "E_SIGNER_IO";
pub const E_SIGNER_BAD_JSON: &str = "E_SIGNER_BAD_JSON";
pub const E_SIGNER_STATE_CORRUPT: &str = "E_SIGNER_STATE_CORRUPT";
pub const E_SIGNER_LEAF_REUSE: &str = "E_SIGNER_LEAF_REUSE";
pub const E_SIGNER_DOSSIER_INVALID: &str = "E_SIGNER_DOSSIER_INVALID";
pub const E_SIGNER_APPROVAL_MISMATCH: &str = "E_SIGNER_APPROVAL_MISMATCH";
pub const E_SIGNER_CLI_ARGS: &str = "E_SIGNER_CLI_ARGS";

const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

const ROOT_KEY_FILE: &str = "root_key.json";
const STATE_FILE: &str = "state.json";
const CHILD_CACHE_FILE: &str = "active_child_cache.json";
const LEAF_JOURNAL_FILE: &str = "leaf_journal.ndjson";
const LOCK_FILE: &str = "signer.lock";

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

/// Zero-`unsafe` fixed-size secret buffer that scrubs its bytes on Drop.
pub(crate) struct ZeroizingBytes<const N: usize>([u8; N]);

impl<const N: usize> ZeroizingBytes<N> {
    pub(crate) const fn new(bytes: [u8; N]) -> Self {
        Self(bytes)
    }

    pub(crate) const fn zeroed() -> Self {
        Self([0u8; N])
    }

    pub(crate) fn as_array(&self) -> &[u8; N] {
        &self.0
    }

    pub(crate) fn as_mut_slice(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

impl<const N: usize> Drop for ZeroizingBytes<N> {
    fn drop(&mut self) {
        self.0.fill(0);
        let _ = std::hint::black_box(&mut self.0);
    }
}

/// Zero-`unsafe` secret byte vector that scrubs its heap allocation on Drop.
pub(crate) struct ZeroizingVec(Vec<u8>);

impl ZeroizingVec {
    pub(crate) fn new(v: Vec<u8>) -> Self {
        Self(v)
    }

    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.0
    }
}

impl Drop for ZeroizingVec {
    fn drop(&mut self) {
        self.0.fill(0);
        let _ = std::hint::black_box(&mut self.0);
    }
}

/// Zero-`unsafe` secret String that scrubs its underlying UTF-8 heap buffer in-place on Drop.
pub(crate) struct ZeroizingString(String);

impl ZeroizingString {
    pub(crate) fn new(s: String) -> Self {
        Self(s)
    }

    pub(crate) fn as_str(&self) -> &str {
        &self.0
    }
}

impl Drop for ZeroizingString {
    fn drop(&mut self) {
        let mut bytes = std::mem::take(&mut self.0).into_bytes();
        bytes.fill(0);
        let _ = std::hint::black_box(&mut bytes);
    }
}

pub(crate) fn zeroize_string(s: &mut String) {
    let mut bytes = std::mem::take(s).into_bytes();
    bytes.fill(0);
    let _ = std::hint::black_box(&mut bytes);
}

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Explicit domain policy controlling git-repository key-storage refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GitRepoKeyGuard {
    /// Default production policy: refuse storing or loading secret keys inside any git repo.
    EnforceOutsideGit,
    /// Explicit test-only escape hatch (`--allow-temp-for-test`).
    AllowTempForTest,
}

/// Exported human root public key JSON (`<PUB.json>`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExportedHssPublicKey {
    pub schema: String,
    pub owner: String,
    pub algorithm: String,
    pub levels: u32,
    pub height: u32,
    pub total_leaf_capacity: u64,
    pub hss_pubkey_hex: String,
    pub root_pubkey_blake3: String,
    pub created_at_utc: String,
}

/// Detached 2-level HSS spec dossier approval JSON (`<APPROVAL.json>`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HssDossierApproval {
    pub schema: String,
    pub dossier_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub approved_by: String,
    pub approved_at_utc: String,
    pub signature_kind: String,
    pub root_pubkey_blake3: String,
    pub level0_leaf_q: u32,
    pub level1_leaf_q: u32,
    pub hss_signature_hex: String,
}

/// Immutable root secret key material stored in `<key_dir>/root_key.json` (`0o600`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredRootKey {
    schema: String,
    owner: String,
    #[serde(with = "crate::serde_lms::height")]
    height: LmsTreeHeight,
    root_tree_i_hex: String,
    root_seed_hex: String,
    child_master_seed_hex: String,
    hss_pubkey_hex: String,
    root_pubkey_blake3: String,
    root_tree_nodes_hex: Vec<String>,
    created_at_utc: String,
}

/// Crash-safe monotonic OTS leaf state stored in `<key_dir>/state.json` (`0o600`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SignerLeafState {
    pub schema: String,
    pub root_pubkey_blake3: String,
    #[serde(with = "crate::serde_lms::height")]
    pub height: LmsTreeHeight,
    pub next_level0_q: u32,
    pub next_level1_q: u32,
    pub total_signatures_issued: u64,
    pub last_updated_utc: String,
}

/// Cached active Level-1 child tree stored in `<key_dir>/active_child_cache.json` (`0o600`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredActiveChildCache {
    schema: String,
    root_pubkey_blake3: String,
    #[serde(with = "crate::serde_lms::height")]
    height: LmsTreeHeight,
    child_level0_q: u32,
    child_tree_i_hex: String,
    child_seed_hex: String,
    child_pubkey_hex: String,
    signed_pub_key_sig_hex: String,
    child_tree_nodes_hex: Vec<String>,
}

/// Append-only BLAKE3-chained monotonic journal entry (`<key_dir>/leaf_journal.ndjson`, `0o600`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct HssLeafJournalEntry {
    schema: String,
    root_pubkey_blake3: String,
    reserved_level0_q: u32,
    reserved_level1_q: u32,
    next_level0_q: u32,
    next_level1_q: u32,
    total_signatures_issued: u64,
    dossier_blake3: String,
    prev_chain_blake3: String,
    chain_blake3: String,
    recorded_at_utc: String,
}

fn hss_initial_chain_digest(root_pubkey_blake3: &str, height: LmsTreeHeight) -> String {
    let seed = format!(
        "noble-hss-journal-init/v1\n{}:{root_pubkey_blake3}\n{}\n",
        root_pubkey_blake3.len(),
        height.height()
    );
    blake3::hash(seed.as_bytes()).to_hex().to_string()
}

fn hss_step_chain_digest(
    prev_chain_blake3: &str,
    reserved_level0_q: u32,
    reserved_level1_q: u32,
    total_signatures_issued: u64,
    dossier_blake3: &str,
) -> String {
    let payload = format!(
        "noble-hss-journal-step/v1\n{}:{prev_chain_blake3}\n{reserved_level0_q}\n{reserved_level1_q}\n{total_signatures_issued}\n{}:{dossier_blake3}\n",
        prev_chain_blake3.len(),
        dossier_blake3.len(),
    );
    blake3::hash(payload.as_bytes()).to_hex().to_string()
}

fn replay_hss_leaf_journal_with_tail(
    journal_path: &Path,
    root_pubkey_blake3: &str,
    height: LmsTreeHeight,
) -> Result<(u32, u32, u64, String, Option<HssLeafJournalEntry>), SignerError> {
    let raw = read_secret_file(journal_path)?;
    let max_leaves = height.max_leaves();
    let mut expected = HssLeafCursor {
        level0_q: 0,
        level1_q: 0,
        total_signatures_issued: 0,
    };
    let mut chain = hss_initial_chain_digest(root_pubkey_blake3, height);
    let mut last_entry: Option<HssLeafJournalEntry> = None;
    for (line_no, line) in raw.lines().enumerate() {
        if line.trim().is_empty() {
            continue;
        }
        let entry: HssLeafJournalEntry = serde_json::from_str(line).map_err(|e| {
            SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                format!(
                    "corrupt leaf_journal.ndjson line {}: {e}",
                    line_no.saturating_add(1)
                ),
            )
        })?;
        let HssLeafJournalEntry {
            ref schema,
            root_pubkey_blake3: ref entry_pk_b3,
            reserved_level0_q,
            reserved_level1_q,
            next_level0_q,
            next_level1_q,
            total_signatures_issued,
            ref dossier_blake3,
            ref prev_chain_blake3,
            ref chain_blake3,
            recorded_at_utc: _,
        } = entry;
        if schema != HSS_JOURNAL_SCHEMA || entry_pk_b3 != root_pubkey_blake3 {
            return Err(SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                "leaf_journal.ndjson metadata disagrees with root_key.json",
            ));
        }
        let exp_next = advance_hss_leaf_cursor(expected, max_leaves).map_err(|err| match err {
            HssStateError::KeyExhausted => SignerError::new(
                E_HSS_KEY_EXHAUSTED,
                "leaf_journal.ndjson exceeds 2-level HSS leaf capacity",
            ),
            HssStateError::InvalidMaxLeaves
            | HssStateError::CounterInvariantViolated
            | HssStateError::Level1OutOfRange
            | HssStateError::RollbackDetected
            | HssStateError::JournalDisagreement
            | HssStateError::ChildCacheMismatch => SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                "leaf_journal.ndjson cursor invariant violated",
            ),
        })?;
        if reserved_level0_q != expected.level0_q
            || reserved_level1_q != expected.level1_q
            || next_level0_q != exp_next.level0_q
            || next_level1_q != exp_next.level1_q
            || total_signatures_issued != exp_next.total_signatures_issued
            || prev_chain_blake3 != &chain
        {
            return Err(SignerError::new(
                E_SIGNER_LEAF_REUSE,
                format!(
                    "leaf_journal.ndjson discontinuity at ({reserved_level0_q},{reserved_level1_q}), expected ({},{})",
                    expected.level0_q, expected.level1_q
                ),
            ));
        }
        let recomputed = hss_step_chain_digest(
            prev_chain_blake3,
            reserved_level0_q,
            reserved_level1_q,
            total_signatures_issued,
            dossier_blake3,
        );
        if &recomputed != chain_blake3 {
            return Err(SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                format!(
                    "leaf_journal.ndjson hash-chain tamper at ({reserved_level0_q},{reserved_level1_q})"
                ),
            ));
        }
        expected = exp_next;
        chain = chain_blake3.clone();
        last_entry = Some(entry);
    }
    Ok((
        expected.level0_q,
        expected.level1_q,
        expected.total_signatures_issued,
        chain,
        last_entry,
    ))
}

fn replay_hss_leaf_journal(
    journal_path: &Path,
    root_pubkey_blake3: &str,
    height: LmsTreeHeight,
) -> Result<(u32, u32, u64, String), SignerError> {
    let (l0, l1, total, chain, _tail) =
        replay_hss_leaf_journal_with_tail(journal_path, root_pubkey_blake3, height)?;
    Ok((l0, l1, total, chain))
}

pub(crate) fn append_secret_ndjson_line<T: Serialize>(
    journal_path: &Path,
    entry: &T,
    entry_label: &str,
) -> Result<(), SignerError> {
    let mut line = serde_json::to_vec(entry).map_err(|e| {
        SignerError::new(E_SIGNER_BAD_JSON, format!("serialize {entry_label}: {e}"))
    })?;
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
            format!(
                "leaf_journal.ndjson `{}` is not a regular file",
                journal_path.display()
            ),
        ));
    }
    let mode = meta.permissions().mode() & 0o777;
    if (mode & 0o077) != 0 {
        return Err(SignerError::new(
            E_SIGNER_INSECURE_PERMS,
            format!(
                "leaf_journal.ndjson has insecure permissions 0o{:03o} (must be 0o600)",
                mode
            ),
        ));
    }
    file.write_all(&line)
        .and_then(|()| file.sync_all())
        .map_err(|e| SignerError::new(E_SIGNER_IO, format!("fsync leaf_journal.ndjson: {e}")))
}

fn append_hss_journal_entry(
    journal_path: &Path,
    entry: &HssLeafJournalEntry,
) -> Result<(), SignerError> {
    append_secret_ndjson_line(journal_path, entry, "HSS journal entry")
}

/// Parsed & verified 4-layer identity fields extracted from a frozen Noble spec dossier JSON.
/// All fields are private with read-only getters (ZERO `Deserialize`, ZERO `Default`) so
/// external crates cannot construct or `&mut`-tamper verified identity fields post-verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DossierIdentity {
    dossier_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    dossier_blake3_hex: String,
    spec_id_hex: String,
    contract_id_hex: String,
    abi_id_hex: String,
    _sealed: (),
}

impl DossierIdentity {
    pub fn dossier_blake3(&self) -> &[u8; 32] {
        &self.dossier_blake3
    }

    pub fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }

    pub fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub fn dossier_blake3_hex(&self) -> &str {
        &self.dossier_blake3_hex
    }

    pub fn spec_id_hex(&self) -> &str {
        &self.spec_id_hex
    }

    pub fn contract_id_hex(&self) -> &str {
        &self.contract_id_hex
    }

    pub fn abi_id_hex(&self) -> &str {
        &self.abi_id_hex
    }
}

fn infer_repo_root_for_dossier(hint: Option<&Path>) -> PathBuf {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Some(p) = hint {
        if let Ok(canon) = fs::canonicalize(p) {
            candidates.push(canon);
        }
        candidates.push(p.to_path_buf());
    }
    if let Ok(cwd) = std::env::current_dir() {
        candidates.push(cwd);
    }
    for start in candidates {
        let mut cur = if start.is_file() {
            start.parent().map(Path::to_path_buf)
        } else {
            Some(start)
        };
        while let Some(dir) = cur {
            if dir
                .join("verification")
                .join("gpu-lower")
                .join("proofs")
                .is_dir()
            {
                return dir;
            }
            cur = dir.parent().map(Path::to_path_buf);
        }
    }
    PathBuf::from(".")
}

/// Private-constructor verified spec dossier newtype minted strictly AFTER strict canonical
/// parsing (`noble_spec_dossier::canon::parse_canon_json`) and full 4-layer identity +
/// mutation-kill verification via `noble_spec_dossier::dossier::verify_dossier_str`.
/// ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedDossier {
    dossier_schema: String,
    identity: DossierIdentity,
}

impl VerifiedDossier {
    /// Load a dossier JSON file from disk, parse strictly via `noble_spec_dossier`, and verify
    /// all 4-layer identity bindings & mutation-kill evidence before minting a [`VerifiedDossier`].
    pub fn load_and_verify(dossier_path: &Path) -> Result<Self, SignerError> {
        let raw = fs::read_to_string(dossier_path).map_err(|e| {
            SignerError::new(
                E_SIGNER_IO,
                format!("failed reading dossier `{}`: {e}", dossier_path.display()),
            )
        })?;
        let repo_root = infer_repo_root_for_dossier(Some(dossier_path));
        Self::verify_json_str_with_repo_root(&raw, &repo_root)
    }

    /// Parse raw dossier JSON strictly via `noble_spec_dossier::canon::parse_canon_json` and
    /// delegate full 4-layer identity + mutation-kill verification to `noble_spec_dossier`
    /// (rejecting duplicate keys, UTF-8 BOM, `__proto__`, and unverified mutations).
    pub fn verify_json_str(raw: &str) -> Result<Self, SignerError> {
        let repo_root = infer_repo_root_for_dossier(None);
        Self::verify_json_str_with_repo_root(raw, &repo_root)
    }

    /// Verify raw dossier JSON with an explicit `repo_root` for on-disk v2 Lean behavioral spec
    /// binding checks.
    pub fn verify_json_str_with_repo_root(
        raw: &str,
        repo_root: &Path,
    ) -> Result<Self, SignerError> {
        // 1. Strict canonical JSON parse (rejects duplicate keys, BOM, __proto__, floats, trailing bytes).
        let parsed = noble_spec_dossier::canon::parse_canon_json(raw).map_err(|e| {
            SignerError::new(
                E_SIGNER_DOSSIER_INVALID,
                format!(
                    "strict canonical dossier JSON parse failed ({}): {e}",
                    e.code.as_str()
                ),
            )
        })?;
        let val = parsed.to_serde_value();

        // 2. Delegate full 4-layer identity, cross-layer linkage, dual-spec, and Verus mutation-kill
        //    verification directly to `noble-spec-dossier`.
        let verified = noble_spec_dossier::dossier::verify_dossier_str(
            raw,
            &noble_spec_dossier::dossier::VerifyDossierOptions {
                repo_root,
                allow_legacy_v1: true,
                approval_record: None,
            },
        )
        .map_err(|fail| {
            SignerError::new(
                E_SIGNER_DOSSIER_INVALID,
                format!(
                    "noble-spec-dossier verification failed [{}]: {}",
                    fail.code, fail.diagnostic.message
                ),
            )
        })?;

        if !verified.corpus_mutation_kill_rate_100() {
            return Err(SignerError::new(
                E_SIGNER_DOSSIER_INVALID,
                "dossier failed 100% corpus mutation kill-rate gate",
            ));
        }

        // Enforce unambiguous single-ABI binding for detached human approval signing.
        if let Some(abi_ids) = val
            .get("dossier")
            .and_then(|d| d.get("identity"))
            .and_then(|i| i.get("abi_ids"))
            .and_then(|a| a.as_array())
        {
            if abi_ids.len() != 1 {
                return Err(SignerError::new(
                    E_SIGNER_DOSSIER_INVALID,
                    format!(
                        "expected exactly 1 entry in `dossier.identity.abi_ids`, found {}",
                        abi_ids.len()
                    ),
                ));
            }
        }

        let dossier_schema = verified.dossier_schema().to_string();
        let dossier_blake3_hex = verified.dossier_blake3().as_str().to_string();
        let spec_id_hex = verified.spec_id().as_str().to_string();
        let contract_id_hex = verified.contract_id().as_str().to_string();
        let abi_id_hex = verified
            .abi_id()
            .ok_or_else(|| {
                SignerError::new(
                    E_SIGNER_DOSSIER_INVALID,
                    "verified dossier missing required `abi_id`",
                )
            })?
            .as_str()
            .to_string();

        let dossier_blake3 = decode_fixed_hex_32("dossier_blake3", &dossier_blake3_hex)?;
        let spec_id = decode_fixed_hex_32("spec_id", &spec_id_hex)?;
        let contract_id = decode_fixed_hex_32("contract_id", &contract_id_hex)?;
        let abi_id = decode_fixed_hex_32("abi_id", &abi_id_hex)?;

        Ok(Self {
            dossier_schema,
            identity: DossierIdentity {
                dossier_blake3,
                spec_id,
                contract_id,
                abi_id,
                dossier_blake3_hex,
                spec_id_hex,
                contract_id_hex,
                abi_id_hex,
                _sealed: (),
            },
        })
    }

    pub fn dossier_schema(&self) -> &str {
        &self.dossier_schema
    }

    pub fn identity(&self) -> &DossierIdentity {
        &self.identity
    }

    pub fn into_identity(self) -> DossierIdentity {
        self.identity
    }

    pub fn dossier_blake3(&self) -> &[u8; 32] {
        &self.identity.dossier_blake3
    }

    pub fn spec_id(&self) -> &[u8; 32] {
        &self.identity.spec_id
    }

    pub fn contract_id(&self) -> &[u8; 32] {
        &self.identity.contract_id
    }

    pub fn abi_id(&self) -> &[u8; 32] {
        &self.identity.abi_id
    }
}

/// Result summary emitted by `verify-approval`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedApprovalReport {
    pub verified: bool,
    pub owner: String,
    pub approved_by: String,
    pub approved_at_utc: String,
    pub dossier_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    #[serde(with = "crate::serde_lms::verified_hss")]
    pub audit: VerifiedHssAudit,
}

// ============================================================================
// SECTION 1: Git-Repo Refusal, Safe Unix Secret File I/O & UTC Formatting
// ============================================================================

/// Check that `key_dir` and all of its ancestors (both logical and canonicalized existing
/// prefix) are strictly outside any git repository (neither `.git` directory nor worktree
/// `.git` file exists on any ancestor).
pub fn enforce_not_in_git_repo(key_dir: &Path, guard: GitRepoKeyGuard) -> Result<(), SignerError> {
    match guard {
        GitRepoKeyGuard::AllowTempForTest => return Ok(()),
        GitRepoKeyGuard::EnforceOutsideGit => {}
    }

    let abs_path = if key_dir.is_absolute() {
        key_dir.to_path_buf()
    } else {
        let cwd = std::env::current_dir()
            .map_err(|e| SignerError::new(E_SIGNER_IO, format!("cannot read current_dir: {e}")))?;
        cwd.join(key_dir)
    };

    check_ancestors_for_git(&abs_path)?;

    // Also canonicalize the deepest existing ancestor so symlinks pointing into a git repo fail closed.
    let mut existing = abs_path.as_path();
    while !existing.exists() {
        match existing.parent() {
            Some(p) => existing = p,
            None => break,
        }
    }
    if existing.exists() {
        let canon = fs::canonicalize(existing).map_err(|e| {
            SignerError::new(
                E_SIGNER_IO,
                format!("cannot canonicalize ancestor {}: {e}", existing.display()),
            )
        })?;
        check_ancestors_for_git(&canon)?;
    }

    Ok(())
}

fn check_ancestors_for_git(path: &Path) -> Result<(), SignerError> {
    for anc in path.ancestors() {
        let git_marker = anc.join(".git");
        if fs::symlink_metadata(&git_marker).is_ok() {
            return Err(SignerError::new(
                E_SIGNER_KEY_IN_GIT_REPO,
                format!(
                    "refusing to store or load private HSS signing keys inside git repository (found `{}` above `{}`)",
                    git_marker.display(),
                    path.display()
                ),
            ));
        }
    }
    Ok(())
}

pub(crate) fn ensure_private_key_dir(key_dir: &Path) -> Result<(), SignerError> {
    if let Ok(meta) = fs::symlink_metadata(key_dir) {
        if meta.file_type().is_symlink() {
            return Err(SignerError::new(
                E_SIGNER_SYMLINK_FORBIDDEN,
                format!(
                    "key directory `{}` must not be a symlink",
                    key_dir.display()
                ),
            ));
        }
        if !meta.is_dir() {
            return Err(SignerError::new(
                E_SIGNER_IO,
                format!(
                    "key path `{}` exists and is not a directory",
                    key_dir.display()
                ),
            ));
        }
        let mode = meta.permissions().mode() & 0o777;
        if (mode & 0o077) != 0 {
            return Err(SignerError::new(
                E_SIGNER_INSECURE_PERMS,
                format!(
                    "key directory `{}` has insecure permissions 0o{:03o} (must have zero group/world bits)",
                    key_dir.display(),
                    mode
                ),
            ));
        }
        return Ok(());
    }

    DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(key_dir)
        .map_err(|e| {
            SignerError::new(
                E_SIGNER_IO,
                format!("failed creating key directory `{}`: {e}", key_dir.display()),
            )
        })?;
    fs::set_permissions(key_dir, fs::Permissions::from_mode(0o700)).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed chmod 0700 on `{}`: {e}", key_dir.display()),
        )
    })?;
    Ok(())
}

pub(crate) fn acquire_key_dir_lock(key_dir: &Path) -> Result<File, SignerError> {
    let lock_path = key_dir.join(LOCK_FILE);
    if let Ok(meta) = fs::symlink_metadata(&lock_path) {
        if meta.file_type().is_symlink() {
            return Err(SignerError::new(
                E_SIGNER_SYMLINK_FORBIDDEN,
                format!("lock file `{}` must not be a symlink", lock_path.display()),
            ));
        }
    }
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .mode(0o600)
        .custom_flags(O_NOFOLLOW)
        .open(&lock_path)
        .map_err(|e| {
            SignerError::new(
                E_SIGNER_IO,
                format!("failed opening lock file `{}`: {e}", lock_path.display()),
            )
        })?;
    file.try_lock().map_err(|e| {
        SignerError::new(
            E_SIGNER_LOCK_BUSY,
            format!(
                "signer key directory `{}` is locked by another process: {e}",
                key_dir.display()
            ),
        )
    })?;
    Ok(file)
}

/// Crash-safe atomic write with `O_NOFOLLOW` + `create_new` + `0o600` + `fsync` + atomic rename + dir `fsync`.
pub(crate) fn atomic_write_file(
    dest: &Path,
    bytes: &[u8],
    file_mode: u32,
) -> Result<(), SignerError> {
    let parent = dest.parent().ok_or_else(|| {
        SignerError::new(
            E_SIGNER_IO,
            format!("destination `{}` has no parent directory", dest.display()),
        )
    })?;
    if !parent.exists() {
        fs::create_dir_all(parent).map_err(|e| {
            SignerError::new(
                E_SIGNER_IO,
                format!(
                    "failed creating parent directory `{}`: {e}",
                    parent.display()
                ),
            )
        })?;
    }
    if let Ok(meta) = fs::symlink_metadata(dest) {
        if meta.file_type().is_symlink() {
            return Err(SignerError::new(
                E_SIGNER_SYMLINK_FORBIDDEN,
                format!("refusing to overwrite symlink `{}`", dest.display()),
            ));
        }
    }

    let file_name = dest.file_name().and_then(|n| n.to_str()).ok_or_else(|| {
        SignerError::new(
            E_SIGNER_IO,
            format!("invalid destination filename `{}`", dest.display()),
        )
    })?;
    let pid = std::process::id();
    let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let tmp_path = parent.join(format!(".{file_name}.tmp.{pid}.{seq}"));

    let mut tmp = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(file_mode)
        .custom_flags(O_NOFOLLOW)
        .open(&tmp_path)
        .map_err(|e| {
            SignerError::new(
                E_SIGNER_IO,
                format!(
                    "failed creating atomic temp file `{}`: {e}",
                    tmp_path.display()
                ),
            )
        })?;
    if let Err(e) = tmp.write_all(bytes).and_then(|()| tmp.sync_all()) {
        if let Err(cleanup_err) = fs::remove_file(&tmp_path) {
            return Err(SignerError::new(
                E_SIGNER_IO,
                format!(
                    "failed writing/fsyncing temp file `{}`: {e} (cleanup failed: {cleanup_err})",
                    tmp_path.display()
                ),
            ));
        }
        return Err(SignerError::new(
            E_SIGNER_IO,
            format!(
                "failed writing/fsyncing temp file `{}`: {e}",
                tmp_path.display()
            ),
        ));
    }
    drop(tmp);

    if let Err(e) = fs::rename(&tmp_path, dest) {
        if let Err(cleanup_err) = fs::remove_file(&tmp_path) {
            return Err(SignerError::new(
                E_SIGNER_IO,
                format!(
                    "failed atomic rename `{}` -> `{}`: {e} (cleanup failed: {cleanup_err})",
                    tmp_path.display(),
                    dest.display()
                ),
            ));
        }
        return Err(SignerError::new(
            E_SIGNER_IO,
            format!(
                "failed atomic rename `{}` -> `{}`: {e}",
                tmp_path.display(),
                dest.display()
            ),
        ));
    }

    let dir_file = File::open(parent).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!(
                "failed opening parent directory `{}` for fsync: {e}",
                parent.display()
            ),
        )
    })?;
    dir_file.sync_all().map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!(
                "failed fsync on parent directory `{}`: {e}",
                parent.display()
            ),
        )
    })?;
    Ok(())
}

pub(crate) fn read_secret_file(path: &Path) -> Result<String, SignerError> {
    let mut f = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW | O_NONBLOCK)
        .open(path)
        .map_err(|e| {
            if e.raw_os_error() == Some(ELOOP_ERRNO) {
                return SignerError::new(
                    E_SIGNER_SYMLINK_FORBIDDEN,
                    format!("secret file `{}` must not be a symlink", path.display()),
                );
            }
            SignerError::new(
                E_SIGNER_IO,
                format!("failed opening secret file `{}`: {e}", path.display()),
            )
        })?;
    let meta = f.metadata().map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed fstat on secret file `{}`: {e}", path.display()),
        )
    })?;
    if !meta.file_type().is_file() {
        return Err(SignerError::new(
            E_SIGNER_IO,
            format!("secret file `{}` is not a regular file", path.display()),
        ));
    }
    let mode = meta.permissions().mode() & 0o777;
    if (mode & 0o077) != 0 {
        return Err(SignerError::new(
            E_SIGNER_INSECURE_PERMS,
            format!(
                "secret file `{}` has insecure permissions 0o{:03o} (must be 0o600)",
                path.display(),
                mode
            ),
        ));
    }
    let mut contents = String::new();
    f.read_to_string(&mut contents).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed reading secret file `{}`: {e}", path.display()),
        )
    })?;
    Ok(contents)
}

pub(crate) fn csprng_bytes(out: &mut [u8]) -> Result<(), SignerError> {
    let mut urandom = File::open("/dev/urandom")
        .map_err(|e| SignerError::new(E_SIGNER_IO, format!("failed opening /dev/urandom: {e}")))?;
    urandom.read_exact(out).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed reading CSPRNG bytes from /dev/urandom: {e}"),
        )
    })
}

/// Format current wall-clock UTC time as `YYYY-MM-DDTHH:MM:SSZ` using pure integer civil math.
pub fn current_utc_rfc3339() -> String {
    let secs = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_secs())
        .unwrap_or(0);
    format_unix_secs_rfc3339(secs)
}

fn format_unix_secs_rfc3339(secs: u64) -> String {
    let days = secs / 86_400;
    let rem = secs % 86_400;
    let hour = rem / 3_600;
    let minute = (rem % 3_600) / 60;
    let second = rem % 60;

    // Howard Hinnant's civil-from-days algorithm (days since 1970-01-01).
    let z = days.saturating_add(719_468);
    let era = z / 146_097;
    let doe = z.saturating_sub(era.saturating_mul(146_097));
    let yoe = (doe
        .saturating_sub(doe / 1_460)
        .saturating_add(doe / 36_524)
        .saturating_sub(doe / 146_096))
        / 365;
    let mut year = yoe.saturating_add(era.saturating_mul(400));
    let doy = doe.saturating_sub(
        yoe.saturating_mul(365)
            .saturating_add(yoe / 4)
            .saturating_sub(yoe / 100),
    );
    let mp = (doy.saturating_mul(5).saturating_add(2)) / 153;
    let day = doy
        .saturating_sub((mp.saturating_mul(153).saturating_add(2)) / 5)
        .saturating_add(1);
    let month = if mp < 10 {
        mp.saturating_add(3)
    } else {
        mp.saturating_sub(9)
    };
    if month <= 2 {
        year = year.saturating_add(1);
    }
    format!("{year:04}-{month:02}-{day:02}T{hour:02}:{minute:02}:{second:02}Z")
}

// ============================================================================
// SECTION 2: Pure-Rust SP 800-208 LMS Tree Keygen & Signing Primitives
// ============================================================================

fn lmots_chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(tmp);
    shake256_32(&buf)
}

fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> ZeroizingBytes<32> {
    let mut buf = ZeroizingBytes::<55>::zeroed();
    let s = buf.as_mut_slice();
    s[0..16].copy_from_slice(tree_i);
    s[16..20].copy_from_slice(&q.to_be_bytes());
    s[20..22].copy_from_slice(&i.to_be_bytes());
    s[22] = 0xff;
    s[23..55].copy_from_slice(seed);
    ZeroizingBytes::new(shake256_32(buf.as_array()))
}

fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    for &b in q_hash {
        sum = sum.saturating_add(u16::saturating_sub(255, u16::from(b)));
    }
    let mut out = [0u8; LMOTS_P];
    out[0..32].copy_from_slice(q_hash);
    out[32..34].copy_from_slice(&sum.to_be_bytes());
    out
}

fn lmots_derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
    let mut buf = [0u8; 16 + 4 + 2 + LMOTS_P * 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&D_PBLC);
    for (idx, z) in zs.iter().enumerate() {
        let start = usize::saturating_add(22, idx.saturating_mul(32));
        buf[start..start.saturating_add(32)].copy_from_slice(z);
    }
    shake256_32(&buf)
}

fn lms_leaf_hash(tree_i: &[u8; 16], height: LmsTreeHeight, q: u32, kc: &[u8; 32]) -> [u8; 32] {
    let node_num = height.max_leaves().saturating_add(q);
    let mut buf = [0u8; 16 + 4 + 2 + 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&node_num.to_be_bytes());
    buf[20..22].copy_from_slice(&D_LEAF);
    buf[22..54].copy_from_slice(kc);
    shake256_32(&buf)
}

fn lms_internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut buf = [0u8; 16 + 4 + 2 + 32 + 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&r.to_be_bytes());
    buf[20..22].copy_from_slice(&D_INTR);
    buf[22..54].copy_from_slice(left);
    buf[54..86].copy_from_slice(right);
    shake256_32(&buf)
}

fn compute_lms_leaf(height: LmsTreeHeight, tree_i: &[u8; 16], seed: &[u8; 32], q: u32) -> [u8; 32] {
    let q_be = q.to_be_bytes();
    let mut zs = [[0u8; 32]; LMOTS_P];
    for (i, i_u16) in (0..LMOTS_P).zip(0u16..) {
        let mut tmp = derive_ots_secret(seed, tree_i, q, i_u16);
        for j in 0..255u8 {
            let next = lmots_chain_step(tree_i, &q_be, i_u16, j, tmp.as_array());
            tmp.as_mut_slice().copy_from_slice(&next);
        }
        zs[i] = *tmp.as_array();
    }
    let kc = lmots_derive_kc(tree_i, &q_be, &zs);
    lms_leaf_hash(tree_i, height, q, &kc)
}

/// Build 1-indexed Merkle nodes `nodes[1..2*max_leaves]` (`nodes[0]` unused) for a full
/// SP 800-208 `LMS_SHAKE_M32_H5` or `H10` tree.
pub(crate) fn build_full_lms_tree(
    height: LmsTreeHeight,
    tree_i: &[u8; 16],
    seed: &[u8; 32],
) -> Result<(LmsPublicKey, Vec<[u8; 32]>), SignerError> {
    let max_leaves = height.max_leaves();
    let max_leaves_usize = usize::try_from(max_leaves).map_err(|e| {
        SignerError::new(E_SIGNER_STATE_CORRUPT, format!("tree size overflow: {e}"))
    })?;
    let total_slots = max_leaves_usize.saturating_mul(2);
    let mut nodes = vec![[0u8; 32]; total_slots];

    let leaf_slice = &mut nodes[max_leaves_usize..total_slots];
    let workers = if max_leaves_usize >= 128 {
        std::thread::available_parallelism()
            .map(|n| n.get().clamp(1, 16))
            .unwrap_or(1)
    } else {
        1
    };

    if workers <= 1 {
        for (q_usize, slot) in leaf_slice.iter_mut().enumerate() {
            let q = u32::try_from(q_usize).map_err(|e| {
                SignerError::new(E_SIGNER_STATE_CORRUPT, format!("leaf idx overflow: {e}"))
            })?;
            *slot = compute_lms_leaf(height, tree_i, seed, q);
        }
    } else {
        let chunk_len = max_leaves_usize.div_ceil(workers).max(1);
        std::thread::scope(|scope| {
            for (chunk_idx, chunk) in leaf_slice.chunks_mut(chunk_len).enumerate() {
                let base_q = chunk_idx.saturating_mul(chunk_len);
                scope.spawn(move || {
                    for (offset, slot) in chunk.iter_mut().enumerate() {
                        let q_usize = base_q.saturating_add(offset);
                        if let Ok(q) = u32::try_from(q_usize) {
                            *slot = compute_lms_leaf(height, tree_i, seed, q);
                        }
                    }
                });
            }
        });
    }

    for r in (1..max_leaves_usize).rev() {
        let r_u32 = u32::try_from(r).map_err(|e| {
            SignerError::new(E_SIGNER_STATE_CORRUPT, format!("node idx overflow: {e}"))
        })?;
        let left = nodes[r.saturating_mul(2)];
        let right = nodes[r.saturating_mul(2).saturating_add(1)];
        nodes[r] = lms_internal_hash(tree_i, r_u32, &left, &right);
    }

    let mut pk_wire = [0u8; 56];
    pk_wire[0..4].copy_from_slice(&height.lms_typecode().to_be_bytes());
    pk_wire[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    pk_wire[8..24].copy_from_slice(tree_i);
    pk_wire[24..56].copy_from_slice(&nodes[1]);
    let pk = LmsPublicKey::from_bytes(&pk_wire).map_err(|e| {
        SignerError::new(
            e.code,
            format!("generated invalid LMS pubkey: {}", e.message),
        )
    })?;
    Ok((pk, nodes))
}

pub(crate) fn sign_lms_leaf(
    height: LmsTreeHeight,
    tree_i: &[u8; 16],
    seed: &[u8; 32],
    nodes: &[[u8; 32]],
    q: u32,
    c: [u8; 32],
    msg: &[u8],
) -> Result<LmsSignature, SignerError> {
    let max_leaves = height.max_leaves();
    if q >= max_leaves {
        return Err(SignerError::new(
            E_HSS_KEY_EXHAUSTED,
            format!("LMS leaf index q={q} >= max_leaves={max_leaves}"),
        ));
    }
    if msg.len() > LMS_MAX_MSG_BYTES {
        return Err(SignerError::new(
            E_SIGNER_DOSSIER_INVALID,
            format!(
                "signing message {} bytes exceeds LMS_MAX_MSG_BYTES ({LMS_MAX_MSG_BYTES})",
                msg.len()
            ),
        ));
    }
    let q_be = q.to_be_bytes();
    let mut q_in = Vec::with_capacity(usize::saturating_add(16 + 4 + 2 + 32, msg.len()));
    q_in.extend_from_slice(tree_i);
    q_in.extend_from_slice(&q_be);
    q_in.extend_from_slice(&D_MESG);
    q_in.extend_from_slice(&c);
    q_in.extend_from_slice(msg);
    let q_hash = shake256_32(&q_in);
    let q_cksm = lmots_q_with_cksm(&q_hash);

    let mut wire = Vec::with_capacity(height.signature_bytes());
    wire.extend_from_slice(&q_be);
    wire.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    wire.extend_from_slice(&c);
    for (i, i_u16) in (0..LMOTS_P).zip(0u16..) {
        let a = q_cksm[i];
        let mut tmp = derive_ots_secret(seed, tree_i, q, i_u16);
        for j in 0..a {
            let next = lmots_chain_step(tree_i, &q_be, i_u16, j, tmp.as_array());
            tmp.as_mut_slice().copy_from_slice(&next);
        }
        wire.extend_from_slice(tmp.as_array());
    }
    wire.extend_from_slice(&height.lms_typecode().to_be_bytes());

    let mut node_num = usize::try_from(max_leaves.saturating_add(q)).map_err(|e| {
        SignerError::new(E_SIGNER_STATE_CORRUPT, format!("leaf node overflow: {e}"))
    })?;
    for _ in 0..height.height() {
        let sibling_idx = node_num ^ 1;
        let sibling = nodes.get(sibling_idx).ok_or_else(|| {
            SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                format!("Merkle tree cache missing sibling node {sibling_idx}"),
            )
        })?;
        wire.extend_from_slice(sibling);
        node_num >>= 1;
    }

    LmsSignature::from_bytes(&wire).map_err(|e| {
        SignerError::new(
            e.code,
            format!("generated invalid LMS signature: {}", e.message),
        )
    })
}

fn derive_child_tree_material(
    child_master_seed: &[u8; 32],
    root_seed: &[u8; 32],
    level0_q: u32,
) -> ([u8; 16], ZeroizingBytes<32>, ZeroizingBytes<32>) {
    let q_be = level0_q.to_be_bytes();

    let mut i_in = Vec::with_capacity(64);
    i_in.extend_from_slice(b"noble-hss-child-i/v1\0");
    i_in.extend_from_slice(child_master_seed);
    i_in.extend_from_slice(&q_be);
    let i_in = ZeroizingVec::new(i_in);
    let i_hash = shake256_32(i_in.as_slice());
    let mut child_i = [0u8; 16];
    child_i.copy_from_slice(&i_hash[0..16]);

    let mut seed_in = Vec::with_capacity(64);
    seed_in.extend_from_slice(b"noble-hss-child-seed/v1\0");
    seed_in.extend_from_slice(child_master_seed);
    seed_in.extend_from_slice(&q_be);
    let seed_in = ZeroizingVec::new(seed_in);
    let child_seed = ZeroizingBytes::new(shake256_32(seed_in.as_slice()));

    let mut c_in = Vec::with_capacity(64);
    c_in.extend_from_slice(b"noble-hss-child-sign-c/v1\0");
    c_in.extend_from_slice(root_seed);
    c_in.extend_from_slice(&q_be);
    let c_in = ZeroizingVec::new(c_in);
    let child_sign_c = ZeroizingBytes::new(shake256_32(c_in.as_slice()));

    (child_i, child_seed, child_sign_c)
}

pub(crate) fn encode_nodes_hex(nodes: &[[u8; 32]]) -> Vec<String> {
    nodes.iter().skip(1).map(|n| encode_hex(n)).collect()
}

pub(crate) fn decode_nodes_hex(
    height: LmsTreeHeight,
    nodes_hex: &[String],
    expected_root: &[u8; 32],
) -> Result<Vec<[u8; 32]>, SignerError> {
    let max_leaves_usize = usize::try_from(height.max_leaves()).map_err(|e| {
        SignerError::new(E_SIGNER_STATE_CORRUPT, format!("tree size overflow: {e}"))
    })?;
    let expected_count = max_leaves_usize.saturating_mul(2).saturating_sub(1);
    if nodes_hex.len() != expected_count {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!(
                "Merkle tree cache has {} nodes; expected {expected_count} for {:?}",
                nodes_hex.len(),
                height
            ),
        ));
    }
    let mut nodes = vec![[0u8; 32]; max_leaves_usize.saturating_mul(2)];
    for (idx, h) in nodes_hex.iter().enumerate() {
        let raw = decode_hex(h).map_err(|e| {
            SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                format!("bad node hex: {}", e.message),
            )
        })?;
        if raw.len() != 32 {
            return Err(SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                format!("node {} length {} != 32", idx.saturating_add(1), raw.len()),
            ));
        }
        nodes[idx.saturating_add(1)].copy_from_slice(&raw);
    }
    if &nodes[1] != expected_root {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "cached Merkle tree root T[1] disagrees with stored public key root",
        ));
    }
    Ok(nodes)
}

fn decode_fixed_hex<const N: usize>(
    code: &'static str,
    label: &str,
    hex: &str,
) -> Result<[u8; N], SignerError> {
    let raw = decode_hex(hex.trim())
        .map_err(|e| SignerError::new(code, format!("invalid {label} hex: {}", e.message)))?;
    if raw.len() != N {
        return Err(SignerError::new(
            code,
            format!(
                "{label} must be {N} bytes ({} hex chars), got {} bytes",
                N * 2,
                raw.len()
            ),
        ));
    }
    let mut out = [0u8; N];
    out.copy_from_slice(&raw);
    Ok(out)
}

pub(crate) fn decode_fixed_hex_32(label: &str, hex: &str) -> Result<[u8; 32], SignerError> {
    decode_fixed_hex(E_SIGNER_DOSSIER_INVALID, label, hex)
}

pub(crate) fn decode_fixed_hex_16(label: &str, hex: &str) -> Result<[u8; 16], SignerError> {
    decode_fixed_hex(E_SIGNER_STATE_CORRUPT, label, hex)
}

// ============================================================================
// SECTION 3: Dossier Identity Parsing & High-Level Signer Operations
// ============================================================================

/// Audited outcome of 1-step forward-burn crash recovery on an HSS signing key directory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum HssCrashRecoveryOutcome {
    AlreadyConsistent {
        next_level0_q: u32,
        next_level1_q: u32,
        total_signatures_issued: u64,
        journal_chain_blake3: String,
    },
    ForwardBurnedUncommittedLeaf {
        burned_level0_q: u32,
        burned_level1_q: u32,
        recovered_next_level0_q: u32,
        recovered_next_level1_q: u32,
        total_signatures_issued: u64,
        burned_dossier_blake3: String,
        journal_chain_blake3: String,
    },
}

/// Audited 1-step forward-burn crash recovery for `hss_signer`:
///
/// If a crash occurred strictly between fsyncing `leaf_journal.ndjson` and atomically replacing
/// `state.json`, `leaf_journal.ndjson` is verified intact and strictly **1 leaf** ahead of
/// `state.json`. This function NEVER reuses the committed leaf: it permanently burns that leaf
/// by atomically advancing `state.json` forward to match `leaf_journal.ndjson`.
/// Any gap `> 1`, rollback, state-ahead-of-journal inconsistency, or journal hash-chain tamper
/// STILL fails closed!
pub fn recover_hss_state_forward_burn(
    key_dir: &Path,
    git_guard: GitRepoKeyGuard,
) -> Result<HssCrashRecoveryOutcome, SignerError> {
    enforce_not_in_git_repo(key_dir, git_guard)?;
    ensure_private_key_dir(key_dir)?;
    let _lock = acquire_key_dir_lock(key_dir)?;

    let root_raw = read_secret_file(&key_dir.join(ROOT_KEY_FILE))?;
    let mut root_file: StoredRootKey = serde_json::from_str(&root_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse root_key.json: {e}")))?;
    zeroize_string(&mut root_file.root_seed_hex);
    zeroize_string(&mut root_file.child_master_seed_hex);
    let StoredRootKey {
        schema: root_schema,
        owner: _,
        height,
        root_tree_i_hex: _,
        root_seed_hex: _,
        child_master_seed_hex: _,
        root_tree_nodes_hex: _,
        hss_pubkey_hex,
        root_pubkey_blake3,
        created_at_utc: _,
    } = root_file;
    if root_schema != ROOT_KEY_SCHEMA {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "unexpected root_key.json schema",
        ));
    }
    let root_pk = HssPublicKey::from_hex(&hss_pubkey_hex).map_err(|e| {
        SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("invalid root_key hss_pubkey_hex: {}", e.message),
        )
    })?;
    let recomputed_root_b3 = blake3::Hash::from_bytes(root_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    if root_pk.tree_height() != height || recomputed_root_b3 != root_pubkey_blake3 {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "stored root_key metadata disagrees with hss_pubkey_hex",
        ));
    }

    let state_path = key_dir.join(STATE_FILE);
    let journal_path = key_dir.join(LEAF_JOURNAL_FILE);
    let state_raw = read_secret_file(&state_path)?;
    let state: SignerLeafState = serde_json::from_str(&state_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse state.json: {e}")))?;
    let SignerLeafState {
        schema: state_schema,
        root_pubkey_blake3: state_root_b3,
        height: state_height,
        next_level0_q,
        next_level1_q,
        total_signatures_issued,
        last_updated_utc: _,
    } = state;
    if state_schema != STATE_SCHEMA || state_root_b3 != root_pubkey_blake3 || state_height != height
    {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "state.json metadata disagrees with root_key.json",
        ));
    }

    let max_leaves = height.max_leaves();
    let state_cursor = HssLeafCursor {
        level0_q: next_level0_q,
        level1_q: next_level1_q,
        total_signatures_issued,
    };
    validate_hss_leaf_cursor(state_cursor, max_leaves).map_err(|_| {
        SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "state.json failed Verus HSS cursor validation",
        )
    })?;

    let (journal_l0, journal_l1, journal_total, journal_chain, tail_entry) =
        replay_hss_leaf_journal_with_tail(&journal_path, &root_pubkey_blake3, height)?;
    let journal_cursor = HssLeafCursor {
        level0_q: journal_l0,
        level1_q: journal_l1,
        total_signatures_issued: journal_total,
    };

    let decision = noble_pcc_core::ceremony_journal_core::decide_hss_forward_burn(
        state_cursor,
        journal_cursor,
        max_leaves,
        tail_entry.is_some(),
        tail_entry.as_ref().map_or(0, |e| e.reserved_level0_q),
        tail_entry.as_ref().map_or(0, |e| e.reserved_level1_q),
    )
    .map_err(|err| match err {
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::EmptyJournalDisagreement => {
            SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                "state.json disagrees with empty leaf_journal.ndjson",
            )
        }
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::InvalidMaxLeaves
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::StateCursorOutOfRange
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::JournalCursorOutOfRange
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::HssCursorInvalid => {
            SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                "state.json or journal failed Verus HSS cursor validation",
            )
        }
        noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::ChainLinkMismatch
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::GapExceedsOneStep
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::RollbackOrStateAhead
        | noble_pcc_core::ceremony_journal_core::CeremonyRecoveryError::TailLeafMismatch => {
            SignerError::new(
                E_SIGNER_LEAF_REUSE,
                format!(
                    "refusing crash recovery: state ({next_level0_q},{next_level1_q}) total={total_signatures_issued} is not strictly 1 leaf behind journal ({journal_l0},{journal_l1}) total={journal_total}"
                ),
            )
        }
    })?;

    match decision {
        noble_pcc_core::ceremony_journal_core::HssRecoveryDecision::AlreadyConsistent {
            cursor,
        } => Ok(HssCrashRecoveryOutcome::AlreadyConsistent {
            next_level0_q: cursor.level0_q,
            next_level1_q: cursor.level1_q,
            total_signatures_issued: cursor.total_signatures_issued,
            journal_chain_blake3: journal_chain,
        }),
        noble_pcc_core::ceremony_journal_core::HssRecoveryDecision::ForwardBurnOneLeaf {
            burned_level0_q,
            burned_level1_q,
            recovered_cursor,
        } => {
            let Some(last_entry) = tail_entry else {
                return Err(SignerError::new(
                    E_SIGNER_STATE_CORRUPT,
                    "state.json disagrees with empty leaf_journal.ndjson",
                ));
            };
            let recovered_state = SignerLeafState {
                schema: STATE_SCHEMA.to_string(),
                root_pubkey_blake3,
                height,
                next_level0_q: recovered_cursor.level0_q,
                next_level1_q: recovered_cursor.level1_q,
                total_signatures_issued: recovered_cursor.total_signatures_issued,
                last_updated_utc: current_utc_rfc3339(),
            };
            let recovered_bytes = serde_json::to_vec_pretty(&recovered_state).map_err(|e| {
                SignerError::new(E_SIGNER_BAD_JSON, format!("serialize recovered state: {e}"))
            })?;
            atomic_write_file(&state_path, &recovered_bytes, 0o600)?;

            Ok(HssCrashRecoveryOutcome::ForwardBurnedUncommittedLeaf {
                burned_level0_q,
                burned_level1_q,
                recovered_next_level0_q: recovered_cursor.level0_q,
                recovered_next_level1_q: recovered_cursor.level1_q,
                total_signatures_issued: recovered_cursor.total_signatures_issued,
                burned_dossier_blake3: last_entry.dossier_blake3,
                journal_chain_blake3: journal_chain,
            })
        }
    }
}

/// Extract and cryptographically verify `(dossier_blake3, spec_id, contract_id, abi_id)` from
/// a frozen Noble spec dossier JSON by minting a [`VerifiedDossier`].
pub fn parse_dossier_identity(dossier_path: &Path) -> Result<DossierIdentity, SignerError> {
    VerifiedDossier::load_and_verify(dossier_path).map(VerifiedDossier::into_identity)
}

/// Initialize a new 2-level SP 800-208 HSS human signing key outside any git repository.
pub fn init_hss_key(
    key_dir: &Path,
    height: LmsTreeHeight,
    owner: &str,
    out_pubkey: &Path,
    guard: GitRepoKeyGuard,
) -> Result<ExportedHssPublicKey, SignerError> {
    if owner.trim().is_empty() {
        return Err(SignerError::new(
            E_SIGNER_CLI_ARGS,
            "owner name must be non-empty",
        ));
    }
    enforce_not_in_git_repo(key_dir, guard)?;
    ensure_private_key_dir(key_dir)?;
    let _lock = acquire_key_dir_lock(key_dir)?;

    let root_key_path = key_dir.join(ROOT_KEY_FILE);
    let state_path = key_dir.join(STATE_FILE);
    if root_key_path.exists() || state_path.exists() {
        return Err(SignerError::new(
            E_SIGNER_KEY_ALREADY_EXISTS,
            format!(
                "refusing to overwrite existing HSS key/state in `{}`",
                key_dir.display()
            ),
        ));
    }

    let mut root_tree_i = [0u8; 16];
    let mut root_seed = ZeroizingBytes::<32>::zeroed();
    let mut child_master_seed = ZeroizingBytes::<32>::zeroed();
    csprng_bytes(&mut root_tree_i)?;
    csprng_bytes(root_seed.as_mut_slice())?;
    csprng_bytes(child_master_seed.as_mut_slice())?;

    let (top_pk, root_nodes) = build_full_lms_tree(height, &root_tree_i, root_seed.as_array())?;
    let hss_pk = HssPublicKey::from_top_lms_pubkey(top_pk);
    let hss_pubkey_hex = hss_pk.to_hex();
    let root_pubkey_blake3 = blake3::Hash::from_bytes(hss_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    let created_at_utc = current_utc_rfc3339();

    let root_mat = RootTreeContext {
        height,
        root_tree_i: &root_tree_i,
        root_seed: root_seed.as_array(),
        child_master_seed: child_master_seed.as_array(),
        root_nodes: &root_nodes,
        top_pk: hss_pk.top_pk(),
        root_pubkey_blake3: &root_pubkey_blake3,
    };

    // Pre-build child tree 0 so initial signing is fast and verify its Level-0 signature immediately.
    let mut child0_cache = build_and_sign_child_cache(&root_mat, 0)?;

    let mut stored_root = StoredRootKey {
        schema: ROOT_KEY_SCHEMA.to_string(),
        owner: owner.to_string(),
        height,
        root_tree_i_hex: encode_hex(&root_tree_i),
        root_seed_hex: encode_hex(root_seed.as_array()),
        child_master_seed_hex: encode_hex(child_master_seed.as_array()),
        hss_pubkey_hex: hss_pubkey_hex.clone(),
        root_pubkey_blake3: root_pubkey_blake3.clone(),
        root_tree_nodes_hex: encode_nodes_hex(&root_nodes),
        created_at_utc: created_at_utc.clone(),
    };
    let initial_state = SignerLeafState {
        schema: STATE_SCHEMA.to_string(),
        root_pubkey_blake3: root_pubkey_blake3.clone(),
        height,
        next_level0_q: 0,
        next_level1_q: 0,
        total_signatures_issued: 0,
        last_updated_utc: created_at_utc.clone(),
    };

    let root_json =
        ZeroizingVec::new(serde_json::to_vec_pretty(&stored_root).map_err(|e| {
            SignerError::new(E_SIGNER_BAD_JSON, format!("serialize root key: {e}"))
        })?);
    let cache_json =
        ZeroizingVec::new(serde_json::to_vec_pretty(&child0_cache).map_err(|e| {
            SignerError::new(E_SIGNER_BAD_JSON, format!("serialize child cache: {e}"))
        })?);
    let state_json = serde_json::to_vec_pretty(&initial_state)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize leaf state: {e}")))?;

    zeroize_string(&mut stored_root.root_seed_hex);
    zeroize_string(&mut stored_root.child_master_seed_hex);
    zeroize_string(&mut child0_cache.child_seed_hex);

    atomic_write_file(&root_key_path, root_json.as_slice(), 0o600)?;
    atomic_write_file(
        &key_dir.join(CHILD_CACHE_FILE),
        cache_json.as_slice(),
        0o600,
    )?;
    atomic_write_file(&state_path, &state_json, 0o600)?;
    atomic_write_file(&key_dir.join(LEAF_JOURNAL_FILE), b"", 0o600)?;

    let cap = u64::from(height.max_leaves()).saturating_mul(u64::from(height.max_leaves()));
    let height_u32 = u32::try_from(height.height())
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("height overflow: {e}")))?;
    let exported = ExportedHssPublicKey {
        schema: PUBKEY_EXPORT_SCHEMA.to_string(),
        owner: owner.to_string(),
        algorithm: height.hss_l2_algorithm_label().to_string(),
        levels: HSS_L2_LEVELS,
        height: height_u32,
        total_leaf_capacity: cap,
        hss_pubkey_hex,
        root_pubkey_blake3,
        created_at_utc,
    };
    let pub_json = serde_json::to_vec_pretty(&exported).map_err(|e| {
        SignerError::new(E_SIGNER_BAD_JSON, format!("serialize pubkey export: {e}"))
    })?;
    atomic_write_file(out_pubkey, &pub_json, 0o644)?;
    Ok(exported)
}

struct RootTreeContext<'a> {
    height: LmsTreeHeight,
    root_tree_i: &'a [u8; 16],
    root_seed: &'a [u8; 32],
    child_master_seed: &'a [u8; 32],
    root_nodes: &'a [[u8; 32]],
    top_pk: &'a LmsPublicKey,
    root_pubkey_blake3: &'a str,
}

fn build_and_sign_child_cache(
    ctx: &RootTreeContext<'_>,
    level0_q: u32,
) -> Result<StoredActiveChildCache, SignerError> {
    let (child_i, child_seed, child_sign_c) =
        derive_child_tree_material(ctx.child_master_seed, ctx.root_seed, level0_q);
    let (child_pk, child_nodes) = build_full_lms_tree(ctx.height, &child_i, child_seed.as_array())?;
    let child_pk_wire = child_pk.to_bytes();
    let sig0 = sign_lms_leaf(
        ctx.height,
        ctx.root_tree_i,
        ctx.root_seed,
        ctx.root_nodes,
        level0_q,
        *child_sign_c.as_array(),
        &child_pk_wire,
    )?;
    // Self-check Level-0 signature under root public key before caching!
    verify_lms_signature(ctx.top_pk, &sig0, &child_pk_wire).map_err(|e| {
        SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!(
                "self-check failed for Level-0 child signature q={level0_q}: {}",
                e.message
            ),
        )
    })?;
    Ok(StoredActiveChildCache {
        schema: CHILD_CACHE_SCHEMA.to_string(),
        root_pubkey_blake3: ctx.root_pubkey_blake3.to_string(),
        height: ctx.height,
        child_level0_q: level0_q,
        child_tree_i_hex: encode_hex(&child_i),
        child_seed_hex: encode_hex(child_seed.as_array()),
        child_pubkey_hex: child_pk.to_hex(),
        signed_pub_key_sig_hex: sig0.to_hex(),
        child_tree_nodes_hex: encode_nodes_hex(&child_nodes),
    })
}

/// Read current monotonic leaf state from `<key_dir>/state.json` (read-only inspection).
pub fn read_signer_leaf_state(
    key_dir: &Path,
    guard: GitRepoKeyGuard,
) -> Result<SignerLeafState, SignerError> {
    enforce_not_in_git_repo(key_dir, guard)?;
    let raw = read_secret_file(&key_dir.join(STATE_FILE))?;
    let state: SignerLeafState = serde_json::from_str(&raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse state.json: {e}")))?;
    if state.schema != STATE_SCHEMA {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("unexpected state schema `{}`", state.schema),
        ));
    }
    Ok(state)
}

/// Sign a frozen spec dossier JSON using the next unused 2-level HSS OTS leaf.
///
/// Crash-safety invariant:
/// Advances and `fsync`s `(next_level0_q, next_level1_q)` in `state.json` **BEFORE**
/// computing or emitting the Level-1 OTS signature so a crash or power loss can NEVER
/// cause catastrophic two-time OTS leaf reuse.
pub fn sign_dossier(
    key_dir: &Path,
    dossier_path: &Path,
    out_approval: &Path,
    approved_by_override: Option<&str>,
    approved_at_override: Option<&str>,
    guard: GitRepoKeyGuard,
) -> Result<HssDossierApproval, SignerError> {
    enforce_not_in_git_repo(key_dir, guard)?;
    ensure_private_key_dir(key_dir)?;
    let _lock = acquire_key_dir_lock(key_dir)?;

    let ident = parse_dossier_identity(dossier_path)?;
    let root_raw = ZeroizingString::new(read_secret_file(&key_dir.join(ROOT_KEY_FILE))?);
    let stored_root: StoredRootKey = serde_json::from_str(root_raw.as_str())
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse root_key.json: {e}")))?;
    drop(root_raw);
    let StoredRootKey {
        schema: root_schema,
        owner,
        height,
        root_tree_i_hex,
        mut root_seed_hex,
        mut child_master_seed_hex,
        hss_pubkey_hex,
        root_pubkey_blake3,
        root_tree_nodes_hex,
        created_at_utc: _,
    } = stored_root;
    if root_schema != ROOT_KEY_SCHEMA {
        zeroize_string(&mut root_seed_hex);
        zeroize_string(&mut child_master_seed_hex);
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("unexpected root_key schema `{root_schema}`"),
        ));
    }

    let root_pk = HssPublicKey::from_hex(&hss_pubkey_hex).map_err(|e| {
        SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("invalid root_key hss_pubkey_hex: {}", e.message),
        )
    })?;
    if root_pk.tree_height() != height {
        zeroize_string(&mut root_seed_hex);
        zeroize_string(&mut child_master_seed_hex);
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "stored root_key height disagrees with hss_pubkey_hex",
        ));
    }
    let recomputed_root_b3 = blake3::Hash::from_bytes(root_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    if recomputed_root_b3 != root_pubkey_blake3 {
        zeroize_string(&mut root_seed_hex);
        zeroize_string(&mut child_master_seed_hex);
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "stored root_pubkey_blake3 disagrees with hss_pubkey_hex",
        ));
    }

    let root_tree_i = decode_fixed_hex_16("root_tree_i_hex", &root_tree_i_hex)?;
    let root_seed = ZeroizingBytes::new(decode_fixed_hex_32("root_seed_hex", &root_seed_hex)?);
    let child_master_seed = ZeroizingBytes::new(decode_fixed_hex_32(
        "child_master_seed_hex",
        &child_master_seed_hex,
    )?);
    zeroize_string(&mut root_seed_hex);
    zeroize_string(&mut child_master_seed_hex);
    let root_nodes = decode_nodes_hex(height, &root_tree_nodes_hex, root_pk.top_pk().root())?;

    let state_path = key_dir.join(STATE_FILE);
    let journal_path = key_dir.join(LEAF_JOURNAL_FILE);
    let state_raw = read_secret_file(&state_path)?;
    let state: SignerLeafState = serde_json::from_str(&state_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse state.json: {e}")))?;
    let SignerLeafState {
        schema: state_schema,
        root_pubkey_blake3: state_root_b3,
        height: state_height,
        next_level0_q,
        next_level1_q,
        total_signatures_issued,
        last_updated_utc: _,
    } = state;

    if state_schema != STATE_SCHEMA || state_root_b3 != root_pubkey_blake3 || state_height != height
    {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "state.json metadata disagrees with root_key.json",
        ));
    }

    let max_leaves = height.max_leaves();
    let state_cursor = HssLeafCursor {
        level0_q: next_level0_q,
        level1_q: next_level1_q,
        total_signatures_issued,
    };
    validate_hss_leaf_cursor(state_cursor, max_leaves).map_err(|err| match err {
        HssStateError::KeyExhausted => SignerError::new(
            E_HSS_KEY_EXHAUSTED,
            format!(
                "2-level HSS root key exhausted (level0_q={next_level0_q} >= max_leaves={max_leaves}; all {} leaves consumed)",
                u64::from(max_leaves).saturating_mul(u64::from(max_leaves))
            ),
        ),
        HssStateError::Level1OutOfRange => SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("corrupt state: next_level1_q={next_level1_q} >= max_leaves={max_leaves}"),
        ),
        HssStateError::CounterInvariantViolated => SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!(
                "state.json counter invariant violated: total_signatures_issued={total_signatures_issued} != {next_level0_q}*{max_leaves}+{next_level1_q}"
            ),
        ),
        HssStateError::InvalidMaxLeaves
        | HssStateError::RollbackDetected
        | HssStateError::JournalDisagreement
        | HssStateError::ChildCacheMismatch => SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "state.json failed Verus HSS cursor validation",
        ),
    })?;

    let (journal_l0, journal_l1, journal_total, journal_chain) =
        replay_hss_leaf_journal(&journal_path, &root_pubkey_blake3, height)?;
    let journal_cursor = HssLeafCursor {
        level0_q: journal_l0,
        level1_q: journal_l1,
        total_signatures_issued: journal_total,
    };
    verify_journal_matches_cursor(state_cursor, journal_cursor, max_leaves).map_err(|err| {
        match err {
            HssStateError::RollbackDetected => SignerError::new(
                E_SIGNER_LEAF_REUSE,
                format!(
                    "state.json rollback detected: state ({next_level0_q},{next_level1_q}) total={total_signatures_issued} < journal ({journal_l0},{journal_l1}) total={journal_total}"
                ),
            ),
            HssStateError::JournalDisagreement
            | HssStateError::InvalidMaxLeaves
            | HssStateError::CounterInvariantViolated
            | HssStateError::Level1OutOfRange
            | HssStateError::KeyExhausted
            | HssStateError::ChildCacheMismatch => SignerError::new(
                E_SIGNER_STATE_CORRUPT,
                format!(
                    "state.json ({next_level0_q},{next_level1_q}) total={total_signatures_issued} disagrees with leaf_journal.ndjson ({journal_l0},{journal_l1}) total={journal_total}"
                ),
            ),
        }
    })?;

    let next_cursor = advance_hss_leaf_cursor(state_cursor, max_leaves).map_err(|err| match err {
        HssStateError::KeyExhausted => SignerError::new(
            E_HSS_KEY_EXHAUSTED,
            format!(
                "2-level HSS root key exhausted (level0_q={next_level0_q} >= max_leaves={max_leaves}; all {} leaves consumed)",
                u64::from(max_leaves).saturating_mul(u64::from(max_leaves))
            ),
        ),
        HssStateError::Level1OutOfRange
        | HssStateError::InvalidMaxLeaves
        | HssStateError::CounterInvariantViolated
        | HssStateError::RollbackDetected
        | HssStateError::JournalDisagreement
        | HssStateError::ChildCacheMismatch => SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("corrupt state: cannot advance cursor ({next_level0_q},{next_level1_q})"),
        ),
    })?;

    let approved_by = approved_by_override.unwrap_or(&owner);
    if approved_by.trim().is_empty() {
        return Err(SignerError::new(
            E_SIGNER_CLI_ARGS,
            "approved_by must be non-empty",
        ));
    }
    let approved_at_utc = match approved_at_override {
        Some(ts) => ts.to_string(),
        None => current_utc_rfc3339(),
    };
    let signing_msg = canonical_approval_signing_message(
        &ident.dossier_blake3,
        &ident.spec_id,
        &ident.contract_id,
        &ident.abi_id,
        approved_by,
        &approved_at_utc,
    )
    .map_err(|e| SignerError::new(e.code, e.message))?;

    // Load or roll over to child tree `next_level0_q` BEFORE advancing state so cache is verified.
    let cache_path = key_dir.join(CHILD_CACHE_FILE);
    let root_ctx = RootTreeContext {
        height,
        root_tree_i: &root_tree_i,
        root_seed: root_seed.as_array(),
        child_master_seed: child_master_seed.as_array(),
        root_nodes: &root_nodes,
        top_pk: root_pk.top_pk(),
        root_pubkey_blake3: &root_pubkey_blake3,
    };
    let mut child_cache = load_or_rotate_child_cache(&cache_path, &root_ctx, next_level0_q)?;

    let child_pk = LmsPublicKey::from_hex(&child_cache.child_pubkey_hex).map_err(|e| {
        SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("invalid cached child_pk: {}", e.message),
        )
    })?;
    let sig0 = LmsSignature::from_hex(&child_cache.signed_pub_key_sig_hex).map_err(|e| {
        SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("invalid cached sig0: {}", e.message),
        )
    })?;
    let child_i = decode_fixed_hex_16("child_tree_i_hex", &child_cache.child_tree_i_hex)?;
    let child_seed = ZeroizingBytes::new(decode_fixed_hex_32(
        "child_seed_hex",
        &child_cache.child_seed_hex,
    )?);
    zeroize_string(&mut child_cache.child_seed_hex);
    let child_nodes = decode_nodes_hex(height, &child_cache.child_tree_nodes_hex, child_pk.root())?;

    // CRITICAL CRASH-SAFETY BARRIER:
    // Append+fsync BLAKE3-chained `leaf_journal.ndjson` AND durably fsync + atomically rename
    // `state.json` BEFORE computing or emitting the Level-1 OTS signature!
    let HssLeafCursor {
        level0_q: new_level0_q,
        level1_q: new_level1_q,
        total_signatures_issued: new_total,
    } = next_cursor;
    let new_chain = hss_step_chain_digest(
        &journal_chain,
        next_level0_q,
        next_level1_q,
        new_total,
        &ident.dossier_blake3_hex,
    );
    let journal_entry = HssLeafJournalEntry {
        schema: HSS_JOURNAL_SCHEMA.to_string(),
        root_pubkey_blake3: root_pubkey_blake3.clone(),
        reserved_level0_q: next_level0_q,
        reserved_level1_q: next_level1_q,
        next_level0_q: new_level0_q,
        next_level1_q: new_level1_q,
        total_signatures_issued: new_total,
        dossier_blake3: ident.dossier_blake3_hex.clone(),
        prev_chain_blake3: journal_chain,
        chain_blake3: new_chain,
        recorded_at_utc: approved_at_utc.clone(),
    };
    append_hss_journal_entry(&journal_path, &journal_entry)?;

    let updated_state = SignerLeafState {
        schema: STATE_SCHEMA.to_string(),
        root_pubkey_blake3: root_pubkey_blake3.clone(),
        height,
        next_level0_q: new_level0_q,
        next_level1_q: new_level1_q,
        total_signatures_issued: new_total,
        last_updated_utc: approved_at_utc.clone(),
    };
    let updated_state_json = serde_json::to_vec_pretty(&updated_state).map_err(|e| {
        SignerError::new(E_SIGNER_BAD_JSON, format!("serialize updated state: {e}"))
    })?;
    atomic_write_file(&state_path, &updated_state_json, 0o600)?;

    // Only AFTER both leaf_journal.ndjson and state.json are durably advanced do we mint OTS!
    let mut msg_c = ZeroizingBytes::<32>::zeroed();
    csprng_bytes(msg_c.as_mut_slice())?;
    let sig1 = sign_lms_leaf(
        height,
        &child_i,
        child_seed.as_array(),
        &child_nodes,
        next_level1_q,
        *msg_c.as_array(),
        &signing_msg,
    )?;
    let hss_sig = HssSignature::from_parts(sig0, child_pk, sig1)
        .map_err(|e| SignerError::new(e.code, e.message))?;

    // Self-verify against trusted `noble-pcc::pqc_lms::verify_hss_signature` before writing output!
    let audit = verify_hss_signature(&root_pk, &signing_msg, &hss_sig).map_err(|e| {
        SignerError::new(
            e.code,
            format!("self-verify HSS signature failed: {}", e.message),
        )
    })?;

    let approval = HssDossierApproval {
        schema: HSS_DOSSIER_APPROVAL_SCHEMA.to_string(),
        dossier_blake3: ident.dossier_blake3_hex,
        spec_id: ident.spec_id_hex,
        contract_id: ident.contract_id_hex,
        abi_id: ident.abi_id_hex,
        approved_by: approved_by.to_string(),
        approved_at_utc,
        signature_kind: height.hss_approval_signature_kind().to_string(),
        root_pubkey_blake3,
        level0_leaf_q: audit.level0_leaf_q(),
        level1_leaf_q: audit.level1_leaf_q(),
        hss_signature_hex: hss_sig.to_hex(),
    };
    let approval_json = serde_json::to_vec_pretty(&approval)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize approval: {e}")))?;
    atomic_write_file(out_approval, &approval_json, 0o644)?;
    Ok(approval)
}

fn load_or_rotate_child_cache(
    cache_path: &Path,
    ctx: &RootTreeContext<'_>,
    target_level0_q: u32,
) -> Result<StoredActiveChildCache, SignerError> {
    if cache_path.exists() {
        let raw = ZeroizingString::new(read_secret_file(cache_path)?);
        if let Ok(cache) = serde_json::from_str::<StoredActiveChildCache>(raw.as_str()) {
            if cache.schema == CHILD_CACHE_SCHEMA
                && cache.root_pubkey_blake3 == ctx.root_pubkey_blake3
                && cache.height == ctx.height
            {
                if let (Ok(cpk), Ok(sig0)) = (
                    LmsPublicKey::from_hex(&cache.child_pubkey_hex),
                    LmsSignature::from_hex(&cache.signed_pub_key_sig_hex),
                ) {
                    if let Ok(audit) = verify_lms_signature(ctx.top_pk, &sig0, &cpk.to_bytes()) {
                        if verify_child_cache_matches_l0(
                            cache.child_level0_q,
                            audit.leaf_index_q(),
                            target_level0_q,
                        )
                        .is_ok()
                        {
                            return Ok(cache);
                        }
                    }
                }
            }
        }
    }

    let rotated = build_and_sign_child_cache(ctx, target_level0_q)?;
    let cache_json = ZeroizingVec::new(serde_json::to_vec_pretty(&rotated).map_err(|e| {
        SignerError::new(
            E_SIGNER_BAD_JSON,
            format!("serialize rotated child cache: {e}"),
        )
    })?);
    atomic_write_file(cache_path, cache_json.as_slice(), 0o600)?;
    Ok(rotated)
}

/// Verify a detached 2-level HSS dossier approval against `<PUB.json>` and `<DOSSIER.json>`
/// using `noble_verify_core::pqc_lms::verify_hss_signature`.
pub fn verify_dossier_approval(
    pubkey_path: &Path,
    dossier_path: &Path,
    approval_path: &Path,
) -> Result<VerifiedApprovalReport, SignerError> {
    let pub_raw = fs::read_to_string(pubkey_path).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed reading pubkey `{}`: {e}", pubkey_path.display()),
        )
    })?;
    let exported_pk: ExportedHssPublicKey = serde_json::from_str(&pub_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse pubkey JSON: {e}")))?;
    let ExportedHssPublicKey {
        schema: pub_schema,
        owner,
        algorithm: pub_algorithm,
        levels,
        height: pub_height,
        total_leaf_capacity,
        hss_pubkey_hex,
        root_pubkey_blake3: pub_root_b3,
        created_at_utc: _,
    } = exported_pk;

    if pub_schema != PUBKEY_EXPORT_SCHEMA {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            format!("unexpected pubkey schema `{pub_schema}`"),
        ));
    }
    if levels != HSS_L2_LEVELS {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            format!("unexpected pubkey levels={levels}"),
        ));
    }
    let root_pk =
        HssPublicKey::from_hex(&hss_pubkey_hex).map_err(|e| SignerError::new(e.code, e.message))?;
    let expected_height_u32 = u32::try_from(root_pk.tree_height().height())
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("height overflow: {e}")))?;
    let expected_cap = u64::from(root_pk.tree_height().max_leaves())
        .saturating_mul(u64::from(root_pk.tree_height().max_leaves()));
    let computed_root_b3 = blake3::Hash::from_bytes(root_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    if pub_height != expected_height_u32
        || total_leaf_capacity != expected_cap
        || pub_algorithm != root_pk.tree_height().hss_l2_algorithm_label()
        || pub_root_b3 != computed_root_b3
    {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            "pubkey JSON metadata disagrees with hss_pubkey_hex wire bytes",
        ));
    }

    let ident = parse_dossier_identity(dossier_path)?;
    let app_raw = fs::read_to_string(approval_path).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed reading approval `{}`: {e}", approval_path.display()),
        )
    })?;
    let approval: HssDossierApproval = serde_json::from_str(&app_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse approval JSON: {e}")))?;
    let HssDossierApproval {
        schema: app_schema,
        dossier_blake3,
        spec_id,
        contract_id,
        abi_id,
        approved_by,
        approved_at_utc,
        signature_kind,
        root_pubkey_blake3: app_root_b3,
        level0_leaf_q,
        level1_leaf_q,
        hss_signature_hex,
    } = approval;

    if app_schema != HSS_DOSSIER_APPROVAL_SCHEMA {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            format!("unexpected approval schema `{app_schema}`"),
        ));
    }
    if signature_kind != root_pk.tree_height().hss_approval_signature_kind() {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            format!(
                "approval signature_kind `{signature_kind}` disagrees with pubkey kind `{}`",
                root_pk.tree_height().hss_approval_signature_kind()
            ),
        ));
    }
    if app_root_b3 != computed_root_b3 {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            "approval root_pubkey_blake3 disagrees with supplied public key",
        ));
    }
    if dossier_blake3 != ident.dossier_blake3_hex
        || spec_id != ident.spec_id_hex
        || contract_id != ident.contract_id_hex
        || abi_id != ident.abi_id_hex
    {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            "approval identity fields (dossier_blake3/spec_id/contract_id/abi_id) disagree with dossier JSON",
        ));
    }

    let msg = canonical_approval_signing_message(
        &ident.dossier_blake3,
        &ident.spec_id,
        &ident.contract_id,
        &ident.abi_id,
        &approved_by,
        &approved_at_utc,
    )
    .map_err(|e| SignerError::new(e.code, e.message))?;

    let hss_sig = HssSignature::from_hex(&hss_signature_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
    let audit = verify_hss_signature(&root_pk, &msg, &hss_sig)
        .map_err(|e| SignerError::new(e.code, e.message))?;

    if audit.level0_leaf_q() != level0_leaf_q || audit.level1_leaf_q() != level1_leaf_q {
        return Err(SignerError::new(
            E_SIGNER_APPROVAL_MISMATCH,
            format!(
                "approval leaf indices ({level0_leaf_q}, {level1_leaf_q}) disagree with cryptographically verified leaves ({}, {})",
                audit.level0_leaf_q(),
                audit.level1_leaf_q()
            ),
        ));
    }

    Ok(VerifiedApprovalReport {
        verified: true,
        owner,
        approved_by,
        approved_at_utc,
        dossier_blake3,
        spec_id,
        contract_id,
        abi_id,
        audit,
    })
}

/// Helper for tests verifying key-dir path helper consistency.
pub fn state_file_path(key_dir: &Path) -> PathBuf {
    key_dir.join(STATE_FILE)
}
