#![forbid(unsafe_code)]
//! Core stateful 2-level NIST SP 800-208 HSS/LMS keygen, crash-safe leaf advancement,
//! child-tree rollover, and detached spec dossier approval signing/verification.

use std::fmt;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pqc_lms::{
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

pub const E_SIGNER_KEY_IN_GIT_REPO: &str = "E_SIGNER_KEY_IN_GIT_REPO";
pub const E_HSS_KEY_EXHAUSTED: &str = "E_HSS_KEY_EXHAUSTED";
pub const E_SIGNER_INSECURE_PERMS: &str = "E_SIGNER_INSECURE_PERMS";
pub const E_SIGNER_SYMLINK_FORBIDDEN: &str = "E_SIGNER_SYMLINK_FORBIDDEN";
pub const E_SIGNER_LOCK_BUSY: &str = "E_SIGNER_LOCK_BUSY";
pub const E_SIGNER_KEY_ALREADY_EXISTS: &str = "E_SIGNER_KEY_ALREADY_EXISTS";
pub const E_SIGNER_IO: &str = "E_SIGNER_IO";
pub const E_SIGNER_BAD_JSON: &str = "E_SIGNER_BAD_JSON";
pub const E_SIGNER_STATE_CORRUPT: &str = "E_SIGNER_STATE_CORRUPT";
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
const LOCK_FILE: &str = "signer.lock";

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const O_NOFOLLOW: i32 = 0x20000;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const O_NOFOLLOW: i32 = 0x10000;
#[cfg(target_os = "macos")]
const O_NOFOLLOW: i32 = 0x0100;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Structured fail-closed error for `noble-human-signer`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignerError {
    pub code: &'static str,
    pub message: String,
}

impl SignerError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for SignerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for SignerError {}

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
    height: LmsTreeHeight,
    child_level0_q: u32,
    child_tree_i_hex: String,
    child_seed_hex: String,
    child_pubkey_hex: String,
    signed_pub_key_sig_hex: String,
    child_tree_nodes_hex: Vec<String>,
}

/// Parsed 4-layer identity fields extracted from a frozen Noble spec dossier JSON.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DossierIdentity {
    pub dossier_blake3: [u8; 32],
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub dossier_blake3_hex: String,
    pub spec_id_hex: String,
    pub contract_id_hex: String,
    pub abi_id_hex: String,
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
                format!("key directory `{}` must not be a symlink", key_dir.display()),
            ));
        }
        if !meta.is_dir() {
            return Err(SignerError::new(
                E_SIGNER_IO,
                format!("key path `{}` exists and is not a directory", key_dir.display()),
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
            format!("signer key directory `{}` is locked by another process: {e}", key_dir.display()),
        )
    })?;
    Ok(file)
}

/// Crash-safe atomic write with `O_NOFOLLOW` + `create_new` + `0o600` + `fsync` + atomic rename + dir `fsync`.
pub(crate) fn atomic_write_file(dest: &Path, bytes: &[u8], file_mode: u32) -> Result<(), SignerError> {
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
                format!("failed creating parent directory `{}`: {e}", parent.display()),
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

    let file_name = dest
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| {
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
                format!("failed creating atomic temp file `{}`: {e}", tmp_path.display()),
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
            format!("failed writing/fsyncing temp file `{}`: {e}", tmp_path.display()),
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
            format!("failed opening parent directory `{}` for fsync: {e}", parent.display()),
        )
    })?;
    dir_file.sync_all().map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed fsync on parent directory `{}`: {e}", parent.display()),
        )
    })?;
    Ok(())
}

pub(crate) fn read_secret_file(path: &Path) -> Result<String, SignerError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed stat on secret file `{}`: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(SignerError::new(
            E_SIGNER_SYMLINK_FORBIDDEN,
            format!("secret file `{}` must not be a symlink", path.display()),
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
    let mut f = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW)
        .open(path)
        .map_err(|e| {
            SignerError::new(
                E_SIGNER_IO,
                format!("failed opening secret file `{}`: {e}", path.display()),
            )
        })?;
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
    let mut urandom = File::open("/dev/urandom").map_err(|e| {
        SignerError::new(E_SIGNER_IO, format!("failed opening /dev/urandom: {e}"))
    })?;
    urandom.read_exact(out).map_err(|e| {
        SignerError::new(E_SIGNER_IO, format!("failed reading CSPRNG bytes from /dev/urandom: {e}"))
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

fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
    let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(&q.to_be_bytes());
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = 0xff;
    buf[23..55].copy_from_slice(seed);
    shake256_32(&buf)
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

fn compute_lms_leaf(
    height: LmsTreeHeight,
    tree_i: &[u8; 16],
    seed: &[u8; 32],
    q: u32,
) -> [u8; 32] {
    let q_be = q.to_be_bytes();
    let mut zs = [[0u8; 32]; LMOTS_P];
    for (i, i_u16) in (0..LMOTS_P).zip(0u16..) {
        let mut tmp = derive_ots_secret(seed, tree_i, q, i_u16);
        for j in 0..255u8 {
            tmp = lmots_chain_step(tree_i, &q_be, i_u16, j, &tmp);
        }
        zs[i] = tmp;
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
    let max_leaves_usize = usize::try_from(max_leaves)
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("tree size overflow: {e}")))?;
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
            let q = u32::try_from(q_usize)
                .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("leaf idx overflow: {e}")))?;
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
        let r_u32 = u32::try_from(r)
            .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("node idx overflow: {e}")))?;
        let left = nodes[r.saturating_mul(2)];
        let right = nodes[r.saturating_mul(2).saturating_add(1)];
        nodes[r] = lms_internal_hash(tree_i, r_u32, &left, &right);
    }

    let mut pk_wire = [0u8; 56];
    pk_wire[0..4].copy_from_slice(&height.lms_typecode().to_be_bytes());
    pk_wire[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
    pk_wire[8..24].copy_from_slice(tree_i);
    pk_wire[24..56].copy_from_slice(&nodes[1]);
    let pk = LmsPublicKey::from_bytes(&pk_wire)
        .map_err(|e| SignerError::new(e.code, format!("generated invalid LMS pubkey: {}", e.message)))?;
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
            format!("signing message {} bytes exceeds LMS_MAX_MSG_BYTES ({LMS_MAX_MSG_BYTES})", msg.len()),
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
            tmp = lmots_chain_step(tree_i, &q_be, i_u16, j, &tmp);
        }
        wire.extend_from_slice(&tmp);
    }
    wire.extend_from_slice(&height.lms_typecode().to_be_bytes());

    let mut node_num = usize::try_from(max_leaves.saturating_add(q))
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("leaf node overflow: {e}")))?;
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

    LmsSignature::from_bytes(&wire)
        .map_err(|e| SignerError::new(e.code, format!("generated invalid LMS signature: {}", e.message)))
}

fn derive_child_tree_material(
    child_master_seed: &[u8; 32],
    root_seed: &[u8; 32],
    level0_q: u32,
) -> ([u8; 16], [u8; 32], [u8; 32]) {
    let q_be = level0_q.to_be_bytes();

    let mut i_in = Vec::with_capacity(64);
    i_in.extend_from_slice(b"noble-hss-child-i/v1\0");
    i_in.extend_from_slice(child_master_seed);
    i_in.extend_from_slice(&q_be);
    let i_hash = shake256_32(&i_in);
    let mut child_i = [0u8; 16];
    child_i.copy_from_slice(&i_hash[0..16]);

    let mut seed_in = Vec::with_capacity(64);
    seed_in.extend_from_slice(b"noble-hss-child-seed/v1\0");
    seed_in.extend_from_slice(child_master_seed);
    seed_in.extend_from_slice(&q_be);
    let child_seed = shake256_32(&seed_in);

    let mut c_in = Vec::with_capacity(64);
    c_in.extend_from_slice(b"noble-hss-child-sign-c/v1\0");
    c_in.extend_from_slice(root_seed);
    c_in.extend_from_slice(&q_be);
    let child_sign_c = shake256_32(&c_in);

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
    let max_leaves_usize = usize::try_from(height.max_leaves())
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("tree size overflow: {e}")))?;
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
        let raw = decode_hex(h)
            .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("bad node hex: {}", e.message)))?;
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

pub(crate) fn decode_fixed_hex_32(label: &str, hex: &str) -> Result<[u8; 32], SignerError> {
    let raw = decode_hex(hex.trim()).map_err(|e| {
        SignerError::new(E_SIGNER_DOSSIER_INVALID, format!("invalid {label} hex: {}", e.message))
    })?;
    if raw.len() != 32 {
        return Err(SignerError::new(
            E_SIGNER_DOSSIER_INVALID,
            format!("{label} must be 32 bytes (64 hex chars), got {} bytes", raw.len()),
        ));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&raw);
    Ok(out)
}

pub(crate) fn decode_fixed_hex_16(label: &str, hex: &str) -> Result<[u8; 16], SignerError> {
    let raw = decode_hex(hex.trim()).map_err(|e| {
        SignerError::new(E_SIGNER_STATE_CORRUPT, format!("invalid {label} hex: {}", e.message))
    })?;
    if raw.len() != 16 {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("{label} must be 16 bytes (32 hex chars), got {} bytes", raw.len()),
        ));
    }
    let mut out = [0u8; 16];
    out.copy_from_slice(&raw);
    Ok(out)
}

// ============================================================================
// SECTION 3: Dossier Identity Parsing & High-Level Signer Operations
// ============================================================================

/// Extract `(dossier_blake3, spec_id, contract_id, abi_id)` from a frozen Noble spec dossier JSON.
pub fn parse_dossier_identity(dossier_path: &Path) -> Result<DossierIdentity, SignerError> {
    let raw = fs::read_to_string(dossier_path).map_err(|e| {
        SignerError::new(
            E_SIGNER_IO,
            format!("failed reading dossier `{}`: {e}", dossier_path.display()),
        )
    })?;
    let val: serde_json::Value = serde_json::from_str(&raw).map_err(|e| {
        SignerError::new(
            E_SIGNER_DOSSIER_INVALID,
            format!("invalid dossier JSON `{}`: {e}", dossier_path.display()),
        )
    })?;
    let dossier_obj = val.get("dossier").ok_or_else(|| {
        SignerError::new(E_SIGNER_DOSSIER_INVALID, "missing top-level `dossier` object")
    })?;
    let dossier_blake3_hex = dossier_obj
        .get("dossier_blake3")
        .and_then(|v| v.as_str())
        .ok_or_else(|| {
            SignerError::new(E_SIGNER_DOSSIER_INVALID, "missing `dossier.dossier_blake3` string")
        })?
        .to_string();
    let ident = dossier_obj.get("identity").ok_or_else(|| {
        SignerError::new(E_SIGNER_DOSSIER_INVALID, "missing `dossier.identity` object")
    })?;
    let spec_id_hex = ident
        .get("spec_id")
        .and_then(|v| v.as_str())
        .ok_or_else(|| {
            SignerError::new(E_SIGNER_DOSSIER_INVALID, "missing `dossier.identity.spec_id` string")
        })?
        .to_string();
    let contract_id_hex = ident
        .get("contract_id")
        .and_then(|v| v.as_str())
        .ok_or_else(|| {
            SignerError::new(
                E_SIGNER_DOSSIER_INVALID,
                "missing `dossier.identity.contract_id` string",
            )
        })?
        .to_string();
    let abi_ids = ident
        .get("abi_ids")
        .and_then(|v| v.as_array())
        .ok_or_else(|| {
            SignerError::new(E_SIGNER_DOSSIER_INVALID, "missing `dossier.identity.abi_ids` array")
        })?;
    if abi_ids.len() != 1 {
        return Err(SignerError::new(
            E_SIGNER_DOSSIER_INVALID,
            format!(
                "expected exactly 1 entry in `dossier.identity.abi_ids`, found {}",
                abi_ids.len()
            ),
        ));
    }
    let abi_id_hex = abi_ids[0]
        .get("abi_id")
        .and_then(|v| v.as_str())
        .ok_or_else(|| {
            SignerError::new(
                E_SIGNER_DOSSIER_INVALID,
                "missing `dossier.identity.abi_ids[0].abi_id` string",
            )
        })?
        .to_string();

    let dossier_blake3 = decode_fixed_hex_32("dossier_blake3", &dossier_blake3_hex)?;
    let spec_id = decode_fixed_hex_32("spec_id", &spec_id_hex)?;
    let contract_id = decode_fixed_hex_32("contract_id", &contract_id_hex)?;
    let abi_id = decode_fixed_hex_32("abi_id", &abi_id_hex)?;

    Ok(DossierIdentity {
        dossier_blake3,
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3_hex,
        spec_id_hex,
        contract_id_hex,
        abi_id_hex,
    })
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
    let mut root_seed = [0u8; 32];
    let mut child_master_seed = [0u8; 32];
    csprng_bytes(&mut root_tree_i)?;
    csprng_bytes(&mut root_seed)?;
    csprng_bytes(&mut child_master_seed)?;

    let (top_pk, root_nodes) = build_full_lms_tree(height, &root_tree_i, &root_seed)?;
    let hss_pk = HssPublicKey::from_top_lms_pubkey(top_pk);
    let hss_pubkey_hex = hss_pk.to_hex();
    let root_pubkey_blake3 = blake3::Hash::from_bytes(hss_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    let created_at_utc = current_utc_rfc3339();

    let root_mat = RootTreeContext {
        height,
        root_tree_i: &root_tree_i,
        root_seed: &root_seed,
        child_master_seed: &child_master_seed,
        root_nodes: &root_nodes,
        top_pk: hss_pk.top_pk(),
        root_pubkey_blake3: &root_pubkey_blake3,
    };

    // Pre-build child tree 0 so initial signing is fast and verify its Level-0 signature immediately.
    let child0_cache = build_and_sign_child_cache(&root_mat, 0)?;

    let stored_root = StoredRootKey {
        schema: ROOT_KEY_SCHEMA.to_string(),
        owner: owner.to_string(),
        height,
        root_tree_i_hex: encode_hex(&root_tree_i),
        root_seed_hex: encode_hex(&root_seed),
        child_master_seed_hex: encode_hex(&child_master_seed),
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

    let root_json = serde_json::to_vec_pretty(&stored_root)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize root key: {e}")))?;
    let cache_json = serde_json::to_vec_pretty(&child0_cache)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize child cache: {e}")))?;
    let state_json = serde_json::to_vec_pretty(&initial_state)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize leaf state: {e}")))?;

    atomic_write_file(&root_key_path, &root_json, 0o600)?;
    atomic_write_file(&key_dir.join(CHILD_CACHE_FILE), &cache_json, 0o600)?;
    atomic_write_file(&state_path, &state_json, 0o600)?;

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
    let pub_json = serde_json::to_vec_pretty(&exported)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize pubkey export: {e}")))?;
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
    let (child_pk, child_nodes) = build_full_lms_tree(ctx.height, &child_i, &child_seed)?;
    let child_pk_wire = child_pk.to_bytes();
    let sig0 = sign_lms_leaf(
        ctx.height,
        ctx.root_tree_i,
        ctx.root_seed,
        ctx.root_nodes,
        level0_q,
        child_sign_c,
        &child_pk_wire,
    )?;
    // Self-check Level-0 signature under root public key before caching!
    verify_lms_signature(ctx.top_pk, &sig0, &child_pk_wire).map_err(|e| {
        SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("self-check failed for Level-0 child signature q={level0_q}: {}", e.message),
        )
    })?;
    Ok(StoredActiveChildCache {
        schema: CHILD_CACHE_SCHEMA.to_string(),
        root_pubkey_blake3: ctx.root_pubkey_blake3.to_string(),
        height: ctx.height,
        child_level0_q: level0_q,
        child_tree_i_hex: encode_hex(&child_i),
        child_seed_hex: encode_hex(&child_seed),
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
    let root_raw = read_secret_file(&key_dir.join(ROOT_KEY_FILE))?;
    let stored_root: StoredRootKey = serde_json::from_str(&root_raw)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("parse root_key.json: {e}")))?;
    let StoredRootKey {
        schema: root_schema,
        owner,
        height,
        root_tree_i_hex,
        root_seed_hex,
        child_master_seed_hex,
        hss_pubkey_hex,
        root_pubkey_blake3,
        root_tree_nodes_hex,
        created_at_utc: _,
    } = stored_root;
    if root_schema != ROOT_KEY_SCHEMA {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("unexpected root_key schema `{root_schema}`"),
        ));
    }

    let root_pk = HssPublicKey::from_hex(&hss_pubkey_hex)
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("invalid root_key hss_pubkey_hex: {}", e.message)))?;
    if root_pk.tree_height() != height {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "stored root_key height disagrees with hss_pubkey_hex",
        ));
    }
    let recomputed_root_b3 = blake3::Hash::from_bytes(root_pk.pubkey_blake3())
        .to_hex()
        .to_string();
    if recomputed_root_b3 != root_pubkey_blake3 {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "stored root_pubkey_blake3 disagrees with hss_pubkey_hex",
        ));
    }

    let root_tree_i = decode_fixed_hex_16("root_tree_i_hex", &root_tree_i_hex)?;
    let root_seed = decode_fixed_hex_32("root_seed_hex", &root_seed_hex)?;
    let child_master_seed = decode_fixed_hex_32("child_master_seed_hex", &child_master_seed_hex)?;
    let root_nodes = decode_nodes_hex(height, &root_tree_nodes_hex, root_pk.top_pk().root())?;

    let state_path = key_dir.join(STATE_FILE);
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

    if state_schema != STATE_SCHEMA || state_root_b3 != root_pubkey_blake3 || state_height != height {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            "state.json metadata disagrees with root_key.json",
        ));
    }

    let max_leaves = height.max_leaves();
    if next_level0_q >= max_leaves {
        return Err(SignerError::new(
            E_HSS_KEY_EXHAUSTED,
            format!(
                "2-level HSS root key exhausted (level0_q={next_level0_q} >= max_leaves={max_leaves}; all {} leaves consumed)",
                u64::from(max_leaves).saturating_mul(u64::from(max_leaves))
            ),
        ));
    }
    if next_level1_q >= max_leaves {
        return Err(SignerError::new(
            E_SIGNER_STATE_CORRUPT,
            format!("corrupt state: next_level1_q={next_level1_q} >= max_leaves={max_leaves}"),
        ));
    }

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
        root_seed: &root_seed,
        child_master_seed: &child_master_seed,
        root_nodes: &root_nodes,
        top_pk: root_pk.top_pk(),
        root_pubkey_blake3: &root_pubkey_blake3,
    };
    let child_cache = load_or_rotate_child_cache(&cache_path, &root_ctx, next_level0_q)?;

    let child_pk = LmsPublicKey::from_hex(&child_cache.child_pubkey_hex)
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("invalid cached child_pk: {}", e.message)))?;
    let sig0 = LmsSignature::from_hex(&child_cache.signed_pub_key_sig_hex)
        .map_err(|e| SignerError::new(E_SIGNER_STATE_CORRUPT, format!("invalid cached sig0: {}", e.message)))?;
    let child_i = decode_fixed_hex_16("child_tree_i_hex", &child_cache.child_tree_i_hex)?;
    let child_seed = decode_fixed_hex_32("child_seed_hex", &child_cache.child_seed_hex)?;
    let child_nodes = decode_nodes_hex(height, &child_cache.child_tree_nodes_hex, child_pk.root())?;

    // CRITICAL CRASH-SAFETY BARRIER:
    // Compute next monotonic state (with automatic child-tree rollover at leaf max_leaves-1)
    // and durably fsync + atomically rename state.json BEFORE computing/emitting signature!
    let (new_level0_q, new_level1_q) = if next_level1_q.saturating_add(1) < max_leaves {
        (next_level0_q, next_level1_q.saturating_add(1))
    } else {
        (next_level0_q.saturating_add(1), 0)
    };
    let updated_state = SignerLeafState {
        schema: STATE_SCHEMA.to_string(),
        root_pubkey_blake3: root_pubkey_blake3.clone(),
        height,
        next_level0_q: new_level0_q,
        next_level1_q: new_level1_q,
        total_signatures_issued: total_signatures_issued.saturating_add(1),
        last_updated_utc: approved_at_utc.clone(),
    };
    let updated_state_json = serde_json::to_vec_pretty(&updated_state)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize updated state: {e}")))?;
    atomic_write_file(&state_path, &updated_state_json, 0o600)?;

    // Only AFTER state.json is durably advanced on disk do we mint the one-time signature!
    let mut msg_c = [0u8; 32];
    csprng_bytes(&mut msg_c)?;
    let sig1 = sign_lms_leaf(
        height,
        &child_i,
        &child_seed,
        &child_nodes,
        next_level1_q,
        msg_c,
        &signing_msg,
    )?;
    let hss_sig = HssSignature::from_parts(sig0, child_pk, sig1)
        .map_err(|e| SignerError::new(e.code, e.message))?;

    // Self-verify against trusted `noble-pcc::pqc_lms::verify_hss_signature` before writing output!
    let audit = verify_hss_signature(&root_pk, &signing_msg, &hss_sig)
        .map_err(|e| SignerError::new(e.code, format!("self-verify HSS signature failed: {}", e.message)))?;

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
        let raw = read_secret_file(cache_path)?;
        if let Ok(cache) = serde_json::from_str::<StoredActiveChildCache>(&raw) {
            if cache.schema == CHILD_CACHE_SCHEMA
                && cache.root_pubkey_blake3 == ctx.root_pubkey_blake3
                && cache.height == ctx.height
                && cache.child_level0_q == target_level0_q
            {
                if let (Ok(cpk), Ok(sig0)) = (
                    LmsPublicKey::from_hex(&cache.child_pubkey_hex),
                    LmsSignature::from_hex(&cache.signed_pub_key_sig_hex),
                ) {
                    if verify_lms_signature(ctx.top_pk, &sig0, &cpk.to_bytes()).is_ok() {
                        return Ok(cache);
                    }
                }
            }
        }
    }

    let rotated = build_and_sign_child_cache(ctx, target_level0_q)?;
    let cache_json = serde_json::to_vec_pretty(&rotated)
        .map_err(|e| SignerError::new(E_SIGNER_BAD_JSON, format!("serialize rotated child cache: {e}")))?;
    atomic_write_file(cache_path, &cache_json, 0o600)?;
    Ok(rotated)
}

/// Verify a detached 2-level HSS dossier approval against `<PUB.json>` and `<DOSSIER.json>`
/// using `noble_pcc::pqc_lms::verify_hss_signature`.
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
    let root_pk = HssPublicKey::from_hex(&hss_pubkey_hex)
        .map_err(|e| SignerError::new(e.code, e.message))?;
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
