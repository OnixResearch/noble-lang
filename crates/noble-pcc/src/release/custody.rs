#![forbid(unsafe_code)]
//! Release Custody: `PinnedToolchain`, `SourceSnapshot`, and `AdmittedBaseClosure`.
//!
//! All release custody types keep their fields private and enforce fail-closed
//! construction with ZERO `..` struct wildcards and ZERO `#[allow(...)]` attributes.

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};

use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::{
    resolve_and_verify_independent_kernel_tools, resolve_and_verify_lean_toolchain,
    LeanTrustOptions, PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBINIT_SHARED_435_SHA256,
    PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
};

/// Canonical trust-model label emitted ONLY by `ReleaseReceipt::from_evidence`.
pub const RELEASE_TRUST_MODEL: &str = "lean4.35+nanoda-8MB+leanchecker-paranoid";

/// Strict 8 MiB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const RELEASE_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Exhaustive pure-kernel axiom allowlist for release PCC evidence.
pub const RELEASE_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Domain separation tag for canonical `SourceSnapshot::source_closure_blake3`.
pub const SOURCE_CLOSURE_DOMAIN: &str = "noble-pcc-release-source-closure/v1";

/// Domain separation tag for canonical `AdmittedBaseClosure::base_closure_blake3`.
pub const BASE_CLOSURE_DOMAIN: &str = "noble-pcc-release-base-closure/v1";

/// Structured fail-closed denial returned by the release custody, check, and receipt gates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseDenial {
    pub code: &'static str,
    pub message: String,
}

impl ReleaseDenial {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ReleaseDenial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for ReleaseDenial {}

impl From<ReleaseDenial> for PccElfError {
    fn from(denial: ReleaseDenial) -> Self {
        PccElfError::new(denial.code, denial.message)
    }
}

/// Classification of a toolchain invocation: ONLY `PinnedRelease(PinnedToolchain)` can enter
/// `release::check::evaluate_release_gate`. Any `--allow-unpinned-*` flag or custom SHA override
/// produces `DevUnpinned`, NEVER `PinnedToolchain`.
#[derive(Clone, Debug)]
pub enum CustodyMode {
    PinnedRelease(PinnedToolchain),
    DevUnpinned {
        reason: String,
        lean_bin: PathBuf,
        lean_binary_sha256: String,
    },
}

/// Cryptographically pinned Lean 4.35 + `libleanshared` + `leanexport` + `nanoda_bin` (8 MiB) +
/// `leanchecker-paranoid --fresh` release toolchain.
///
/// Private fields prevent forging a release toolchain without passing `PinnedToolchain::verify`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedToolchain {
    lean_bin: PathBuf,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    libinit_shared_sha256: String,
    leanexport_bin: PathBuf,
    leanexport_sha256: String,
    nanoda_bin: PathBuf,
    nanoda_sha256: String,
    nanoda_stack_bytes: u64,
    leanchecker_paranoid_bin: PathBuf,
    leanchecker_paranoid_sha256: String,
}

impl PinnedToolchain {
    /// Rejects any `--allow-unpinned-*` flag or custom SHA override; returns `Some(reason)` if
    /// `trust` is NOT eligible for release custody. Exhaustively destructures `LeanTrustOptions`
    /// with ZERO `..` wildcards.
    pub fn unpinned_reason(trust: &LeanTrustOptions) -> Option<String> {
        let LeanTrustOptions {
            ref expected_lean_sha256,
            ref expected_libleanshared_sha256,
            allow_unpinned_lean,
            allow_unpinned_semantics,
            expected_source_closure: _,
            expected_olean_blake3: _,
            require_pinned_oleans: _,
            allow_unpinned_base_cache,
        } = *trust;

        if allow_unpinned_lean {
            return Some("--allow-unpinned-lean is forbidden for release custody".to_string());
        }
        if allow_unpinned_semantics {
            return Some("--allow-unpinned-semantics is forbidden for release custody".to_string());
        }
        if allow_unpinned_base_cache {
            return Some("--allow-unpinned-base-cache is forbidden for release custody".to_string());
        }
        if expected_lean_sha256.is_some() {
            return Some("custom --expected-lean-sha256 override is forbidden for release custody".to_string());
        }
        if expected_libleanshared_sha256.is_some() {
            return Some(
                "custom --expected-libleanshared-sha256 override is forbidden for release custody"
                    .to_string(),
            );
        }
        None
    }

    /// Verify that `lean_bin` and its sibling independent kernel tools match the exact compiled-in
    /// Lean 4.35 release SHA-256 pins and `/nix/store/` anchoring, with ZERO unpinned overrides.
    pub fn verify(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<Self, ReleaseDenial> {
        if let Some(reason) = Self::unpinned_reason(trust) {
            return Err(ReleaseDenial::new("E_RELEASE_UNPINNED_TOOLCHAIN", reason));
        }

        let tc = resolve_and_verify_lean_toolchain(lean_bin, trust)
            .map_err(|e| ReleaseDenial::new("E_RELEASE_TOOLCHAIN_VERIFY_FAILED", e.to_string()))?;
        let ind = resolve_and_verify_independent_kernel_tools(&tc.lean_bin, trust)
            .map_err(|e| ReleaseDenial::new("E_RELEASE_INDEPENDENT_TOOLS_FAILED", e.to_string()))?;

        if !tc.nix_store_anchored {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                "Lean 4.35 binary is not anchored in immutable /nix/store/",
            ));
        }
        if tc.lean_binary_sha256 != PINNED_LEAN_435_BINARY_SHA256 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!(
                    "lean binary SHA-256 `{}` disagrees with compiled-in pin `{PINNED_LEAN_435_BINARY_SHA256}`",
                    tc.lean_binary_sha256
                ),
            ));
        }
        if tc.libleanshared_sha256 != PINNED_LIBLEANSHARED_435_SHA256 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!(
                    "libleanshared SHA-256 `{}` disagrees with compiled-in pin `{PINNED_LIBLEANSHARED_435_SHA256}`",
                    tc.libleanshared_sha256
                ),
            ));
        }
        if tc.libinit_shared_sha256 != PINNED_LIBINIT_SHARED_435_SHA256 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!(
                    "libInit_shared SHA-256 `{}` disagrees with compiled-in pin `{PINNED_LIBINIT_SHARED_435_SHA256}`",
                    tc.libinit_shared_sha256
                ),
            ));
        }
        if ind.leanexport_sha256 != PINNED_LEANEXPORT_435_SHA256 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!(
                    "leanexport SHA-256 `{}` disagrees with compiled-in pin `{PINNED_LEANEXPORT_435_SHA256}`",
                    ind.leanexport_sha256
                ),
            ));
        }
        if ind.nanoda_sha256 != PINNED_NANODA_435_SHA256 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!(
                    "nanoda_bin SHA-256 `{}` disagrees with compiled-in pin `{PINNED_NANODA_435_SHA256}`",
                    ind.nanoda_sha256
                ),
            ));
        }
        if ind.leanchecker_paranoid_sha256 != PINNED_LEANCHECKER_PARANOID_435_SHA256 {
            return Err(ReleaseDenial::new(
                "E_RELEASE_UNPINNED_TOOLCHAIN",
                format!(
                    "leanchecker-paranoid SHA-256 `{}` disagrees with compiled-in pin `{PINNED_LEANCHECKER_PARANOID_435_SHA256}`",
                    ind.leanchecker_paranoid_sha256
                ),
            ));
        }

        Ok(Self {
            lean_bin: tc.lean_bin,
            lean_binary_sha256: tc.lean_binary_sha256,
            libleanshared_sha256: tc.libleanshared_sha256,
            libinit_shared_sha256: tc.libinit_shared_sha256,
            leanexport_bin: ind.leanexport_bin,
            leanexport_sha256: ind.leanexport_sha256,
            nanoda_bin: ind.nanoda_bin,
            nanoda_sha256: ind.nanoda_sha256,
            nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
            leanchecker_paranoid_bin: ind.leanchecker_paranoid_bin,
            leanchecker_paranoid_sha256: ind.leanchecker_paranoid_sha256,
        })
    }

    /// Classify a toolchain invocation into either `CustodyMode::PinnedRelease(PinnedToolchain)`
    /// or `CustodyMode::DevUnpinned` (for `--allow-unpinned-*` / custom SHA overrides).
    pub fn classify(lean_bin: &Path, trust: &LeanTrustOptions) -> Result<CustodyMode, ReleaseDenial> {
        if let Some(reason) = Self::unpinned_reason(trust) {
            let tc = resolve_and_verify_lean_toolchain(lean_bin, trust).map_err(|e| {
                ReleaseDenial::new("E_RELEASE_TOOLCHAIN_VERIFY_FAILED", e.to_string())
            })?;
            return Ok(CustodyMode::DevUnpinned {
                reason,
                lean_bin: tc.lean_bin,
                lean_binary_sha256: tc.lean_binary_sha256,
            });
        }
        Ok(CustodyMode::PinnedRelease(Self::verify(lean_bin, trust)?))
    }

    #[cfg(test)]
    pub(crate) fn pinned_for_test() -> Self {
        Self {
            lean_bin: PathBuf::from(
                "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean",
            ),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.to_string(),
            libinit_shared_sha256: PINNED_LIBINIT_SHARED_435_SHA256.to_string(),
            leanexport_bin: PathBuf::from(
                "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/leanexport",
            ),
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            nanoda_bin: PathBuf::from(
                "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/nanoda_bin",
            ),
            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            nanoda_stack_bytes: RELEASE_NANODA_STACK_BYTES,
            leanchecker_paranoid_bin: PathBuf::from(
                "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/leanchecker-paranoid",
            ),
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
        }
    }

    pub fn lean_bin(&self) -> &Path {
        &self.lean_bin
    }

    pub fn lean_binary_sha256(&self) -> &str {
        &self.lean_binary_sha256
    }

    pub fn libleanshared_sha256(&self) -> &str {
        &self.libleanshared_sha256
    }

    pub fn libinit_shared_sha256(&self) -> &str {
        &self.libinit_shared_sha256
    }

    pub fn leanexport_bin(&self) -> &Path {
        &self.leanexport_bin
    }

    pub fn leanexport_sha256(&self) -> &str {
        &self.leanexport_sha256
    }

    pub fn nanoda_bin(&self) -> &Path {
        &self.nanoda_bin
    }

    pub fn nanoda_sha256(&self) -> &str {
        &self.nanoda_sha256
    }

    pub fn nanoda_stack_bytes(&self) -> u64 {
        self.nanoda_stack_bytes
    }

    pub fn leanchecker_paranoid_bin(&self) -> &Path {
        &self.leanchecker_paranoid_bin
    }

    pub fn leanchecker_paranoid_sha256(&self) -> &str {
        &self.leanchecker_paranoid_sha256
    }
}

fn validate_safe_filename(name: &str) -> Result<(), ReleaseDenial> {
    if name.is_empty()
        || name.contains('/')
        || name.contains('\\')
        || name.contains("..")
        || name.starts_with('.')
    {
        return Err(ReleaseDenial::new(
            "E_RELEASE_INVALID_MODULE_NAME",
            format!("unsafe module/file name `{name}`"),
        ));
    }
    Ok(())
}

fn blake3_domain_bytes(domain: &str, payload: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    h.update(payload);
    *h.finalize().as_bytes()
}

fn ensure_private_dir_writable(dir: &Path) -> Result<(), ReleaseDenial> {
    if dir.exists() {
        if !dir.is_dir() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STAGING_NOT_EMPTY",
                format!("staging target `{}` exists and is not a directory", dir.display()),
            ));
        }
        #[cfg(unix)]
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed setting 0o700 on `{}`: {e}", dir.display()),
            )
        })?;
        let mut entries = fs::read_dir(dir).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed reading staging dir `{}`: {e}", dir.display()),
            )
        })?;
        if entries.next().is_some() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STAGING_NOT_EMPTY",
                format!(
                    "refusing non-empty staging directory `{}`: release custody requires a fresh empty directory",
                    dir.display()
                ),
            ));
        }
        return Ok(());
    }
    let mut b = fs::DirBuilder::new();
    b.recursive(true);
    #[cfg(unix)]
    b.mode(0o700);
    b.create(dir).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed creating private dir `{}`: {e}", dir.display()),
        )
    })
}

fn lock_private_dir_ro(dir: &Path) -> Result<(), ReleaseDenial> {
    #[cfg(unix)]
    fs::set_permissions(dir, fs::Permissions::from_mode(0o500)).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed locking private dir `{}` to 0o500: {e}", dir.display()),
        )
    })?;
    #[cfg(not(unix))]
    let _ = dir;
    Ok(())
}

fn write_readonly_file(path: &Path, bytes: &[u8]) -> Result<(), ReleaseDenial> {
    if path.exists() {
        #[cfg(unix)]
        let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o600));
    }
    fs::write(path, bytes).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed writing `{}`: {e}", path.display()),
        )
    })?;
    #[cfg(unix)]
    fs::set_permissions(path, fs::Permissions::from_mode(0o400)).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed locking `{}` to 0o400: {e}", path.display()),
        )
    })?;
    Ok(())
}

/// Immutable, TOCTOU-free snapshot of transitive Lean source files materialized into a private
/// `0o500` directory with `0o400` files, bound by canonical `source_closure_blake3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceSnapshot {
    snapshot_dir: PathBuf,
    file_digests: BTreeMap<String, ([u8; 32], usize)>,
    source_closure_blake3: [u8; 32],
}

impl SourceSnapshot {
    /// Materialize in-memory `(filename, bytes)` entries into a private `0o500` directory with
    /// `0o400` files and compute canonical `source_closure_blake3`.
    pub fn materialize_from_bytes(
        snapshot_dir: &Path,
        files: &[(&str, &[u8])],
    ) -> Result<Self, ReleaseDenial> {
        if files.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EMPTY_SOURCE_SNAPSHOT",
                "SourceSnapshot requires at least one Lean source file",
            ));
        }
        ensure_private_dir_writable(snapshot_dir)?;

        let mut file_digests: BTreeMap<String, ([u8; 32], usize)> = BTreeMap::new();
        for &(name, bytes) in files {
            validate_safe_filename(name)?;
            if file_digests.contains_key(name) {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_DUPLICATE_SOURCE_FILE",
                    format!("duplicate file `{name}` in SourceSnapshot"),
                ));
            }
            let digest = *blake3::hash(bytes).as_bytes();
            let dst = snapshot_dir.join(name);
            write_readonly_file(&dst, bytes)?;
            file_digests.insert(name.to_string(), (digest, bytes.len()));
        }
        lock_private_dir_ro(snapshot_dir)?;

        let mut closure_buf = Vec::new();
        for (name, (digest, len)) in &file_digests {
            closure_buf.extend_from_slice(name.as_bytes());
            closure_buf.push(0);
            closure_buf.extend_from_slice(&(*len as u64).to_le_bytes());
            closure_buf.extend_from_slice(digest);
        }
        let source_closure_blake3 = blake3_domain_bytes(SOURCE_CLOSURE_DOMAIN, &closure_buf);

        Ok(Self {
            snapshot_dir: snapshot_dir.to_path_buf(),
            file_digests,
            source_closure_blake3,
        })
    }

    /// Read each relative file in `rel_files` ONCE from `source_dir` into memory, hash it, and
    /// materialize into private `0o500` `snapshot_dir` (`0o400` files).
    pub fn from_disk_files(
        snapshot_dir: &Path,
        source_dir: &Path,
        rel_files: &[&str],
    ) -> Result<Self, ReleaseDenial> {
        let mut owned: Vec<(String, Vec<u8>)> = Vec::with_capacity(rel_files.len());
        for &name in rel_files {
            validate_safe_filename(name)?;
            let src_path = source_dir.join(name);
            let bytes = fs::read(&src_path).map_err(|e| {
                ReleaseDenial::new(
                    "E_RELEASE_SOURCE_MISSING",
                    format!("failed reading Lean source `{}`: {e}", src_path.display()),
                )
            })?;
            owned.push((name.to_string(), bytes));
        }
        let borrowed: Vec<(&str, &[u8])> = owned
            .iter()
            .map(|(n, b)| (n.as_str(), b.as_slice()))
            .collect();
        Self::materialize_from_bytes(snapshot_dir, &borrowed)
    }

    pub fn snapshot_dir(&self) -> &Path {
        &self.snapshot_dir
    }

    pub fn source_closure_blake3(&self) -> &[u8; 32] {
        &self.source_closure_blake3
    }

    pub fn source_closure_blake3_hex(&self) -> String {
        blake3::Hash::from_bytes(self.source_closure_blake3)
            .to_hex()
            .to_string()
    }

    pub fn file_digests(&self) -> &BTreeMap<String, ([u8; 32], usize)> {
        &self.file_digests
    }
}

/// Private `0o500` `staged_base/` directory containing ONLY privately compiled or
/// pin-authenticated `.olean` modules (`0o400` files).
///
/// Raw caller cache directories NEVER enter `LEAN_PATH`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedBaseClosure {
    staged_base_dir: PathBuf,
    module_digests: BTreeMap<String, [u8; 32]>,
    base_closure_blake3: [u8; 32],
    source_closure_blake3: [u8; 32],
}

impl AdmittedBaseClosure {
    fn compute_base_closure(
        source_closure_blake3: &[u8; 32],
        module_digests: &BTreeMap<String, [u8; 32]>,
    ) -> [u8; 32] {
        let mut buf = Vec::new();
        buf.extend_from_slice(source_closure_blake3);
        for (module, digest) in module_digests {
            buf.extend_from_slice(module.as_bytes());
            buf.push(0);
            buf.extend_from_slice(digest);
        }
        blake3_domain_bytes(BASE_CLOSURE_DOMAIN, &buf)
    }

    /// Stage privately compiled `(module_name, olean_bytes)` entries into private `0o500`
    /// `staged_base_dir` (`0o400` files).
    pub fn stage_compiled_modules(
        staged_base_dir: &Path,
        source_snapshot: &SourceSnapshot,
        compiled_modules: &[(&str, &[u8])],
    ) -> Result<Self, ReleaseDenial> {
        if compiled_modules.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EMPTY_BASE_CLOSURE",
                "AdmittedBaseClosure requires at least one compiled .olean module",
            ));
        }
        ensure_private_dir_writable(staged_base_dir)?;

        let mut module_digests: BTreeMap<String, [u8; 32]> = BTreeMap::new();
        for &(module_name, bytes) in compiled_modules {
            validate_safe_filename(module_name)?;
            if module_digests.contains_key(module_name) {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_DUPLICATE_BASE_MODULE",
                    format!("duplicate base module `{module_name}`"),
                ));
            }
            let digest = *blake3::hash(bytes).as_bytes();
            let dst = staged_base_dir.join(format!("{module_name}.olean"));
            write_readonly_file(&dst, bytes)?;
            module_digests.insert(module_name.to_string(), digest);
        }
        lock_private_dir_ro(staged_base_dir)?;

        let source_closure_blake3 = *source_snapshot.source_closure_blake3();
        let base_closure_blake3 =
            Self::compute_base_closure(&source_closure_blake3, &module_digests);

        Ok(Self {
            staged_base_dir: staged_base_dir.to_path_buf(),
            module_digests,
            base_closure_blake3,
            source_closure_blake3,
        })
    }

    /// Read required `.olean` modules from `cache_dir`, verify EVERY module against an explicit
    /// 64-hex BLAKE3 pin in `expected_pins` (failing closed with `E_RELEASE_BASE_UNAUTHENTICATED`
    /// if unpinned or `E_RELEASE_BASE_TAMPERED` on any byte mismatch), and stage ONLY the verified
    /// bytes into private `0o500` `staged_base_dir` (`0o400` files).
    ///
    /// `cache_dir` is NEVER stored in `AdmittedBaseClosure` and NEVER enters `LEAN_PATH`.
    pub fn stage_authenticated_cache(
        staged_base_dir: &Path,
        source_snapshot: &SourceSnapshot,
        cache_dir: &Path,
        expected_pins: &BTreeMap<String, String>,
        required_modules: &[&str],
    ) -> Result<Self, ReleaseDenial> {
        if required_modules.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EMPTY_BASE_CLOSURE",
                "AdmittedBaseClosure requires at least one required module",
            ));
        }

        let mut verified_owned: Vec<(String, Vec<u8>)> = Vec::with_capacity(required_modules.len());
        for &module_name in required_modules {
            validate_safe_filename(module_name)?;
            let expected_pin = expected_pins.get(module_name).ok_or_else(|| {
                ReleaseDenial::new(
                    "E_RELEASE_BASE_UNAUTHENTICATED",
                    format!(
                        "refusing unauthenticated cached `{module_name}.olean` without an explicit BLAKE3 pin"
                    ),
                )
            })?;
            let candidate = cache_dir.join(format!("{module_name}.olean"));
            let cached_bytes = fs::read(&candidate).map_err(|e| {
                ReleaseDenial::new(
                    "E_RELEASE_BASE_UNAUTHENTICATED",
                    format!("failed reading cached `{}`: {e}", candidate.display()),
                )
            })?;
            let actual_hex = blake3::hash(&cached_bytes).to_hex().to_string();
            if !actual_hex.eq_ignore_ascii_case(expected_pin.trim()) {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "cached `{module_name}.olean` BLAKE3 `{actual_hex}` disagrees with expected pin `{}`",
                        expected_pin.trim()
                    ),
                ));
            }
            verified_owned.push((module_name.to_string(), cached_bytes));
        }

        let borrowed: Vec<(&str, &[u8])> = verified_owned
            .iter()
            .map(|(n, b)| (n.as_str(), b.as_slice()))
            .collect();
        Self::stage_compiled_modules(staged_base_dir, source_snapshot, &borrowed)
    }

    /// Strict `LEAN_PATH` entries: returns ONLY `[fresh_out_dir, staged_base]`.
    /// Raw cache directories NEVER enter `LEAN_PATH`.
    pub fn lean_path_entries(&self, fresh_out_dir: &Path) -> Vec<PathBuf> {
        vec![fresh_out_dir.to_path_buf(), self.staged_base_dir.clone()]
    }

    pub fn staged_base_dir(&self) -> &Path {
        &self.staged_base_dir
    }

    pub fn base_closure_blake3(&self) -> &[u8; 32] {
        &self.base_closure_blake3
    }

    pub fn source_closure_blake3(&self) -> &[u8; 32] {
        &self.source_closure_blake3
    }

    pub fn module_digests(&self) -> &BTreeMap<String, [u8; 32]> {
        &self.module_digests
    }
}
