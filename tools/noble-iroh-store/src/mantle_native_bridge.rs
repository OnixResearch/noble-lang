#![forbid(unsafe_code)]
//! Thin, fail-closed host CLI bridge to native `mantle` (`eval`, `adopt`, `test-cached`, `sbom`).
//!
//! Strictly outside Noble's Trusted Computing Base (`noble-pcc`, `noble-pcc-core`,
//! `noble-witness-check`, `noble-ssa`). Resolves `mantle` strictly via `NOBLE_MANTLE_BIN` or
//! `PATH` (ZERO hardcoded host or store paths), invokes `mantle` under `.env_clear()` forwarding
//! only `PATH`/`HOME`/`TMPDIR`, enforces `0o700` directory hygiene and symlink/`O_NOFOLLOW`
//! rejection on every managed path, and returns sealed private-field report witnesses
//! (`compile_fail,E0451` + `E0616`).

use std::env;
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_store_core::core::{reject_duplicate_json_keys, Blake3Hex32};
use noble_store_core::fs_slot::{
    read_regular_file_nofollow, reject_parent_dir_components, reject_symlink_in_path,
    resolve_out_dir_path, verify_existing_dir_no_symlinks, ReadRegularFileError,
};
use noble_store_core::local_disk::reject_symlink_dest;
use noble_store_core::mantle_compat::{
    parse_mantle_store_entry_path, validate_mantle_package_name, MANTLE_NATIVE_STORE_PREFIX,
};
use serde::Deserialize;

/// Environment variable overriding `mantle` binary lookup before scanning `PATH`.
pub const NOBLE_MANTLE_BIN_ENV: &str = "NOBLE_MANTLE_BIN";
/// Expected schema emitted by `mantle adopt --json`.
pub const MANTLE_ADOPT_RECEIPT_SCHEMA_V1: &str = "mantle.universal-adopt-receipt.v1";

const MAX_CLI_JSON_OUTPUT_BYTES: usize = 16 * 1024 * 1024;
const MAX_SBOM_FILE_BYTES: usize = 32 * 1024 * 1024;
const MAX_TEST_NAME_BYTES: usize = 128;

/// Resolve the host `mantle` binary via `NOBLE_MANTLE_BIN` or `PATH` (zero hardcoded paths).
pub fn resolve_mantle_bin() -> Result<PathBuf, String> {
    if let Ok(explicit) = env::var(NOBLE_MANTLE_BIN_ENV) {
        let trimmed = explicit.trim();
        if trimmed.is_empty() {
            return Err(format!("{NOBLE_MANTLE_BIN_ENV} is set but empty"));
        }
        let candidate = PathBuf::from(trimmed);
        validate_mantle_bin_path(&candidate)?;
        return Ok(candidate);
    }
    let path_var = env::var_os("PATH").ok_or_else(|| {
        format!("mantle binary not found: PATH is unset and {NOBLE_MANTLE_BIN_ENV} is not set")
    })?;
    for dir in env::split_paths(&path_var) {
        let candidate = dir.join("mantle");
        if validate_mantle_bin_path(&candidate).is_ok() {
            return Ok(candidate);
        }
    }
    Err(format!(
        "executable mantle binary not found in PATH (set {NOBLE_MANTLE_BIN_ENV} or add mantle to PATH)"
    ))
}

fn validate_mantle_bin_path(mantle_bin: &Path) -> Result<(), String> {
    if mantle_bin.as_os_str().is_empty() {
        return Err("mantle_bin path is empty".to_string());
    }
    reject_parent_dir_components(mantle_bin).map_err(|err| err.to_string())?;
    let meta = fs::metadata(mantle_bin)
        .map_err(|err| format!("stat mantle_bin `{}`: {err}", mantle_bin.display()))?;
    if !meta.is_file() {
        return Err(format!(
            "mantle_bin `{}` is not a regular executable file",
            mantle_bin.display()
        ));
    }
    #[cfg(unix)]
    {
        if meta.permissions().mode() & 0o111 == 0 {
            return Err(format!(
                "mantle_bin `{}` lacks executable permission bits",
                mantle_bin.display()
            ));
        }
    }
    Ok(())
}

fn ensure_dir_owner_only_mode(meta: &fs::Metadata, path: &Path) -> Result<(), String> {
    #[cfg(unix)]
    {
        let mode = meta.permissions().mode() & 0o777;
        if mode & 0o077 != 0 {
            return Err(format!(
                "directory `{}` has insecure permissions 0o{:o} (require 0o700 owner-only)",
                path.display(),
                mode
            ));
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (meta, path);
    }
    Ok(())
}

fn ensure_private_0700_dir(dir: &Path) -> Result<PathBuf, String> {
    let resolved = resolve_out_dir_path(dir).map_err(|err| err.to_string())?;
    reject_symlink_in_path(&resolved, true).map_err(|err| err.to_string())?;
    match fs::symlink_metadata(&resolved) {
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.is_dir() {
                return Err(format!(
                    "directory `{}` must be a regular non-symlink directory",
                    resolved.display()
                ));
            }
            ensure_dir_owner_only_mode(&meta, &resolved)?;
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            let mut builder = fs::DirBuilder::new();
            builder.recursive(true);
            #[cfg(unix)]
            builder.mode(0o700);
            builder
                .create(&resolved)
                .map_err(|e| format!("create dir `{}`: {e}", resolved.display()))?;
            #[cfg(unix)]
            fs::set_permissions(&resolved, fs::Permissions::from_mode(0o700))
                .map_err(|e| format!("chmod 0700 `{}`: {e}", resolved.display()))?;
            let created_meta = fs::symlink_metadata(&resolved)
                .map_err(|e| format!("stat created dir `{}`: {e}", resolved.display()))?;
            if created_meta.file_type().is_symlink() || !created_meta.is_dir() {
                return Err(format!(
                    "created directory `{}` must be a regular non-symlink directory",
                    resolved.display()
                ));
            }
            ensure_dir_owner_only_mode(&created_meta, &resolved)?;
        }
        Err(err) => {
            return Err(format!("stat dir `{}`: {err}", resolved.display()));
        }
    }
    verify_existing_dir_no_symlinks(&resolved).map_err(|err| err.to_string())?;
    Ok(resolved)
}

fn ensure_regular_non_symlink_file(path: &Path, label: &str) -> Result<PathBuf, String> {
    let resolved = resolve_out_dir_path(path).map_err(|err| err.to_string())?;
    reject_symlink_in_path(&resolved, false).map_err(|err| err.to_string())?;
    let meta = fs::symlink_metadata(&resolved)
        .map_err(|err| format!("stat {label} `{}`: {err}", resolved.display()))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!(
            "{label} `{}` must be a regular non-symlink file",
            resolved.display()
        ));
    }
    Ok(resolved)
}

fn run_mantle_json_command(mantle_bin: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    validate_mantle_bin_path(mantle_bin)?;
    let mut cmd = Command::new(mantle_bin);
    cmd.env_clear();
    for key in ["PATH", "HOME", "TMPDIR"] {
        if let Some(val) = env::var_os(key) {
            cmd.env(key, val);
        }
    }
    let output = cmd
        .args(args)
        .output()
        .map_err(|err| format!("spawn `{}`: {err}", mantle_bin.display()))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(format!(
            "mantle {:?} failed with status {}: stderr=`{}` stdout=`{}`",
            args.first().copied().unwrap_or(""),
            output.status,
            stderr.trim(),
            stdout.trim()
        ));
    }
    if output.stdout.len() > MAX_CLI_JSON_OUTPUT_BYTES {
        return Err(format!(
            "mantle JSON stdout {} bytes exceeds limit {MAX_CLI_JSON_OUTPUT_BYTES}",
            output.stdout.len()
        ));
    }
    reject_duplicate_json_keys(&output.stdout)
        .map_err(|err| format!("mantle JSON duplicate key check failed: {err}"))?;
    Ok(output.stdout)
}

/// Evaluate a Nickel manifest (`mantle.ncl` / `mantle.repo.v1`) in-process via `mantle eval`
/// and return the parsed canonical JSON value (zero `nickel` or `nix` subprocesses).
pub fn eval_mantle_manifest_json(
    mantle_bin: &Path,
    manifest_path: &Path,
) -> Result<serde_json::Value, String> {
    let resolved_manifest = ensure_regular_non_symlink_file(manifest_path, "manifest_path")?;
    let manifest_str = resolved_manifest
        .to_str()
        .ok_or_else(|| "manifest_path is not valid UTF-8".to_string())?;
    let stdout = run_mantle_json_command(mantle_bin, &["eval", manifest_str])?;
    serde_json::from_slice(&stdout).map_err(|err| format!("parse mantle eval JSON: {err}"))
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawAdoptArtifact {
    rel_path: String,
    arch: String,
    relocated: bool,
    provenance_stamped: bool,
    #[serde(default)]
    interp: Option<String>,
    #[serde(default)]
    runpath: Option<String>,
    final_blake3_hex: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawAdoptReceipt {
    schema: String,
    source_kind: String,
    package_name: String,
    dest_store: String,
    store_entry_path: String,
    content_blake3_hex: String,
    sealed_blake3_hex: String,
    elf_files_verified: u64,
    elf_files_relocated: u64,
    elf_executables_stamped: u64,
    non_elf_files: u64,
    nix_store_elf_refs_remaining: u64,
    patchelf_invocations: u64,
    readelf_invocations: u64,
    origin_relocatable: bool,
    artifacts: Vec<RawAdoptArtifact>,
}

/// Sealed report witness returned by [`adopt_artifact_into_mantle_store`] proving pure-Rust
/// `$ORIGIN` relocation + `MANTLEPROV01` adoption with zero remaining foreign store ELF refs.
///
/// SECURITY BOUNDARY: Strictly an adoption/relocation report witness — NEVER grants Noble
/// execution admission (`NpkgV3Admitted` required for RX sealing).
///
/// ```compile_fail,E0451
/// use std::path::PathBuf;
/// use noble_iroh_store::core::Blake3Hex32;
/// use noble_iroh_store::mantle_native_bridge::MantleAdoptedArtifactReport;
/// let _forged = MantleAdoptedArtifactReport {
///     schema: String::from("mantle.universal-adopt-receipt.v1"),
///     source_kind: String::from("elf-binary"),
///     package_name: String::from("forged"),
///     dest_store: PathBuf::from("/mantle/store"),
///     store_entry_path: PathBuf::from("/mantle/store/00000000000000000000000000000000-forged"),
///     content_blake3: Blake3Hex32::from_bytes([0u8; 32]),
///     sealed_blake3: Blake3Hex32::from_bytes([0u8; 32]),
///     elf_files_verified: 1,
///     elf_files_relocated: 1,
///     elf_executables_stamped: 1,
///     non_elf_files: 0,
///     nix_store_elf_refs_remaining: 0,
///     patchelf_invocations: 0,
///     readelf_invocations: 0,
///     origin_relocatable: true,
/// };
/// ```
///
/// ```compile_fail,E0616
/// use noble_iroh_store::mantle_native_bridge::MantleAdoptedArtifactReport;
/// fn leak(r: MantleAdoptedArtifactReport) -> bool {
///     r.origin_relocatable
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleAdoptedArtifactReport {
    schema: String,
    source_kind: String,
    package_name: String,
    dest_store: PathBuf,
    store_entry_path: PathBuf,
    content_blake3: Blake3Hex32,
    sealed_blake3: Blake3Hex32,
    elf_files_verified: u64,
    elf_files_relocated: u64,
    elf_executables_stamped: u64,
    non_elf_files: u64,
    nix_store_elf_refs_remaining: u64,
    patchelf_invocations: u64,
    readelf_invocations: u64,
    origin_relocatable: bool,
}

impl MantleAdoptedArtifactReport {
    /// Verified schema tag (`"mantle.universal-adopt-receipt.v1"`).
    #[must_use]
    pub fn schema(&self) -> &str {
        &self.schema
    }

    /// Adopted source artifact kind (`elf-binary`, `cargo-target-binary`, etc.).
    #[must_use]
    pub fn source_kind(&self) -> &str {
        &self.source_kind
    }

    /// Validated package name component.
    #[must_use]
    pub fn package_name(&self) -> &str {
        &self.package_name
    }

    /// Destination Mantle store directory.
    #[must_use]
    pub fn dest_store(&self) -> &Path {
        &self.dest_store
    }

    /// Verified content-addressed `<dest_store>/<blake3-32>-<name>` output directory.
    #[must_use]
    pub fn store_entry_path(&self) -> &Path {
        &self.store_entry_path
    }

    /// Pre-stamp content BLAKE3 digest.
    #[must_use]
    pub const fn content_blake3(&self) -> &Blake3Hex32 {
        &self.content_blake3
    }

    /// Post-stamp sealed BLAKE3 digest.
    #[must_use]
    pub const fn sealed_blake3(&self) -> &Blake3Hex32 {
        &self.sealed_blake3
    }

    /// Count of verified ELF64 files in the adopted entry.
    #[must_use]
    pub const fn elf_files_verified(&self) -> u64 {
        self.elf_files_verified
    }

    /// Count of relocated ELF64 files in the adopted entry.
    #[must_use]
    pub const fn elf_files_relocated(&self) -> u64 {
        self.elf_files_relocated
    }

    /// Count of `MANTLEPROV01`-stamped executable ELF64 files.
    #[must_use]
    pub const fn elf_executables_stamped(&self) -> u64 {
        self.elf_executables_stamped
    }

    /// Count of non-ELF files carried in the adopted entry.
    #[must_use]
    pub const fn non_elf_files(&self) -> u64 {
        self.non_elf_files
    }

    /// Remaining foreign store ELF references (always verified `0`).
    #[must_use]
    pub const fn nix_store_elf_refs_remaining(&self) -> u64 {
        self.nix_store_elf_refs_remaining
    }

    /// `patchelf` subprocesses invoked (always verified `0`).
    #[must_use]
    pub const fn patchelf_invocations(&self) -> u64 {
        self.patchelf_invocations
    }

    /// `readelf` subprocesses invoked (always verified `0`).
    #[must_use]
    pub const fn readelf_invocations(&self) -> u64 {
        self.readelf_invocations
    }

    /// Whether every ELF64 binary in the adopted entry is `$ORIGIN`-relocatable (always `true`).
    #[must_use]
    pub const fn origin_relocatable(&self) -> bool {
        self.origin_relocatable
    }
}

/// Adopt an existing ELF64 binary or artifact tree into `dest_store` via live `mantle adopt`
/// (pure-Rust `$ORIGIN` relocation + `MANTLEPROV01` provenance stamping), returning a sealed
/// [`MantleAdoptedArtifactReport`].
pub fn adopt_artifact_into_mantle_store(
    mantle_bin: &Path,
    source: &Path,
    dest_store: &Path,
    name: &str,
) -> Result<MantleAdoptedArtifactReport, String> {
    validate_mantle_package_name(name).map_err(|err| err.to_string())?;
    let resolved_source = resolve_out_dir_path(source).map_err(|err| err.to_string())?;
    reject_symlink_in_path(&resolved_source, false).map_err(|err| err.to_string())?;
    let source_meta = fs::symlink_metadata(&resolved_source)
        .map_err(|err| format!("stat adopt source `{}`: {err}", resolved_source.display()))?;
    if source_meta.file_type().is_symlink() || (!source_meta.is_file() && !source_meta.is_dir()) {
        return Err(format!(
            "adopt source `{}` must be a regular non-symlink file or directory",
            resolved_source.display()
        ));
    }

    let resolved_dest = ensure_private_0700_dir(dest_store)?;
    let forbidden_store = format!("/{}/store", "nix");
    if resolved_dest == Path::new(&forbidden_store) || resolved_dest.starts_with(&forbidden_store) {
        return Err("dest_store must never target foreign legacy store".to_string());
    }

    let dest_str = resolved_dest
        .to_str()
        .ok_or_else(|| "dest_store is not valid UTF-8".to_string())?;
    let source_str = resolved_source
        .to_str()
        .ok_or_else(|| "source path is not valid UTF-8".to_string())?;
    let stdout = run_mantle_json_command(
        mantle_bin,
        &[
            "adopt",
            "--dest-store",
            dest_str,
            "--name",
            name,
            "--json",
            source_str,
        ],
    )?;

    let raw: RawAdoptReceipt =
        serde_json::from_slice(&stdout).map_err(|err| format!("parse mantle adopt JSON: {err}"))?;
    let RawAdoptReceipt {
        schema,
        source_kind,
        package_name,
        dest_store: reported_dest,
        store_entry_path: reported_entry,
        content_blake3_hex,
        sealed_blake3_hex,
        elf_files_verified,
        elf_files_relocated,
        elf_executables_stamped,
        non_elf_files,
        nix_store_elf_refs_remaining,
        patchelf_invocations,
        readelf_invocations,
        origin_relocatable,
        artifacts,
    } = raw;

    if schema != MANTLE_ADOPT_RECEIPT_SCHEMA_V1 {
        return Err(format!(
            "unexpected mantle adopt schema `{schema}` (expected `{MANTLE_ADOPT_RECEIPT_SCHEMA_V1}`)"
        ));
    }
    if package_name != name {
        return Err(format!(
            "mantle adopt package_name `{package_name}` != requested `{name}`"
        ));
    }
    if nix_store_elf_refs_remaining != 0 {
        return Err(format!(
            "mantle adopt left {nix_store_elf_refs_remaining} foreign store ELF refs"
        ));
    }
    if patchelf_invocations != 0 || readelf_invocations != 0 {
        return Err(format!(
            "mantle adopt reported forbidden tool invocations (patchelf={patchelf_invocations}, readelf={readelf_invocations})"
        ));
    }
    if !origin_relocatable {
        return Err("mantle adopt reported origin_relocatable=false".to_string());
    }

    let foreign_prefix = format!("/{}/store/", "nix");
    for art in &artifacts {
        let RawAdoptArtifact {
            rel_path,
            arch,
            relocated,
            provenance_stamped,
            interp,
            runpath,
            final_blake3_hex,
        } = art;
        if rel_path.is_empty() || arch.is_empty() {
            return Err("mantle adopt artifact entry has empty rel_path or arch".to_string());
        }
        if let Some(interp_s) = interp {
            if interp_s.contains(&foreign_prefix) {
                return Err(format!(
                    "adopted artifact `{rel_path}` interp `{interp_s}` retains foreign store reference"
                ));
            }
        }
        if let Some(runpath_s) = runpath {
            if runpath_s.contains(&foreign_prefix) {
                return Err(format!(
                    "adopted artifact `{rel_path}` runpath `{runpath_s}` retains foreign store reference"
                ));
            }
        }
        let _ = (*relocated, *provenance_stamped);
        let _ = Blake3Hex32::parse_hex(final_blake3_hex)
            .map_err(|err| format!("invalid artifact final_blake3_hex: {err}"))?;
    }

    let content_blake3 = Blake3Hex32::parse_hex(&content_blake3_hex)
        .map_err(|err| format!("invalid content_blake3_hex: {err}"))?;
    let sealed_blake3 = Blake3Hex32::parse_hex(&sealed_blake3_hex)
        .map_err(|err| format!("invalid sealed_blake3_hex: {err}"))?;

    let parsed_reported_dest = resolve_out_dir_path(Path::new(&reported_dest))
        .map_err(|err| format!("invalid reported dest_store `{reported_dest}`: {err}"))?;
    if parsed_reported_dest != resolved_dest {
        return Err(format!(
            "mantle adopt reported dest_store `{}` != requested `{}`",
            parsed_reported_dest.display(),
            resolved_dest.display()
        ));
    }

    let entry_path = resolve_out_dir_path(Path::new(&reported_entry))
        .map_err(|err| format!("invalid store_entry_path `{reported_entry}`: {err}"))?;
    if entry_path.parent() != Some(resolved_dest.as_path()) {
        return Err(format!(
            "adopted store_entry_path `{}` is not a direct child of dest_store `{}`",
            entry_path.display(),
            resolved_dest.display()
        ));
    }
    let entry_basename = entry_path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| "adopted store_entry_path missing UTF-8 basename".to_string())?;
    let parsed_entry =
        parse_mantle_store_entry_path(&format!("{MANTLE_NATIVE_STORE_PREFIX}{entry_basename}"))
            .map_err(|err| format!("adopted entry basename `{entry_basename}` invalid: {err}"))?;
    if parsed_entry.hash_tag() != &content_blake3_hex[..32] || parsed_entry.package_name() != name {
        return Err(format!(
            "adopted entry basename `{entry_basename}` disagrees with `{}-{name}`",
            &content_blake3_hex[..32]
        ));
    }
    verify_existing_dir_no_symlinks(&entry_path).map_err(|err| err.to_string())?;

    Ok(MantleAdoptedArtifactReport {
        schema,
        source_kind,
        package_name,
        dest_store: resolved_dest,
        store_entry_path: entry_path,
        content_blake3,
        sealed_blake3,
        elf_files_verified,
        elf_files_relocated,
        elf_executables_stamped,
        non_elf_files,
        nix_store_elf_refs_remaining,
        patchelf_invocations,
        readelf_invocations,
        origin_relocatable,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTestCachedResultItem {
    key_digest: String,
    test_name: String,
    passed: bool,
    exit_code: i32,
    duration_ms: u64,
    stdout_tail: String,
    stderr_tail: String,
    retries_used: u32,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawTestCachedOutput {
    total: u64,
    passed: u64,
    failed: u64,
    cache_hits: u64,
    executed: u64,
    flaky_recovered: u64,
    replay_bundles: Vec<serde_json::Value>,
    elapsed_ms: u64,
    results: Vec<RawTestCachedResultItem>,
}

/// Sealed outcome witness returned by [`run_mantle_test_cached`].
///
/// ```compile_fail,E0451
/// use noble_iroh_store::mantle_native_bridge::MantleTestCachedOutcome;
/// let _forged = MantleTestCachedOutcome {
///     test_name: String::from("forged"),
///     key_digest: String::from("blake3:0000000000000000000000000000000000000000000000000000000000000000"),
///     total: 1,
///     passed: 1,
///     failed: 0,
///     cache_hits: 1,
///     executed: 0,
///     elapsed_ms: 0,
///     exit_code: 0,
/// };
/// ```
///
/// ```compile_fail,E0616
/// use noble_iroh_store::mantle_native_bridge::MantleTestCachedOutcome;
/// fn leak(o: MantleTestCachedOutcome) -> u64 {
///     o.cache_hits
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleTestCachedOutcome {
    test_name: String,
    key_digest: String,
    total: u64,
    passed: u64,
    failed: u64,
    cache_hits: u64,
    executed: u64,
    elapsed_ms: u64,
    exit_code: i32,
}

impl MantleTestCachedOutcome {
    /// Logical test name passed to `mantle test-cached`.
    #[must_use]
    pub fn test_name(&self) -> &str {
        &self.test_name
    }

    /// Content-addressed `blake3:<64-hex>` cache key digest.
    #[must_use]
    pub fn key_digest(&self) -> &str {
        &self.key_digest
    }

    /// Total test invocations reported.
    #[must_use]
    pub const fn total(&self) -> u64 {
        self.total
    }

    /// Passed test invocations reported.
    #[must_use]
    pub const fn passed(&self) -> u64 {
        self.passed
    }

    /// Failed test invocations reported.
    #[must_use]
    pub const fn failed(&self) -> u64 {
        self.failed
    }

    /// CAS cache hit count (`1` on a cached replay).
    #[must_use]
    pub const fn cache_hits(&self) -> u64 {
        self.cache_hits
    }

    /// Freshly executed test count (`1` on a cache miss, `0` on a cache hit).
    #[must_use]
    pub const fn executed(&self) -> u64 {
        self.executed
    }

    /// Wall-clock duration reported by `mantle test-cached` in milliseconds.
    #[must_use]
    pub const fn elapsed_ms(&self) -> u64 {
        self.elapsed_ms
    }

    /// Process exit code of the test command.
    #[must_use]
    pub const fn exit_code(&self) -> i32 {
        self.exit_code
    }

    /// Convenience predicate returning `true` when satisfied from the CAS cache.
    #[must_use]
    pub const fn was_cache_hit(&self) -> bool {
        self.cache_hits > 0 && self.executed == 0
    }
}

/// Run a deterministic command through `mantle test-cached` backed by a `0o700` symlink-free
/// `cache_dir`, returning a sealed [`MantleTestCachedOutcome`].
pub fn run_mantle_test_cached(
    mantle_bin: &Path,
    cache_dir: &Path,
    test_name: &str,
    argv: &[&str],
) -> Result<MantleTestCachedOutcome, String> {
    if test_name.is_empty()
        || test_name.len() > MAX_TEST_NAME_BYTES
        || !test_name.as_bytes()[0].is_ascii_alphanumeric()
        || test_name.contains('/')
        || test_name.contains('\\')
        || test_name.contains("..")
        || test_name.bytes().any(|b| b == 0 || b < 0x20 || b == 0x7f)
    {
        return Err(format!(
            "invalid test_name `{test_name}` (must start with [A-Za-z0-9], exclude `/`, `\\`, `..`, and be 1..={MAX_TEST_NAME_BYTES} safe ASCII bytes)"
        ));
    }
    if argv.is_empty() {
        return Err("run_mantle_test_cached argv must be non-empty".to_string());
    }
    let resolved_cache = ensure_private_0700_dir(cache_dir)?;
    let cache_str = resolved_cache
        .to_str()
        .ok_or_else(|| "cache_dir is not valid UTF-8".to_string())?;

    let mut args: Vec<&str> = Vec::with_capacity(argv.len().saturating_add(7));
    args.extend_from_slice(&[
        "test-cached",
        "--name",
        test_name,
        "--cache-dir",
        cache_str,
        "--json",
        "--",
    ]);
    args.extend_from_slice(argv);

    let stdout = run_mantle_json_command(mantle_bin, &args)?;
    let raw: RawTestCachedOutput = serde_json::from_slice(&stdout)
        .map_err(|err| format!("parse mantle test-cached JSON: {err}"))?;
    let RawTestCachedOutput {
        total,
        passed,
        failed,
        cache_hits,
        executed,
        flaky_recovered,
        replay_bundles,
        elapsed_ms,
        results,
    } = raw;

    if results.len() != 1
        || total != 1
        || passed != 1
        || failed != 0
        || cache_hits.checked_add(executed) != Some(total)
        || flaky_recovered > total
        || !replay_bundles.is_empty()
    {
        return Err(format!(
            "mantle test-cached `{test_name}` unexpected summary \
             (results={}, total={total}, passed={passed}, failed={failed}, \
             cache_hits={cache_hits}, executed={executed}, \
             flaky_recovered={flaky_recovered}, replay_bundles={})",
            results.len(),
            replay_bundles.len()
        ));
    }
    let first = results
        .into_iter()
        .next()
        .ok_or_else(|| "mantle test-cached JSON contained empty results array".to_string())?;
    let RawTestCachedResultItem {
        key_digest,
        test_name: reported_name,
        passed: item_passed,
        exit_code,
        duration_ms,
        stdout_tail,
        stderr_tail,
        retries_used,
    } = first;
    let _ = (
        duration_ms,
        stdout_tail.len(),
        stderr_tail.len(),
        retries_used,
    );
    if reported_name != test_name {
        return Err(format!(
            "mantle test-cached reported test_name `{reported_name}` != `{test_name}`"
        ));
    }
    let hex_part = key_digest.strip_prefix("blake3:").ok_or_else(|| {
        format!("mantle test-cached key_digest `{key_digest}` missing `blake3:` prefix")
    })?;
    let _ = Blake3Hex32::parse_hex(hex_part)
        .map_err(|err| format!("invalid test-cached key_digest: {err}"))?;
    if !item_passed || exit_code != 0 {
        return Err(format!(
            "mantle test-cached `{test_name}` failed (passed={item_passed}, exit_code={exit_code})"
        ));
    }

    Ok(MantleTestCachedOutcome {
        test_name: reported_name,
        key_digest,
        total,
        passed,
        failed,
        cache_hits,
        executed,
        elapsed_ms,
        exit_code,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSbomCliSummary {
    output: String,
    format: String,
    components: u64,
}

/// Sealed CycloneDX 1.5 SBOM generation report returned by [`generate_mantle_cyclonedx_sbom`].
///
/// ```compile_fail,E0451
/// use std::path::PathBuf;
/// use noble_iroh_store::core::Blake3Hex32;
/// use noble_iroh_store::mantle_native_bridge::MantleSbomReport;
/// let _forged = MantleSbomReport {
///     output_path: PathBuf::from("forged.cdx.json"),
///     format: String::from("cyclonedx"),
///     spec_version: String::from("1.5"),
///     component_count: 1,
///     sbom_blake3: Blake3Hex32::from_bytes([0u8; 32]),
/// };
/// ```
///
/// ```compile_fail,E0616
/// use noble_iroh_store::mantle_native_bridge::MantleSbomReport;
/// fn leak(r: MantleSbomReport) -> u64 {
///     r.component_count
/// }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MantleSbomReport {
    output_path: PathBuf,
    format: String,
    spec_version: String,
    component_count: u64,
    sbom_blake3: Blake3Hex32,
}

impl MantleSbomReport {
    /// Verified regular file path where the CycloneDX 1.5 SBOM was written.
    #[must_use]
    pub fn output_path(&self) -> &Path {
        &self.output_path
    }

    /// Reported format (`"cyclonedx"`).
    #[must_use]
    pub fn format(&self) -> &str {
        &self.format
    }

    /// Verified CycloneDX `specVersion` (`"1.5"`).
    #[must_use]
    pub fn spec_version(&self) -> &str {
        &self.spec_version
    }

    /// Verified component count matching the written CycloneDX `components` array.
    #[must_use]
    pub const fn component_count(&self) -> u64 {
        self.component_count
    }

    /// Deterministic BLAKE3 digest over the written CycloneDX JSON bytes (re-read via `O_NOFOLLOW`).
    #[must_use]
    pub const fn sbom_blake3(&self) -> &Blake3Hex32 {
        &self.sbom_blake3
    }
}

/// Generate a deterministic CycloneDX 1.5 SBOM from `cargo_lock` via `mantle sbom` inside a
/// `0o700` owner-only parent directory and re-verify the written file via `O_NOFOLLOW`, returning
/// a sealed [`MantleSbomReport`].
pub fn generate_mantle_cyclonedx_sbom(
    mantle_bin: &Path,
    cargo_lock: &Path,
    out_path: &Path,
) -> Result<MantleSbomReport, String> {
    let resolved_lock = ensure_regular_non_symlink_file(cargo_lock, "cargo_lock")?;
    let resolved_out = resolve_out_dir_path(out_path).map_err(|err| err.to_string())?;
    reject_symlink_in_path(&resolved_out, true).map_err(|err| err.to_string())?;
    reject_symlink_dest(&resolved_out).map_err(|err| err.to_string())?;
    let parent = resolved_out.parent().ok_or_else(|| {
        format!(
            "out_path `{}` has no parent directory",
            resolved_out.display()
        )
    })?;
    let _ = ensure_private_0700_dir(parent)?;

    let lock_str = resolved_lock
        .to_str()
        .ok_or_else(|| "cargo_lock path is not valid UTF-8".to_string())?;
    let out_str = resolved_out
        .to_str()
        .ok_or_else(|| "out_path is not valid UTF-8".to_string())?;
    let stdout = run_mantle_json_command(
        mantle_bin,
        &[
            "sbom",
            "--format",
            "cyclonedx",
            "--lock",
            lock_str,
            "--output",
            out_str,
            "--json",
        ],
    )?;

    let summary: RawSbomCliSummary =
        serde_json::from_slice(&stdout).map_err(|err| format!("parse mantle sbom JSON: {err}"))?;
    let RawSbomCliSummary {
        output: reported_output,
        format,
        components,
    } = summary;
    if format != "cyclonedx" {
        return Err(format!(
            "unexpected mantle sbom format `{format}` (expected `cyclonedx`)"
        ));
    }
    let parsed_reported_output = resolve_out_dir_path(Path::new(&reported_output))
        .map_err(|err| format!("invalid reported SBOM output `{reported_output}`: {err}"))?;
    if parsed_reported_output != resolved_out {
        return Err(format!(
            "mantle sbom reported output `{}` != requested `{}`",
            parsed_reported_output.display(),
            resolved_out.display()
        ));
    }

    let sbom_raw = read_regular_file_nofollow(&resolved_out, MAX_SBOM_FILE_BYTES).map_err(
        |err| match err {
            ReadRegularFileError::SymlinkAttack(msg) => format!(
                "symlink attack reading SBOM `{}` via O_NOFOLLOW: {msg}",
                resolved_out.display()
            ),
            ReadRegularFileError::Other => format!(
                "failed reading regular SBOM `{}` via O_NOFOLLOW",
                resolved_out.display()
            ),
        },
    )?;
    reject_duplicate_json_keys(&sbom_raw)
        .map_err(|err| format!("SBOM JSON duplicate keys: {err}"))?;
    let sbom_val: serde_json::Value =
        serde_json::from_slice(&sbom_raw).map_err(|err| format!("parse CycloneDX SBOM: {err}"))?;
    let bom_format = sbom_val
        .get("bomFormat")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    let spec_version = sbom_val
        .get("specVersion")
        .and_then(|v| v.as_str())
        .unwrap_or("");
    if bom_format != "CycloneDX" || spec_version != "1.5" {
        return Err(format!(
            "unexpected CycloneDX header bomFormat=`{bom_format}` specVersion=`{spec_version}`"
        ));
    }
    let arr_len = sbom_val
        .get("components")
        .and_then(|v| v.as_array())
        .map(|a| a.len() as u64)
        .ok_or_else(|| "CycloneDX SBOM missing `components` array".to_string())?;
    if arr_len != components {
        return Err(format!(
            "CycloneDX SBOM components array len {arr_len} != CLI summary {components}"
        ));
    }

    Ok(MantleSbomReport {
        output_path: resolved_out,
        format,
        spec_version: spec_version.to_string(),
        component_count: components,
        sbom_blake3: Blake3Hex32::of_bytes(&sbom_raw),
    })
}
