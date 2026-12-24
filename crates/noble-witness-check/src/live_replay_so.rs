#![forbid(unsafe_code)]
//! Live Option B independent-kernel replay engine for `verify-package-so --require-replayed`.
//!
//! For every exported `.dynsym` `STT_FUNC` symbol in an `ET_DYN` `.so`:
//! 1. Verifies pinned kernel binary SHA-256s + `/nix/store/` anchoring (`E_WITNESS_UNPINNED_KERNEL`).
//! 2. Resolves each symbol's NDJSON export strictly without `..` traversal or symlinks
//!    (`E_WITNESS_EXPORT_PATH_FORBIDDEN`) in a single memory read (zero disk TOCTOU).
//! 3. Parses & audits the `ExportDag` (strict duplicate-key-rejecting JSON, zero forbidden axioms,
//!    exact `target_theorem` AST Merkle binding to `stmt_blake3`, anti-decoy `artifact_def`
//!    reference check, exact `List UInt8` / `List (List UInt8)` byte decoding bound to the real
//!    `.so` `PF_X` bytes `actual_slice_b3`, and full StoreWorld closure enforcement whenever any
//!    protected Noble namespace appears).
//! 4. Replays the exact immutable `0o400` export bytes live through pinned `nanoda_bin` (strict
//!    8 MiB stack, `unpermitted_axiom_hard_error: true`), pinned `con-ron --verified --jobs=1`
//!    (byte-empty stderr + exact declaration count), and pinned
//!    `leanchecker-paranoid --fresh --from-export --verbose`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, create_unique_private_sandbox_root, hash_file_sha256_hex,
    set_mode_checked, verify_nix_store_anchored_path, LeanTrustOptions, DEFAULT_LEAN_BIN,
    PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LEAN_435_STORE_PREFIX, PINNED_NANODA_435_SHA256,
};
use noble_pcc::release::custody::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;
use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::custody::{
    PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
use noble_pcc::release::option_b_sandbox::{
    replay_option_b_export_triple_kernel, verify_option_b_export, OptionBExpectedDef,
    OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBTargetBinding,
    OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA,
    OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::strict_json::parse_strict_json_object;
use noble_verify_core::option_b_dag::{
    decode_hex32_strict, ByteListLayout, ExportDag, ExportDeclKind, ExportExpr, ExportLit,
    NOSTD_PINNED_PERMITTED_AXIOM_PINS,
};
use serde::{Deserialize, Serialize};

use crate::multisym_so::verify_package_so_with_live_replay;
use crate::package_so::VerifiedPackageSoWitness;
use crate::{decode_strict_hex_32, parse_lms_pubkey_hex, werr, WitnessCheckError};

/// A generic export statement was replayed through the pinned kernels. This is a diagnostic
/// statement check, never consumer proof authority: no consumer-built obligation was discharged.
pub const STATEMENT_CHECKED_UNADMITTED_STATUS: &str = "statement_checked_unadmitted";
pub const LIVE_OPTION_B_DUAL_KERNEL_MODE: &str = "live_option_b_dual_kernel_replayed";

const MAX_SYMBOL_EXPORT_BYTES: u64 = 128 * 1024 * 1024;
const MAX_AST_DEPTH: usize = 512;
const MAX_DIAG_BYTES: usize = 256 * 1024;

/// Untrusted JSON wire specification for one symbol's Option B NDJSON export & binding.
/// Strictly `#[serde(deny_unknown_fields)]` with ZERO `#[serde(default)]` attributes;
/// `artifact_chunked` must be explicitly specified so flat vs chunked layout is never guessed.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedSymbolOptionBExport {
    pub ndjson_path: String,
    pub target_theorem: String,
    pub artifact_def: String,
    pub artifact_chunked: bool,
    pub candidate_ssa_blake3: String,
}

/// Optional sidecar `<symbol>.binding.json` format when only `option_b_export_path` or
/// `--symbol-exports-dir` is supplied (strictly ZERO `#[serde(default)]`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedSidecarBinding {
    target_theorem: String,
    artifact_def: String,
    artifact_chunked: bool,
    candidate_ssa_blake3: String,
}

/// Caller configuration for live per-symbol Option B replay in `verify-package-so`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageSoLiveReplayConfig {
    pub symbol_exports_dir: Option<PathBuf>,
    pub lean_bin: PathBuf,
    pub nanoda_bin: Option<PathBuf>,
    pub con_ron_bin: Option<PathBuf>,
    pub leanchecker_paranoid_bin: Option<PathBuf>,
    pub timeout_ms: u64,
}

impl PackageSoLiveReplayConfig {
    pub fn pinned_default(symbol_exports_dir: Option<PathBuf>, timeout_ms: u64) -> Self {
        Self {
            symbol_exports_dir,
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            nanoda_bin: None,
            con_ron_bin: None,
            leanchecker_paranoid_bin: None,
            timeout_ms,
        }
    }
}

/// Sealed SHA-256 digest record of the exact pinned kernels executed during live replay
/// (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedReplayKernelPins {
    lean_binary_sha256: String,
    nanoda_sha256: String,
    con_ron_sha256: String,
    leanchecker_paranoid_sha256: String,
}

impl VerifiedReplayKernelPins {
    pub fn lean_binary_sha256(&self) -> &str { &self.lean_binary_sha256 }
    pub fn nanoda_sha256(&self) -> &str { &self.nanoda_sha256 }
    pub fn con_ron_sha256(&self) -> &str { &self.con_ron_sha256 }
    pub fn leanchecker_paranoid_sha256(&self) -> &str { &self.leanchecker_paranoid_sha256 }
}

/// Verified, SHA-256-pinned kernel toolchain handle (private constructor, ZERO `Deserialize`).
#[derive(Clone, Debug)]
pub(crate) struct VerifiedPinnedReplayKernels {
    lean_bin: PathBuf,
    nanoda_bin: PathBuf,
    con_ron_bin: PathBuf,
    leanchecker_paranoid_bin: PathBuf,
    toolchain: Option<PinnedToolchain>,
    pins: VerifiedReplayKernelPins,
}

impl VerifiedPinnedReplayKernels {
    pub(crate) fn pins(&self) -> VerifiedReplayKernelPins {
        self.pins.clone()
    }

    pub(crate) fn ensure_full_toolchain(&mut self) -> Result<&PinnedToolchain, WitnessCheckError> {
        if self.toolchain.is_none() {
            let strict_trust = LeanTrustOptions {
                expected_lean_blake3: None,
                expected_libleanshared_blake3: None,
                expected_lean_sha256: None,
                expected_libleanshared_sha256: None,
                allow_unpinned_lean: false,
                allow_unpinned_semantics: false,
                expected_source_closure: None,
                expected_olean_blake3: BTreeMap::new(),
                require_pinned_oleans: false,
                allow_unpinned_base_cache: false,
            };
            let tc = PinnedToolchain::verify(&self.lean_bin, &strict_trust).map_err(|e| {
                werr("E_WITNESS_UNPINNED_KERNEL", format!("pinned Lean 4.35 toolchain check failed: {}", e.message))
            })?;
            if tc.lean_binary_sha256() != PINNED_LEAN_435_BINARY_SHA256
                || tc.nanoda_sha256() != PINNED_NANODA_435_SHA256
                || tc.con_ron_sha256() != PINNED_CON_RON_435_SHA256
                || tc.leanchecker_paranoid_sha256() != PINNED_LEANCHECKER_PARANOID_435_SHA256
            {
                return Err(werr("E_WITNESS_UNPINNED_KERNEL", "toolchain kernel SHA-256 disagrees with compiled-in pins"));
            }
            self.toolchain = Some(tc);
        }
        self.toolchain.as_ref().ok_or_else(|| werr("E_WITNESS_UNPINNED_KERNEL", "missing verified toolchain"))
    }
}

/// Sealed per-symbol live replay verdict minted SOLELY after independent-kernel replay passes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SymbolLiveReplayVerdict {
    pub(crate) export_blake3: String,
    pub(crate) target_theorem: String,
    pub(crate) nanoda_declarations_checked: usize,
    pub(crate) con_ron_declarations_checked: usize,
    pub(crate) leanchecker_paranoid_passed: bool,
    /// Always true: arbitrary export replay cannot carry consumer proof authority.
    pub(crate) statement_checked_only: bool,
}

/// Consumer-pinned symbol identity & `.so` `PF_X` slice inputs for per-symbol live replay.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SymbolReplayTarget<'a> {
    pub(crate) symbol_name: &'a str,
    pub(crate) spec_id: [u8; 32],
    pub(crate) contract_id: [u8; 32],
    pub(crate) abi_id: [u8; 32],
    pub(crate) actual_slice_b3: [u8; 32],
    pub(crate) actual_slice_len: usize,
    pub(crate) expected_stmt_b3: [u8; 32],
    pub(crate) expected_export_b3: [u8; 32],
}

pub(crate) fn verify_explicit_kernel_bin(
    path: &Path,
    expected_sha256: &str,
    label: &str,
) -> Result<PathBuf, WitnessCheckError> {
    let anchored = verify_nix_store_anchored_path(path, PINNED_LEAN_435_STORE_PREFIX, label)
        .map_err(|e| werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} rejected: {e}")))?;
    let meta = fs::metadata(&anchored).map_err(|e| {
        werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} metadata failed `{}`: {e}", anchored.display()))
    })?;
    if !meta.is_file() {
        return Err(werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} `{}` is not a regular file", anchored.display())));
    }
    let actual = hash_file_sha256_hex(&anchored)
        .map_err(|e| werr("E_WITNESS_UNPINNED_KERNEL", format!("{label} SHA-256 failed: {e}")))?;
    if actual != expected_sha256 {
        return Err(werr(
            "E_WITNESS_UNPINNED_KERNEL",
            format!("{label} SHA-256 `{actual}` != pinned `{expected_sha256}`"),
        ));
    }
    Ok(anchored)
}

/// Verify all kernel binaries against exact compiled-in Lean 4.35 SHA-256 pins + `/nix/store/`.
pub(crate) fn verify_pinned_replay_kernels(
    cfg: &PackageSoLiveReplayConfig,
) -> Result<VerifiedPinnedReplayKernels, WitnessCheckError> {
    let PackageSoLiveReplayConfig {
        symbol_exports_dir: _,
        ref lean_bin,
        ref nanoda_bin,
        ref con_ron_bin,
        ref leanchecker_paranoid_bin,
        timeout_ms: _,
    } = *cfg;

    let anchored_lean = verify_explicit_kernel_bin(lean_bin, PINNED_LEAN_435_BINARY_SHA256, "lean")?;
    let lean_dir = anchored_lean.parent().ok_or_else(|| {
        werr("E_WITNESS_UNPINNED_KERNEL", "lean binary has no parent directory")
    })?;
    let nanoda_candidate = nanoda_bin.clone().unwrap_or_else(|| lean_dir.join("nanoda_bin"));
    let con_ron_candidate = con_ron_bin.clone().unwrap_or_else(|| lean_dir.join("con-ron"));
    let paranoid_candidate =
        leanchecker_paranoid_bin.clone().unwrap_or_else(|| lean_dir.join("leanchecker-paranoid"));

    let final_nanoda = verify_explicit_kernel_bin(&nanoda_candidate, PINNED_NANODA_435_SHA256, "nanoda_bin")?;
    let final_con_ron = verify_explicit_kernel_bin(&con_ron_candidate, PINNED_CON_RON_435_SHA256, "con-ron")?;
    let final_paranoid = verify_explicit_kernel_bin(
        &paranoid_candidate,
        PINNED_LEANCHECKER_PARANOID_435_SHA256,
        "leanchecker-paranoid",
    )?;

    Ok(VerifiedPinnedReplayKernels {
        pins: VerifiedReplayKernelPins {
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            con_ron_sha256: PINNED_CON_RON_435_SHA256.to_string(),
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
        },
        lean_bin: anchored_lean,
        nanoda_bin: final_nanoda,
        con_ron_bin: final_con_ron,
        leanchecker_paranoid_bin: final_paranoid,
        toolchain: None,
    })
}

fn validate_safe_rel_path(rel_path: &str, label: &str) -> Result<Vec<String>, WitnessCheckError> {
    if rel_path.is_empty()
        || rel_path.contains('\0')
        || rel_path.contains('\\')
        || rel_path.starts_with('/')
    {
        return Err(werr(
            "E_WITNESS_EXPORT_PATH_FORBIDDEN",
            format!("forbidden {label} `{rel_path}` (empty, absolute, NUL, or backslash)"),
        ));
    }
    let mut parts = Vec::with_capacity(16);
    for comp in Path::new(rel_path).components() {
        match comp {
            Component::Normal(seg) => {
                let Some(s) = seg.to_str() else {
                    return Err(werr("E_WITNESS_EXPORT_PATH_FORBIDDEN", format!("non-UTF8 {label} `{rel_path}`")));
                };
                if s.is_empty() || s == "." || s == ".." {
                    return Err(werr("E_WITNESS_EXPORT_PATH_FORBIDDEN", format!("forbidden path component `{s}` in {label}")));
                }
                if parts.len() >= 64 {
                    return Err(werr("E_WITNESS_EXPORT_PATH_FORBIDDEN", format!("path depth exceeds 64 in {label}")));
                }
                parts.push(s.to_string());
            }
            Component::CurDir | Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(werr(
                    "E_WITNESS_EXPORT_PATH_FORBIDDEN",
                    format!("path traversal or non-relative component forbidden in {label} `{rel_path}`"),
                ));
            }
        }
    }
    if parts.is_empty() {
        return Err(werr("E_WITNESS_EXPORT_PATH_FORBIDDEN", format!("empty {label}")));
    }
    Ok(parts)
}

fn canonical_safe_exports_dir(dir: &Path) -> Result<PathBuf, WitnessCheckError> {
    let meta = match fs::symlink_metadata(dir) {
        Ok(m) => m,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_REQUIRED",
                format!("symbol exports directory `{}` does not exist", dir.display()),
            ));
        }
        Err(e) => {
            return Err(werr(
                "E_WITNESS_EXPORT_PATH_FORBIDDEN",
                format!("failed lstat on symbol exports directory `{}`: {e}", dir.display()),
            ));
        }
    };
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(werr(
            "E_WITNESS_EXPORT_PATH_FORBIDDEN",
            format!("symbol exports directory `{}` must be a real non-symlink directory", dir.display()),
        ));
    }
    fs::canonicalize(dir).map_err(|e| {
        werr("E_WITNESS_EXPORT_PATH_FORBIDDEN", format!("failed canonicalizing exports dir `{}`: {e}", dir.display()))
    })
}

fn read_safe_export_file(
    canon_base: &Path,
    rel_path: &str,
    label: &str,
) -> Result<Vec<u8>, WitnessCheckError> {
    let parts = validate_safe_rel_path(rel_path, label)?;
    let mut cur = canon_base.to_path_buf();
    for seg in &parts {
        cur.push(seg);
        let meta = match fs::symlink_metadata(&cur) {
            Ok(m) => m,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                return Err(werr(
                    "E_WITNESS_LIVE_REPLAY_REQUIRED",
                    format!("missing {label} `{rel_path}` under `{}`", canon_base.display()),
                ));
            }
            Err(e) => {
                return Err(werr(
                    "E_WITNESS_EXPORT_PATH_FORBIDDEN",
                    format!("failed lstat on {label} `{rel_path}`: {e}"),
                ));
            }
        };
        if meta.file_type().is_symlink() {
            return Err(werr(
                "E_WITNESS_EXPORT_PATH_FORBIDDEN",
                format!("symlink forbidden in {label} `{}`", cur.display()),
            ));
        }
    }
    let final_meta = fs::symlink_metadata(&cur).map_err(|e| {
        werr("E_WITNESS_EXPORT_PATH_FORBIDDEN", format!("failed final lstat on {label} `{rel_path}`: {e}"))
    })?;
    if !final_meta.file_type().is_file() {
        return Err(werr(
            "E_WITNESS_EXPORT_PATH_FORBIDDEN",
            format!("{label} `{rel_path}` must be a regular file"),
        ));
    }
    if final_meta.len() > MAX_SYMBOL_EXPORT_BYTES {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("{label} `{rel_path}` exceeds {MAX_SYMBOL_EXPORT_BYTES}-byte cap"),
        ));
    }
    let canon_file = fs::canonicalize(&cur).map_err(|e| {
        werr("E_WITNESS_EXPORT_PATH_FORBIDDEN", format!("canonicalize failed for {label} `{rel_path}`: {e}"))
    })?;
    if !canon_file.starts_with(canon_base) {
        return Err(werr(
            "E_WITNESS_EXPORT_PATH_FORBIDDEN",
            format!("{label} `{rel_path}` escaped exports base directory"),
        ));
    }
    let file = fs::File::open(&canon_file).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("failed opening {label} `{rel_path}`: {e}"))
    })?;
    let opened_meta = file.metadata().map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("fstat failed for {label} `{rel_path}`: {e}"))
    })?;
    if !opened_meta.is_file() {
        return Err(werr(
            "E_WITNESS_EXPORT_PATH_FORBIDDEN",
            format!("{label} `{rel_path}` must be a regular file"),
        ));
    }
    let mut buf = Vec::new();
    let limit = MAX_SYMBOL_EXPORT_BYTES.saturating_add(1);
    file.take(limit).read_to_end(&mut buf).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("failed reading {label} `{rel_path}`: {e}"))
    })?;
    if (buf.len() as u64) > MAX_SYMBOL_EXPORT_BYTES {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("{label} `{rel_path}` exceeds {MAX_SYMBOL_EXPORT_BYTES}-byte cap"),
        ));
    }
    Ok(buf)
}

fn resolve_symbol_export_spec(
    symbol_name: &str,
    option_b_export: Option<&UntrustedSymbolOptionBExport>,
    option_b_export_path: Option<&str>,
    canon_base: &Path,
) -> Result<(UntrustedSymbolOptionBExport, Vec<u8>), WitnessCheckError> {
    if let Some(spec) = option_b_export {
        if let Some(p) = option_b_export_path {
            if p != spec.ndjson_path {
                return Err(werr(
                    "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                    format!("symbol `{symbol_name}` option_b_export_path `{p}` != option_b_export.ndjson_path `{}`", spec.ndjson_path),
                ));
            }
        }
        let raw = read_safe_export_file(canon_base, &spec.ndjson_path, "option_b_export.ndjson_path")?;
        return Ok((spec.clone(), raw));
    }

    let ndjson_rel = match option_b_export_path {
        Some(p) => p.to_string(),
        None => format!("{symbol_name}.ndjson"),
    };
    let raw = read_safe_export_file(canon_base, &ndjson_rel, "option_b_export_path")?;
    let sidecar_rel = match ndjson_rel.strip_suffix(".ndjson") {
        Some(stem) => format!("{stem}.binding.json"),
        None => format!("{symbol_name}.binding.json"),
    };
    let sidecar_bytes = read_safe_export_file(canon_base, &sidecar_rel, "option_b_binding")?;
    let sidecar_str = std::str::from_utf8(&sidecar_bytes).map_err(|_| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("sidecar binding `{sidecar_rel}` is not UTF-8"))
    })?;
    let parsed_sidecar = parse_strict_json_object(sidecar_str).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("invalid sidecar binding `{sidecar_rel}`: {e:?}"))
    })?;
    let UntrustedSidecarBinding {
        target_theorem,
        artifact_def,
        artifact_chunked,
        candidate_ssa_blake3,
    } = serde_json::from_value(parsed_sidecar).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("sidecar binding `{sidecar_rel}` schema error: {e}"))
    })?;
    Ok((
        UntrustedSymbolOptionBExport {
            ndjson_path: ndjson_rel,
            target_theorem,
            artifact_def,
            artifact_chunked,
            candidate_ssa_blake3,
        },
        raw,
    ))
}

// ============================================================================
// Canonical `#![no_std]` ExportDag Delegation (`noble_verify_core::option_b_dag`)
// ============================================================================

fn parse_export_dag_with_meta(raw_ndjson: &[u8]) -> Result<ExportDag, WitnessCheckError> {
    let dag = ExportDag::parse_ndjson(raw_ndjson, MAX_SYMBOL_EXPORT_BYTES as usize).map_err(|e| {
        werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("Option B ExportDag parse failed ({}): {}", e.code, e.message),
        )
    })?;
    if !dag.format_version().is_some_and(|v| !v.is_empty()) {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            "Option B export NDJSON missing meta.format.version",
        ));
    }
    Ok(dag)
}

fn materialize_option_b_ast(
    dag: &ExportDag,
    id: u64,
    depth: usize,
) -> Result<OptionBExprAst, WitnessCheckError> {
    if depth > MAX_AST_DEPTH {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", "AST depth limit exceeded"));
    }
    let clean = dag.strip_mdata_id(id).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("strip_mdata failed ({}): {}", e.code, e.message))
    })?;
    let expr = dag.get_expr(clean).ok_or_else(|| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling expr id {clean}"))
    })?;
    let next_d = depth.saturating_add(1);
    match expr {
        ExportExpr::BVar(idx) => Ok(OptionBExprAst::BVar(*idx)),
        ExportExpr::Sort(lid) => {
            let n = dag.level_nat_val(*lid).ok_or_else(|| {
                werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("non-concrete sort level {lid}"))
            })?;
            Ok(OptionBExprAst::Sort(n))
        }
        ExportExpr::Const { name, us: _ } => Ok(OptionBExprAst::Const(dag.names().display(*name))),
        ExportExpr::App { fn_expr, arg_expr } => Ok(OptionBExprAst::app(
            materialize_option_b_ast(dag, *fn_expr, next_d)?,
            materialize_option_b_ast(dag, *arg_expr, next_d)?,
        )),
        ExportExpr::Lam { binder_name: _, binder_info: _, ty, body } => Ok(OptionBExprAst::Lam {
            ty: Box::new(materialize_option_b_ast(dag, *ty, next_d)?),
            body: Box::new(materialize_option_b_ast(dag, *body, next_d)?),
        }),
        ExportExpr::ForallE { binder_name: _, binder_info: _, ty, body } => Ok(OptionBExprAst::ForallE {
            ty: Box::new(materialize_option_b_ast(dag, *ty, next_d)?),
            body: Box::new(materialize_option_b_ast(dag, *body, next_d)?),
        }),
        ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => Ok(OptionBExprAst::LetE {
            ty: Box::new(materialize_option_b_ast(dag, *ty, next_d)?),
            val: Box::new(materialize_option_b_ast(dag, *val, next_d)?),
            body: Box::new(materialize_option_b_ast(dag, *body, next_d)?),
        }),
        ExportExpr::Proj { type_name, idx, struct_expr } => Ok(OptionBExprAst::Proj {
            type_name: dag.names().display(*type_name),
            idx: *idx,
            struct_expr: Box::new(materialize_option_b_ast(dag, *struct_expr, next_d)?),
        }),
        ExportExpr::Lit(ExportLit::NatVal(s)) => Ok(OptionBExprAst::NatVal(s.clone())),
        ExportExpr::Lit(ExportLit::StrVal(s)) => Ok(OptionBExprAst::StrVal(s.clone())),
        ExportExpr::MData { inner } => materialize_option_b_ast(dag, *inner, next_d),
    }
}

fn verify_bound_string_def(
    dag: &ExportDag,
    def_name: &str,
    expected: &str,
) -> Result<(), WitnessCheckError> {
    let Some(decl) = dag.get_decl_by_str(def_name).filter(|d| d.kind == ExportDeclKind::Def) else {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            format!("Option B export missing bound string def `{def_name}`"),
        ));
    };
    if !decl.level_params.is_empty() {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            format!("bound string def `{def_name}` must have empty levelParams"),
        ));
    }
    let clean_ty = dag.strip_mdata_id(decl.type_expr).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("strip_mdata failed: {}", e.message))
    })?;
    let ty_is_string = matches!(
        dag.get_expr(clean_ty),
        Some(ExportExpr::Const { name, us: _ }) if dag.names().matches_dotted_str(*name, "String")
    );
    if !ty_is_string {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            format!("bound string def `{def_name}` must have type `String`"),
        ));
    }
    let val_id = decl.value_expr.ok_or_else(|| {
        werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("bound string def `{def_name}` has no value"))
    })?;
    let clean_val = dag.strip_mdata_id(val_id).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("strip_mdata failed: {}", e.message))
    })?;
    match dag.get_expr(clean_val) {
        Some(ExportExpr::Lit(ExportLit::StrVal(s))) if s == expected => Ok(()),
        Some(ExportExpr::Lit(ExportLit::StrVal(s))) => Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            format!("bound string def `{def_name}` = `{s}` != expected `{expected}`"),
        )),
        Some(
            ExportExpr::BVar(_)
            | ExportExpr::Sort(_)
            | ExportExpr::Const { .. }
            | ExportExpr::App { .. }
            | ExportExpr::Lam { .. }
            | ExportExpr::ForallE { .. }
            | ExportExpr::LetE { .. }
            | ExportExpr::Proj { .. }
            | ExportExpr::Lit(ExportLit::NatVal(_))
            | ExportExpr::MData { .. },
        )
        | None => Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            format!("bound string def `{def_name}` is not a literal String"),
        )),
    }
}

fn has_protected_noble_decls(dag: &ExportDag) -> bool {
    let base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let prefixes = base.protected_namespace_prefixes();
    dag.decl_order().iter().any(|&decl_id| {
        prefixes
            .iter()
            .any(|p| dag.names().in_protected_namespace(decl_id, p))
    })
}

/// Compute the canonical `noble-pcc-optb-expr/v2` BLAKE3 Merkle digest of `target_theorem`'s
/// type AST directly from raw Option B NDJSON export bytes.
pub fn compute_optb_theorem_ast_blake3_from_ndjson(
    raw_ndjson: &[u8],
    target_theorem: &str,
) -> Result<[u8; 32], WitnessCheckError> {
    let dag = parse_export_dag_with_meta(raw_ndjson)?;
    let thm = dag
        .get_decl_by_str(target_theorem)
        .filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| {
            werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("theorem `{target_theorem}` missing from NDJSON"))
        })?;
    dag.expr_merkle_digest(thm.type_expr).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling theorem type expr ({}): {}", e.code, e.message))
    })
}

// ============================================================================
// Pinned Live Subprocess Execution (`nanoda_bin` 8 MiB + `con-ron` + `paranoid`)
// ============================================================================

pub(crate) struct PrivateSandboxDir {
    path: PathBuf,
}

impl PrivateSandboxDir {
    pub(crate) fn create(prefix: &str) -> Result<Self, WitnessCheckError> {
        let base = Path::new("/tmp");
        let path = create_unique_private_sandbox_root(base, prefix)
            .map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("failed creating private replay sandbox: {e}")))?;
        Ok(Self { path })
    }
    pub(crate) fn path(&self) -> &Path { &self.path }
}

impl Drop for PrivateSandboxDir {
    fn drop(&mut self) {
        if let Err(_err) = fs::remove_dir_all(&self.path) {}
    }
}

pub(crate) struct CmdOutcome {
    pub(crate) exit_code: Option<i32>,
    pub(crate) stdout: String,
    pub(crate) stderr: String,
}

fn read_bounded<R: std::io::Read>(mut r: R, limit: usize) -> Vec<u8> {
    let mut buf = Vec::new();
    if let Err(_err) = (&mut r).take(limit as u64).read_to_end(&mut buf) {
        return buf;
    }
    let mut drain = [0u8; 4096];
    while r.read(&mut drain).ok().filter(|&n| n > 0).is_some() {}
    buf
}

pub(crate) fn run_pinned_subprocess(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<CmdOutcome, WitnessCheckError> {
    cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("failed spawning {label}: {e}"))
    })?;
    let stdout_pipe = child.stdout.take().ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label}: missing stdout")))?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label}: missing stderr")))?;
    let t_out = std::thread::spawn(move || read_bounded(stdout_pipe, MAX_DIAG_BYTES));
    let t_err = std::thread::spawn(move || read_bounded(stderr_pipe, MAX_DIAG_BYTES));
    let budget_ms = timeout_ms.max(1_000);
    let mut elapsed_ms = 0u64;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if elapsed_ms >= budget_ms {
                    if let Err(_err) = child.kill() {}
                    if let Err(_err) = child.wait() {}
                    return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label} timed out after {timeout_ms} ms")));
                }
                std::thread::sleep(Duration::from_millis(5));
                elapsed_ms = elapsed_ms.saturating_add(5);
            }
            Err(e) => {
                if let Err(_err) = child.kill() {}
                return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("{label} wait error: {e}")));
            }
        }
    };
    let stdout = String::from_utf8_lossy(&t_out.join().unwrap_or_default()).into_owned();
    let stderr = String::from_utf8_lossy(&t_err.join().unwrap_or_default()).into_owned();
    Ok(CmdOutcome { exit_code: status.code(), stdout, stderr })
}

fn parse_nanoda_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Checked ") {
            if let Some(num) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

pub(crate) fn parse_con_ron_count(stdout: &str, stderr: &str) -> Result<usize, WitnessCheckError> {
    if !stderr.is_empty() {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron --verified emitted non-empty stderr: {stderr:?}")));
    }
    let lines: Vec<&str> = stdout.lines().collect();
    if lines.len() != 1 {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron expected 1 line, got {}", lines.len())));
    }
    let line = lines[0];
    let rest = line.strip_prefix("con-ron: accepted ")
        .and_then(|s| s.strip_suffix(" declarations (--verified)"))
        .ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("unexpected con-ron verdict line `{line}`")))?;
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) || rest.starts_with('0') {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("invalid con-ron declaration count `{rest}`")));
    }
    rest.parse::<usize>().map_err(|_| werr("E_WITNESS_LIVE_REPLAY_FAILED", "con-ron count overflow"))
}

fn validate_paranoid_stdout(stdout: &str, stderr: &str) -> Result<(), WitnessCheckError> {
    if !stdout.lines().any(|l| l.trim() == "Lean default kernel accepts the solution") {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("leanchecker-paranoid missing acceptance sentinel: {stdout}")));
    }
    let lower = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for bad in ["rejects the solution", "(kernel)", "unknown constant", "uncaught exception", "error:"] {
        if lower.contains(bad) {
            return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("leanchecker-paranoid diagnostic `{bad}`")));
        }
    }
    Ok(())
}

fn replay_raw_ndjson_pinned_triple_kernel(
    raw_ndjson: &[u8],
    expected_nanoda_decls: usize,
    expected_con_ron_decls: usize,
    kernels: &VerifiedPinnedReplayKernels,
    timeout_ms: u64,
    label: &str,
) -> Result<(usize, usize), WitnessCheckError> {
    let sandbox = PrivateSandboxDir::create("witness-so-replay")?;
    let cwd = sandbox.path().join("cwd");
    let home = sandbox.path().join("home");
    let tmp = sandbox.path().join("tmp");
    for d in [&cwd, &home, &tmp] {
        fs::create_dir_all(d).map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("mkdir failed: {e}")))?;
        set_mode_checked(d, 0o700).map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", e.to_string()))?;
    }
    let export_path = sandbox.path().join("export.ndjson");
    fs::write(&export_path, raw_ndjson).map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("write sealed export: {e}")))?;
    set_mode_checked(&export_path, 0o400).map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", e.to_string()))?;

    let nanoda_cfg_path = sandbox.path().join("nanoda_8mb.json");
    let cfg_json = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": RELEASE_PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(&nanoda_cfg_path, serde_json::to_vec_pretty(&cfg_json).unwrap_or_default())
        .map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("write nanoda config: {e}")))?;
    set_mode_checked(&nanoda_cfg_path, 0o400).map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", e.to_string()))?;

    // 1. Pinned nanoda_bin (strict 8 MiB stack, unpermitted_axiom_hard_error=true)
    let mut nan_cmd = Command::new(&kernels.nanoda_bin);
    nan_cmd.arg(&nanoda_cfg_path);
    apply_scrubbed_lean_env_with_paths(&mut nan_cmd, &kernels.lean_bin, &cwd, &home, &tmp, &[]);
    let nan_out = run_pinned_subprocess(nan_cmd, timeout_ms, "nanoda_bin (8 MiB)")?;
    if nan_out.exit_code != Some(0) {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("nanoda_bin rejected `{label}` (exit {:?}): {} {}", nan_out.exit_code, nan_out.stdout, nan_out.stderr)));
    }
    let nan_checked = parse_nanoda_count(&nan_out.stdout)
        .ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("nanoda_bin missing checked count for `{label}`")))?;
    if nan_checked != expected_nanoda_decls {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("nanoda_bin checked {nan_checked} decls != DAG {expected_nanoda_decls} for `{label}`")));
    }

    // 2. Pinned con-ron --verified --jobs=1
    let mut con_cmd = Command::new(&kernels.con_ron_bin);
    con_cmd.args(["--verified", "--jobs=1"]).arg(&export_path);
    apply_scrubbed_lean_env_with_paths(&mut con_cmd, &kernels.lean_bin, &cwd, &home, &tmp, &[]);
    let con_out = run_pinned_subprocess(con_cmd, timeout_ms, "con-ron --verified --jobs=1")?;
    if con_out.exit_code != Some(0) {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron rejected `{label}` (exit {:?}): {} {}", con_out.exit_code, con_out.stdout, con_out.stderr)));
    }
    let con_checked = parse_con_ron_count(&con_out.stdout, &con_out.stderr)?;
    if con_checked != expected_con_ron_decls {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("con-ron checked {con_checked} decls != DAG {expected_con_ron_decls} for `{label}`")));
    }

    // 3. Pinned leanchecker-paranoid --fresh --from-export --verbose
    let mut par_cmd = Command::new(&kernels.leanchecker_paranoid_bin);
    par_cmd.args(["--fresh", "--from-export", "--verbose"]).arg(&export_path);
    apply_scrubbed_lean_env_with_paths(&mut par_cmd, &kernels.lean_bin, &cwd, &home, &tmp, &[]);
    let par_out = run_pinned_subprocess(par_cmd, timeout_ms, "leanchecker-paranoid --fresh --from-export")?;
    if par_out.exit_code != Some(0) {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("leanchecker-paranoid rejected `{label}` (exit {:?}): {} {}", par_out.exit_code, par_out.stdout, par_out.stderr)));
    }
    validate_paranoid_stdout(&par_out.stdout, &par_out.stderr)?;
    Ok((nan_checked, con_checked))
}

/// Compiled-in Lean 4.35 transitive Merkle digests (`OPTB_BASE_DECL_DIGEST_DOMAIN`) for core
/// byte-list, string, and logic prelude declarations used by standalone Option B replay exports.
const STANDALONE_PINNED_LEAN435_PRELUDE_DECLS: &[(&str, &str)] = &[
    ("Eq", "deb623c512e7634c9b19b33f6e3b037a9a4e624b15f997cc9c0ae489fb7ca3d2"),
    ("Nat", "6d89b885a6ae3c9b7f6353f26ffa67f60bdba5a3cacd840d246ebfa42b61da57"),
    ("Bool", "a9f0859ca6d24eaac58c16eaa95e594127fa75eaa44a64ab24e66bf061da6630"),
    ("And", "00d265a2f74ee472a25d850a39064ad05017dacc235ba094edd4e9005b47be3f"),
    ("Exists", "c2b6e3d8989cbc36ba28c74c96984acae23efc29fb9bc2a9eb2003967040c145"),
    ("False", "f49bd72db9490b726f644b369fad5b68b64e6547ee76a4cee134065e65abd743"),
    ("True", "c0457dd353cd2cfe9f0927f304cecf6b18f0cbec620cf3a8f57ad51409ddf6af"),
    ("BitVec", "a03691d4099c4ae29bee85134f8843205a4490626e69d94c73e46d01db914b7e"),
    ("UInt8", "d5161aac730a47748885b448695b49fcd903a4c25f9209aba8611cb0c5ef0c6b"),
    ("List", "7e778d602d4bb1a5375460f43f4bd7f2c9ff08ad4069b6b11b3ad205ed1d83b8"),
    ("String", "ff939cd749f32c89e078bbc82d1a525f7556685763c8279a9ccfbf7406695ba6"),
    ("OfNat", "0f22a05ba7d690e61fbc091e2fdb49810a9b8c3182b7caf8a7f135e3f5d750b4"),
    ("OfNat.ofNat", "e2a5b12a21a130fdca9d68c8a0b7812fa38cdda61bec6a8d52a2365f2376b2ce"),
    ("instOfNatNat", "63c0868c131166e1ac69b6cd3d9fc5b14e8fb139248fc5889fc92beb909c7a0d"),
    ("UInt8.instOfNat", "bc241a23002026e04227ff42a95895a6a83aecb8f735b42a8f2f53ad6226477b"),
    ("UInt8.ofNat", "af0074fb8a47133db35f30787998a29016315ad9ba04a1e9362da5015ab2b943"),
    ("UInt8.ofBitVec", "4f2b7edd78c7a966ea65528873b5777c6db173ff08d5ef3e8f161128f339b558"),
    ("Nat.zero", "028c938e9241221c517c9028317f5f51b21b8019573431ef7666a11431726bb5"),
    ("List.nil", "0a087ac32a07f858d36eab8c6444f6c343e2f3f1650cf2f9ba897b617efd7915"),
    ("List.cons", "e584e10dc2933054a696125708ada9569cfae7cf6b56de2be8ae873851e965c6"),
    ("List.append", "7b930c46030fd9a1d5643668b93a9ac7481fdcb5a37b49446ef8352cfb5524c8"),
    ("List.flatten", "c3c4daea69ab1950829e3fc8ce1b815398a3799633d58ef38b75b22a87b726b7"),
    ("Append", "f1fd47e3ebecce5e97054445037d66141f1cbb3b984d888deb61953be5f6dd28"),
    ("Append.append", "f5a26cd7c874ebf165aec0e12c95a6f9f5ebd8cce844aaa633a599a1649f55ec"),
    ("HAppend", "17d61f8e6f8eb23433bb65ae62dd38c64a54d0d69186598051e029138c1050fc"),
    ("HAppend.hAppend", "c1bc342659dd20d1bc142a93c536fba694e4ace4fdb45531d283417a9c3273b4"),
    ("instHAppendOfAppend", "9544f6de11b6a116b5436ae62768c0055743ac5b198f52fbf9caeb11b1b812f7"),
    ("List.instAppend", "e669f6e527d48c178d0c51a79dd0f4f207a8d04fd463123228de6b0463c01911"),
    ("BitVec.ofNat", "a8e99e0e7ea9f718e17b804f31aea92dc8d84faf07aaaac25ff3d560445d988c"),
    ("Fin", "0c52dddb261078819358e826141273ee92c6081485ead0722c8fd239564fd78f"),
    ("Char", "93ae69b2cf6c9b70880c1892674470ca689ffe9f58037bf2421f3cf81e7775d6"),
];

/// Fail-closed `#![no_std]` ExportDag audit for the standalone live-replay branch:
/// 1. Verifies EVERY declared axiom against `NOSTD_PINNED_PERMITTED_AXIOM_PINS`.
/// 2. Verifies EVERY Lean 4.35 core prelude byte-list/string/logic declaration present in the
///    export against its exact Lean 4.35 transitive Merkle digest pin, returning the verified
///    `authorized_base` decl-ID set for `ExportDag::decode_bytes_def_with_base`.
fn verify_standalone_export_axiom_and_prelude_pins(
    nostd_dag: &ExportDag,
    symbol_name: &str,
) -> Result<BTreeSet<u32>, WitnessCheckError> {
    for &ax_id in nostd_dag.axioms() {
        let ax_name = nostd_dag.names().display(ax_id);
        let Some(&(_, pinned_hex)) = NOSTD_PINNED_PERMITTED_AXIOM_PINS
            .iter()
            .find(|&&(allowed, _)| nostd_dag.names().matches_dotted_str(ax_id, allowed))
        else {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!("symbol `{symbol_name}` standalone export declares forbidden axiom `{ax_name}`"),
            ));
        };
        let pinned_digest = decode_hex32_strict(pinned_hex).map_err(|e| {
            werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("invalid axiom pin `{pinned_hex}`: {}", e.message))
        })?;
        let actual_digest = nostd_dag.compute_transitive_decl_digest(&ax_name).map_err(|e| {
            werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!("symbol `{symbol_name}` failed hashing axiom `{ax_name}` ({}): {}", e.code, e.message),
            )
        })?;
        if actual_digest != pinned_digest {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!(
                    "symbol `{symbol_name}` forged axiom `{ax_name}` Merkle digest `{}` != pinned Lean 4.35 `{pinned_hex}`",
                    encode_hex(&actual_digest)
                ),
            ));
        }
    }

    let mut authorized_base = BTreeSet::new();
    for &(decl_name, pinned_hex) in STANDALONE_PINNED_LEAN435_PRELUDE_DECLS {
        let Some(decl_id) = nostd_dag.names().lookup_dotted(decl_name) else {
            continue;
        };
        if nostd_dag.get_decl(decl_id).is_none() {
            continue;
        }
        let pinned_digest = decode_hex32_strict(pinned_hex).map_err(|e| {
            werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("invalid prelude pin `{pinned_hex}`: {}", e.message))
        })?;
        let actual_digest = nostd_dag.compute_transitive_decl_digest(decl_name).map_err(|e| {
            werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!("symbol `{symbol_name}` failed hashing prelude decl `{decl_name}` ({}): {}", e.code, e.message),
            )
        })?;
        if actual_digest != pinned_digest {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!(
                    "symbol `{symbol_name}` forged Lean 4.35 prelude decl `{decl_name}` Merkle digest `{}` != pinned `{pinned_hex}`",
                    encode_hex(&actual_digest)
                ),
            ));
        }
        authorized_base.insert(decl_id);
    }

    Ok(authorized_base)
}

/// Replay one exported `.dynsym` symbol's Option B NDJSON export live against `actual_slice_b3`.
pub(crate) fn replay_symbol_option_b_export(
    target: &SymbolReplayTarget<'_>,
    option_b_export: Option<&UntrustedSymbolOptionBExport>,
    option_b_export_path: Option<&str>,
    exports_base_dir: Option<&Path>,
    kernels: &mut VerifiedPinnedReplayKernels,
    timeout_ms: u64,
) -> Result<SymbolLiveReplayVerdict, WitnessCheckError> {
    let SymbolReplayTarget {
        symbol_name,
        spec_id,
        contract_id,
        abi_id,
        actual_slice_b3,
        actual_slice_len,
        expected_stmt_b3,
        expected_export_b3,
    } = *target;

    let base_dir = exports_base_dir.ok_or_else(|| {
        werr(
            "E_WITNESS_LIVE_REPLAY_REQUIRED",
            format!("symbol `{symbol_name}` requires --symbol-exports-dir or bundle directory for live replay"),
        )
    })?;
    let canon_base = canonical_safe_exports_dir(base_dir)?;
    let (spec, raw_ndjson) =
        resolve_symbol_export_spec(symbol_name, option_b_export, option_b_export_path, &canon_base)?;
    let UntrustedSymbolOptionBExport {
        ndjson_path: _,
        target_theorem,
        artifact_def,
        artifact_chunked,
        candidate_ssa_blake3,
    } = spec;
    if target_theorem.trim().is_empty() || artifact_def.trim().is_empty() {
        return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("symbol `{symbol_name}` has empty target_theorem or artifact_def")));
    }
    let cand_ssa_b3 = decode_strict_hex_32(&candidate_ssa_blake3, "option_b_export.candidate_ssa_blake3")
        .map_err(|e| werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", e.message))?;

    let dag = parse_export_dag_with_meta(&raw_ndjson)?;
    for &ax_id in dag.axioms() {
        let ax = dag.names().display(ax_id);
        if ax == "sorryAx" || !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!("symbol `{symbol_name}` Option B export declares forbidden axiom `{ax}`"),
            ));
        }
    }

    let Some(thm) = dag.get_decl_by_str(&target_theorem).filter(|d| d.kind == ExportDeclKind::Thm) else {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("symbol `{symbol_name}` target theorem `{target_theorem}` missing from Option B export"),
        ));
    };
    if !thm.level_params.is_empty() {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("symbol `{symbol_name}` target theorem `{target_theorem}` has non-empty levelParams"),
        ));
    }
    let refs_artifact = dag.expr_references_const(thm.type_expr, &artifact_def).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("expr_references_const failed ({}): {}", e.code, e.message))
    })?;
    if !refs_artifact {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("symbol `{symbol_name}` theorem `{target_theorem}` does not reference artifact_def `{artifact_def}`"),
        ));
    }
    let actual_thm_ast_b3 = dag.expr_merkle_digest(thm.type_expr).map_err(|e| {
        werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling theorem type expr ({}): {}", e.code, e.message))
    })?;
    if actual_thm_ast_b3 != expected_stmt_b3 {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!(
                "symbol `{symbol_name}` theorem `{target_theorem}` AST digest `{}` != bundle stmt_blake3 `{}`",
                encode_hex(&actual_thm_ast_b3),
                encode_hex(&expected_stmt_b3)
            ),
        ));
    }

    let actual_export_b3 = *blake3::hash(&raw_ndjson).as_bytes();
    if actual_export_b3 != expected_export_b3 {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!(
                "symbol `{symbol_name}` NDJSON export BLAKE3 `{}` != receipt export_blake3 `{}`",
                encode_hex(&actual_export_b3),
                encode_hex(&expected_export_b3)
            ),
        ));
    }

    // If the export touches ANY protected Noble namespace, delegate full base-closure & triple-kernel
    // verification strictly to `noble_pcc::release::option_b_sandbox` against `compiled_in_store_world()`.
    if has_protected_noble_decls(&dag) {
        let expected_prop = materialize_option_b_ast(&dag, thm.type_expr, 0)?;
        let binding = OptionBTargetBinding {
            spec_id,
            contract_id,
            abi_id,
            candidate_ssa_blake3: cand_ssa_b3,
            artifact_blake3: actual_slice_b3,
            theorem_name: target_theorem.clone(),
            expected_defs: vec![OptionBExpectedDef {
                name: artifact_def.clone(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: artifact_chunked,
                    expected_blake3: actual_slice_b3,
                    expected_len: actual_slice_len,
                },
            }],
        };
        let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
        let verified = verify_option_b_export(&raw_ndjson, &binding, &expected_prop, &pinned_base).map_err(|d| {
            let code = if d.code == "E_OPTB_BINDING_MISMATCH"
                || d.code == "E_OPTB_UNBOUND_NONBASE_CONST"
                || d.code == "E_OPTB_EXPECTED_DEF_VALUE_MISMATCH"
            {
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH"
            } else {
                "E_WITNESS_LIVE_REPLAY_FAILED"
            };
            werr(code, format!("symbol `{symbol_name}` StoreWorld ExportDag check failed ({}): {}", d.code, d.message))
        })?;
        let toolchain = kernels.ensure_full_toolchain()?;
        let verdict = replay_option_b_export_triple_kernel(&verified, toolchain, timeout_ms).map_err(|d| {
            werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("symbol `{symbol_name}` triple-kernel replay failed ({}): {}", d.code, d.message))
        })?;
        if verdict.trust_model() != RELEASE_TRUST_MODEL
            || verdict.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES
            || !verdict.leanchecker_paranoid_passed()
        {
            return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("symbol `{symbol_name}` replay violated pinned policy")));
        }
        return Ok(SymbolLiveReplayVerdict {
            export_blake3: encode_hex(&verdict.export_blake3()),
            target_theorem,
            nanoda_declarations_checked: verdict.nanoda_declarations_checked(),
            con_ron_declarations_checked: verdict.con_ron_declarations_checked(),
            leanchecker_paranoid_passed: verdict.leanchecker_paranoid_passed(),
            statement_checked_only: true,
        });
    }

    // Standalone Lean 4.35 core-prelude export: pin all permitted axioms AND Lean 4.35 byte-list/
    // string/logic prelude declarations against exact transitive Merkle digests BEFORE binding
    // 5 metadata defs + decoding exact byte list against real `.so` `PF_X` bytes, then replay live!
    let authorized_base = verify_standalone_export_axiom_and_prelude_pins(&dag, symbol_name)?;
    for (def_name, expected_hex) in [
        (OPTB_BINDING_DEF_SPEC_ID, encode_hex(&spec_id)),
        (OPTB_BINDING_DEF_CONTRACT_ID, encode_hex(&contract_id)),
        (OPTB_BINDING_DEF_ABI_ID, encode_hex(&abi_id)),
        (OPTB_BINDING_DEF_CANDIDATE_SSA, encode_hex(&cand_ssa_b3)),
        (OPTB_BINDING_DEF_ARTIFACT, encode_hex(&actual_slice_b3)),
    ] {
        verify_bound_string_def(&dag, def_name, &expected_hex)?;
    }

    let layout = if artifact_chunked {
        ByteListLayout::ChunkedListU8
    } else {
        ByteListLayout::FlatU8
    };
    let decoded = dag
        .decode_bytes_def_with_base(&artifact_def, layout, &authorized_base)
        .map_err(|e| {
            werr(
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                format!("symbol `{symbol_name}` artifact_def `{artifact_def}` decode failed ({}): {}", e.code, e.message),
            )
        })?;
    let decoded_b3 = *blake3::hash(&decoded).as_bytes();
    if decoded.len() != actual_slice_len || decoded_b3 != actual_slice_b3 {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            format!(
                "symbol `{symbol_name}` decoded artifact_def `{artifact_def}` ({} B, blake3 `{}`) != .so PF_X slice ({actual_slice_len} B, `{}`)",
                decoded.len(),
                encode_hex(&decoded_b3),
                encode_hex(&actual_slice_b3)
            ),
        ));
    }

    let (nan_checked, con_checked) = replay_raw_ndjson_pinned_triple_kernel(
        &raw_ndjson,
        dag.decl_count(),
        dag.top_level_decl_count(),
        kernels,
        timeout_ms,
        symbol_name,
    )?;

    Ok(SymbolLiveReplayVerdict {
        export_blake3: encode_hex(&actual_export_b3),
        target_theorem,
        nanoda_declarations_checked: nan_checked,
        con_ron_declarations_checked: con_checked,
        leanchecker_paranoid_passed: true,
        statement_checked_only: true,
    })
}

/// CLI argument parser + dispatcher for `noble-witness-check verify-package-so` (keeps `main.rs`
/// strictly under its bedrock LOC firewall).
pub fn run_verify_package_so_cli(rest: &[String]) -> Result<VerifiedPackageSoWitness, WitnessCheckError> {
    let value_flags = [
        "--so",
        "--manifest",
        "--lms-pubkey-hex",
        "--symbol",
        "--symbol-receipts",
        "--symbol-exports-dir",
        "--lean-bin",
        "--nanoda-bin",
        "--con-ron-bin",
        "--leanchecker-paranoid-bin",
        "--timeout-ms",
    ];
    let bool_flags = ["--require-replayed"];
    let mut seen_bool = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if value_flags.contains(&tok) {
            if idx.saturating_add(1) >= rest.len() {
                return Err(werr("E_USAGE", format!("verify-package-so: flag `{tok}` requires a value")));
            }
            idx = idx.saturating_add(2);
        } else if bool_flags.contains(&tok) {
            if !seen_bool.insert(tok) {
                return Err(werr("E_USAGE", format!("verify-package-so: duplicate flag `{tok}`")));
            }
            idx = idx.saturating_add(1);
        } else {
            return Err(werr("E_USAGE", format!("verify-package-so: unknown argument `{tok}`")));
        }
    }

    let opt = |flag: &str| cli_arg_val_checked(rest, flag).map_err(|e| werr("E_USAGE", e.message));
    let req = |flag: &str| opt(flag)?.ok_or_else(|| werr("E_USAGE", format!("verify-package-so requires {flag} <VALUE>")));

    let so_path = req("--so")?;
    let manifest_path = req("--manifest")?;
    let pubkey = parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?;
    let symbol = opt("--symbol")?;
    let sym_rcpts_path = opt("--symbol-receipts")?;
    let exports_dir_arg = opt("--symbol-exports-dir")?;
    let require_replayed = cli_has_flag(rest, "--require-replayed");
    let lean_bin = opt("--lean-bin")?.unwrap_or_else(|| DEFAULT_LEAN_BIN.to_string());
    let nanoda_bin = opt("--nanoda-bin")?.map(PathBuf::from);
    let con_ron_bin = opt("--con-ron-bin")?.map(PathBuf::from);
    let paranoid_bin = opt("--leanchecker-paranoid-bin")?.map(PathBuf::from);
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);

    let so_bytes = fs::read(&so_path)
        .map_err(|e| werr("E_IO", format!("failed reading .so `{so_path}`: {e}")))?;
    let raw_manifest = fs::read_to_string(&manifest_path)
        .map_err(|e| werr("E_IO", format!("failed reading manifest `{manifest_path}`: {e}")))?;
    let (sym_rcpts, default_exports_dir) = match sym_rcpts_path {
        Some(ref p) => {
            let text = fs::read_to_string(p)
                .map_err(|e| werr("E_IO", format!("failed reading symbol-receipts `{p}`: {e}")))?;
            let parent = Path::new(p).parent().filter(|d| !d.as_os_str().is_empty()).map(Path::to_path_buf);
            (Some(text), parent)
        }
        None => (None, None),
    };

    let replay_cfg = if require_replayed {
        Some(PackageSoLiveReplayConfig {
            symbol_exports_dir: exports_dir_arg.map(PathBuf::from).or(default_exports_dir),
            lean_bin: PathBuf::from(lean_bin),
            nanoda_bin,
            con_ron_bin,
            leanchecker_paranoid_bin: paranoid_bin,
            timeout_ms,
        })
    } else {
        None
    };

    verify_package_so_with_live_replay(
        &so_bytes,
        &raw_manifest,
        &pubkey,
        symbol.as_deref(),
        sym_rcpts.as_deref(),
        replay_cfg.as_ref(),
    )
}

