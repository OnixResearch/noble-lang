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
use std::io::{BufRead as _, BufReader, Read as _};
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
use noble_pcc::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;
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
use serde::{Deserialize, Serialize};

use crate::multisym_so::verify_package_so_with_live_replay;
use crate::package_so::VerifiedPackageSoWitness;
use crate::{decode_strict_hex_32, parse_lms_pubkey_hex, werr, WitnessCheckError};

/// A generic export statement was replayed through the pinned kernels. This is a diagnostic
/// statement check, never consumer proof authority: no consumer-built obligation was discharged.
pub const STATEMENT_CHECKED_UNADMITTED_STATUS: &str = "statement_checked_unadmitted";
pub const LIVE_OPTION_B_DUAL_KERNEL_MODE: &str = "live_option_b_dual_kernel_replayed";

const MAX_SYMBOL_EXPORT_BYTES: u64 = 128 * 1024 * 1024;
const MAX_DECODED_BYTES: usize = 1024 * 1024;
const MAX_DECODE_STEPS: usize = 4_000_000;
const MAX_DAG_LINES: usize = 4_000_000;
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

fn verify_explicit_kernel_bin(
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
// Exact Lean 4.35 NDJSON ExportDag Parser, Merkle Hasher & Byte-List Decoder
// ============================================================================

#[derive(Clone, Debug)]
enum NameSeg {
    Str(String),
    Num(u64),
}

#[derive(Clone, Debug)]
struct LevelEntry {
    digest: [u8; 32],
    nat_val: Option<u64>,
}

#[derive(Clone, Debug)]
enum DagExprKind {
    BVar(u64),
    Sort(u64),
    Const(u64),
    App(u64, u64),
    Lam(u64, u64),
    ForallE(u64, u64),
    LetE(u64, u64, u64),
    Proj(u64, u64, u64),
    NatVal(String),
    StrVal(String),
    MData(u64),
}

#[derive(Clone, Debug)]
struct DagExpr {
    digest: [u8; 32],
    kind: DagExprKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DagDeclKind {
    Axiom,
    Thm,
    Def,
    Other,
}

#[derive(Clone, Debug)]
struct DagDecl {
    kind: DagDeclKind,
    level_params_len: usize,
    type_expr: u64,
    value_expr: Option<u64>,
}

struct ParsedExportDag {
    name_strings: BTreeMap<u64, String>,
    levels: BTreeMap<u64, LevelEntry>,
    exprs: BTreeMap<u64, DagExpr>,
    decls: BTreeMap<String, DagDecl>,
    axioms: BTreeSet<String>,
    top_level_decl_count: usize,
}

fn hash_name_segs(segs: &[NameSeg], hasher: &mut blake3::Hasher) {
    hasher.update(&(segs.len() as u64).to_le_bytes());
    for seg in segs {
        match seg {
            NameSeg::Str(s) => {
                hasher.update(&[1u8]);
                hasher.update(&(s.len() as u64).to_le_bytes());
                hasher.update(s.as_bytes());
            }
            NameSeg::Num(n) => {
                hasher.update(&[2u8]);
                hasher.update(&n.to_le_bytes());
            }
        }
    }
}

fn format_name_segs(segs: &[NameSeg]) -> String {
    let mut out = String::new();
    for (i, seg) in segs.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        match seg {
            NameSeg::Str(s) => out.push_str(s),
            NameSeg::Num(n) => {
                out.push('#');
                out.push_str(&n.to_string());
            }
        }
    }
    out
}

#[derive(Clone)]
struct ByteEvalEnv {
    val_id: u64,
    val_env: Option<std::rc::Rc<ByteEvalEnv>>,
    parent: Option<std::rc::Rc<ByteEvalEnv>>,
}

type ByteEvalTerm = (u64, Option<std::rc::Rc<ByteEvalEnv>>);

impl ParsedExportDag {
    fn parse(raw_ndjson: &[u8]) -> Result<Self, WitnessCheckError> {
        let inv = |msg: String| werr("E_WITNESS_LIVE_REPLAY_FAILED", msg);
        if raw_ndjson.is_empty() {
            return Err(inv("Option B export NDJSON is empty".to_string()));
        }
        let mut names: BTreeMap<u64, Vec<NameSeg>> = BTreeMap::from([(0u64, Vec::new())]);
        let mut name_strings: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
        let mut zero_lvl_h = blake3::Hasher::new();
        zero_lvl_h.update(b"noble-pcc-optb-level/v1\0zero");
        let mut levels: BTreeMap<u64, LevelEntry> = BTreeMap::from([(
            0u64,
            LevelEntry { digest: *zero_lvl_h.finalize().as_bytes(), nat_val: Some(0) },
        )]);
        let mut exprs: BTreeMap<u64, DagExpr> = BTreeMap::new();
        let mut decls: BTreeMap<String, DagDecl> = BTreeMap::new();
        let mut axioms: BTreeSet<String> = BTreeSet::new();
        let mut top_level_decl_count = 0usize;
        let mut saw_meta = false;

        for (idx, line_res) in BufReader::new(raw_ndjson).lines().enumerate() {
            let line_no = idx.saturating_add(1);
            let line = line_res.map_err(|e| inv(format!("NDJSON read line {line_no}: {e}")))?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let item = parse_strict_json_object(trimmed)
                .map_err(|e| inv(format!("strict NDJSON line {line_no}: {e:?}")))?;
            let Some(map) = item.as_object() else {
                return Err(inv(format!("NDJSON line {line_no} is not an object")));
            };

            if let Some(meta) = map.get("meta") {
                if map.len() != 1 {
                    return Err(inv(format!("meta record at line {line_no} has extra keys")));
                }
                let ver = meta
                    .get("format")
                    .and_then(|f| f.get("version"))
                    .and_then(serde_json::Value::as_str)
                    .ok_or_else(|| inv(format!("meta record missing format.version at line {line_no}")))?;
                if ver.is_empty() {
                    return Err(inv(format!("empty meta.format.version at line {line_no}")));
                }
                saw_meta = true;
            } else if let Some(id) = map.get("in").and_then(serde_json::Value::as_u64) {
                if map.len() != 2 || names.contains_key(&id) {
                    return Err(inv(format!("malformed or duplicate `in` record {id} at line {line_no}")));
                }
                let segs = if let Some(p) = map.get("str") {
                    let pre = p.get("pre").and_then(serde_json::Value::as_u64)
                        .ok_or_else(|| inv(format!("missing `str.pre` at line {line_no}")))?;
                    let s = p.get("str").and_then(serde_json::Value::as_str)
                        .ok_or_else(|| inv(format!("missing `str.str` at line {line_no}")))?;
                    if s.is_empty() || s.contains('.') || s.bytes().any(|b| b < 0x20 || b == 0x7f) {
                        return Err(inv(format!("illegal name segment `{s}` at line {line_no}")));
                    }
                    let mut v = names.get(&pre)
                        .ok_or_else(|| inv(format!("dangling name prefix {pre} at line {line_no}")))?
                        .clone();
                    v.push(NameSeg::Str(s.to_string()));
                    v
                } else if let Some(p) = map.get("num") {
                    let pre = p.get("pre").and_then(serde_json::Value::as_u64)
                        .ok_or_else(|| inv(format!("missing `num.pre` at line {line_no}")))?;
                    let n = p.get("i").and_then(serde_json::Value::as_u64)
                        .ok_or_else(|| inv(format!("missing `num.i` at line {line_no}")))?;
                    let mut v = names.get(&pre)
                        .ok_or_else(|| inv(format!("dangling name prefix {pre} at line {line_no}")))?
                        .clone();
                    v.push(NameSeg::Num(n));
                    v
                } else {
                    return Err(inv(format!("unrecognized `in` record at line {line_no}")));
                };
                name_strings.insert(id, format_name_segs(&segs));
                names.insert(id, segs);
            } else if let Some(id) = map.get("il").and_then(serde_json::Value::as_u64) {
                if map.len() != 2 || levels.contains_key(&id) {
                    return Err(inv(format!("malformed or duplicate `il` record {id} at line {line_no}")));
                }
                let entry = if let Some(a) = map.get("succ").and_then(serde_json::Value::as_u64) {
                    let al = levels.get(&a).ok_or_else(|| inv(format!("dangling level {a} at line {line_no}")))?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0succ:");
                    h.update(&al.digest);
                    LevelEntry {
                        digest: *h.finalize().as_bytes(),
                        nat_val: al.nat_val.and_then(|v| v.checked_add(1)),
                    }
                } else if let Some(pair) = map.get("max").or_else(|| map.get("imax")).and_then(serde_json::Value::as_array) {
                    if pair.len() != 2 {
                        return Err(inv(format!("malformed max/imax level at line {line_no}")));
                    }
                    let a = pair[0].as_u64().ok_or_else(|| inv(format!("bad max[0] at line {line_no}")))?;
                    let b = pair[1].as_u64().ok_or_else(|| inv(format!("bad max[1] at line {line_no}")))?;
                    let al = levels.get(&a).ok_or_else(|| inv(format!("dangling level {a} at line {line_no}")))?;
                    let bl = levels.get(&b).ok_or_else(|| inv(format!("dangling level {b} at line {line_no}")))?;
                    let mut h = blake3::Hasher::new();
                    h.update(if map.contains_key("max") {
                        b"noble-pcc-optb-level/v1\0max:"
                    } else {
                        b"noble-pcc-optb-level/v1\0imax:"
                    });
                    h.update(&al.digest);
                    h.update(&bl.digest);
                    LevelEntry { digest: *h.finalize().as_bytes(), nat_val: None }
                } else if let Some(p) = map.get("param").and_then(serde_json::Value::as_u64) {
                    let segs = names.get(&p).ok_or_else(|| inv(format!("dangling param name {p} at line {line_no}")))?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0param:");
                    hash_name_segs(segs, &mut h);
                    LevelEntry { digest: *h.finalize().as_bytes(), nat_val: None }
                } else {
                    return Err(inv(format!("unrecognized `il` record at line {line_no}")));
                };
                levels.insert(id, entry);
            } else if let Some(id) = map.get("ie").and_then(serde_json::Value::as_u64) {
                if map.len() != 2 || exprs.contains_key(&id) {
                    return Err(inv(format!("malformed or duplicate `ie` record {id} at line {line_no}")));
                }
                if exprs.len() >= MAX_DAG_LINES {
                    return Err(inv(format!("expression table exceeds {MAX_DAG_LINES} at line {line_no}")));
                }
                let expr = parse_dag_expr(map, &names, &levels, &exprs, line_no)?;
                exprs.insert(id, expr);
            } else if map.len() == 1 {
                if let Some(ind) = map.get("inductive").and_then(serde_json::Value::as_object) {
                    if ind.get("isUnsafe").and_then(serde_json::Value::as_bool) == Some(true) {
                        return Err(inv(format!("unsafe inductive forbidden at line {line_no}")));
                    }
                    if ind.contains_key("types") || ind.contains_key("ctors") || ind.contains_key("recs") {
                        for arr_key in ["types", "ctors", "recs"] {
                            if let Some(arr) = ind.get(arr_key).and_then(serde_json::Value::as_array) {
                                for sub in arr {
                                    let (nm, d) = parse_decl_obj(sub, DagDeclKind::Other, DeclValuePolicy::Absent, &name_strings, line_no)?;
                                    if decls.insert(nm.clone(), d).is_some() {
                                        return Err(inv(format!("duplicate declaration `{nm}` at line {line_no}")));
                                    }
                                }
                            }
                        }
                    } else {
                        let (nm, d) = parse_decl_obj(
                            map.get("inductive").ok_or_else(|| inv("missing inductive".to_string()))?,
                            DagDeclKind::Other, DeclValuePolicy::Absent, &name_strings, line_no,
                        )?;
                        if decls.insert(nm.clone(), d).is_some() {
                            return Err(inv(format!("duplicate declaration `{nm}` at line {line_no}")));
                        }
                    }
                    top_level_decl_count = top_level_decl_count.saturating_add(1);
                } else {
                    let (key, val) = map.iter().next().ok_or_else(|| inv(format!("empty line {line_no}")))?;
                    let (dkind, val_policy) = match key.as_str() {
                        "axiom" => (DagDeclKind::Axiom, DeclValuePolicy::Absent),
                        "thm" => (DagDeclKind::Thm, DeclValuePolicy::Required),
                        "def" => (DagDeclKind::Def, DeclValuePolicy::RequiredSafeDef),
                        "opaque" => (DagDeclKind::Other, DeclValuePolicy::Required),
                        "quot" | "ctor" | "rec" => (DagDeclKind::Other, DeclValuePolicy::Absent),
                        other => return Err(inv(format!("unrecognized NDJSON record `{other}` at line {line_no}"))),
                    };
                    let (nm, d) = parse_decl_obj(val, dkind, val_policy, &name_strings, line_no)?;
                    if dkind == DagDeclKind::Axiom {
                        axioms.insert(nm.clone());
                    }
                    if decls.insert(nm.clone(), d).is_some() {
                        return Err(inv(format!("duplicate declaration `{nm}` at line {line_no}")));
                    }
                    top_level_decl_count = top_level_decl_count.saturating_add(1);
                }
            } else {
                return Err(inv(format!("unrecognized NDJSON record at line {line_no}")));
            }
        }

        if !saw_meta {
            return Err(inv("Option B export NDJSON missing meta.format.version".to_string()));
        }
        Ok(Self { name_strings, levels, exprs, decls, axioms, top_level_decl_count })
    }

    fn strip_mdata(&self, mut id: u64) -> Result<u64, WitnessCheckError> {
        for _ in 0..64 {
            match self.exprs.get(&id).map(|e| &e.kind) {
                Some(DagExprKind::MData(inner)) => id = *inner,
                Some(_) => return Ok(id),
                None => return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling expr id {id}"))),
            }
        }
        Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", "excessive mdata nesting"))
    }

    fn materialize_ast(&self, id: u64, depth: usize) -> Result<OptionBExprAst, WitnessCheckError> {
        if depth > MAX_AST_DEPTH {
            return Err(werr("E_WITNESS_LIVE_REPLAY_FAILED", "AST depth limit exceeded"));
        }
        let clean = self.strip_mdata(id)?;
        let expr = self.exprs.get(&clean).ok_or_else(|| {
            werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling expr id {clean}"))
        })?;
        let next_d = depth.saturating_add(1);
        match &expr.kind {
            DagExprKind::BVar(idx) => Ok(OptionBExprAst::BVar(*idx)),
            DagExprKind::Sort(lid) => {
                let n = self.levels.get(lid).and_then(|l| l.nat_val).ok_or_else(|| {
                    werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("non-concrete sort level {lid}"))
                })?;
                Ok(OptionBExprAst::Sort(n))
            }
            DagExprKind::Const(nid) => {
                let name = self.name_strings.get(nid).ok_or_else(|| {
                    werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling const name {nid}"))
                })?;
                Ok(OptionBExprAst::Const(name.clone()))
            }
            DagExprKind::App(f, a) => Ok(OptionBExprAst::app(
                self.materialize_ast(*f, next_d)?,
                self.materialize_ast(*a, next_d)?,
            )),
            DagExprKind::Lam(ty, body) => Ok(OptionBExprAst::Lam {
                ty: Box::new(self.materialize_ast(*ty, next_d)?),
                body: Box::new(self.materialize_ast(*body, next_d)?),
            }),
            DagExprKind::ForallE(ty, body) => Ok(OptionBExprAst::ForallE {
                ty: Box::new(self.materialize_ast(*ty, next_d)?),
                body: Box::new(self.materialize_ast(*body, next_d)?),
            }),
            DagExprKind::LetE(ty, val, body) => Ok(OptionBExprAst::LetE {
                ty: Box::new(self.materialize_ast(*ty, next_d)?),
                val: Box::new(self.materialize_ast(*val, next_d)?),
                body: Box::new(self.materialize_ast(*body, next_d)?),
            }),
            DagExprKind::Proj(tn, idx, st) => {
                let type_name = self.name_strings.get(tn).ok_or_else(|| {
                    werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling proj typeName {tn}"))
                })?.clone();
                Ok(OptionBExprAst::Proj {
                    type_name,
                    idx: *idx,
                    struct_expr: Box::new(self.materialize_ast(*st, next_d)?),
                })
            }
            DagExprKind::NatVal(s) => Ok(OptionBExprAst::NatVal(s.clone())),
            DagExprKind::StrVal(s) => Ok(OptionBExprAst::StrVal(s.clone())),
            DagExprKind::MData(inner) => self.materialize_ast(*inner, next_d),
        }
    }

    fn expr_references_const(&self, root_id: u64, target_const: &str) -> Result<bool, WitnessCheckError> {
        let mut stack = vec![root_id];
        let mut visited = BTreeSet::new();
        while let Some(raw) = stack.pop() {
            let id = self.strip_mdata(raw)?;
            if !visited.insert(id) {
                continue;
            }
            let expr = self.exprs.get(&id).ok_or_else(|| {
                werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling expr id {id}"))
            })?;
            match &expr.kind {
                DagExprKind::Const(nid) => {
                    if self.name_strings.get(nid).is_some_and(|s| s == target_const) {
                        return Ok(true);
                    }
                }
                DagExprKind::App(f, a) | DagExprKind::Lam(f, a) | DagExprKind::ForallE(f, a) => {
                    stack.push(*f);
                    stack.push(*a);
                }
                DagExprKind::LetE(t, v, b) => {
                    stack.push(*t);
                    stack.push(*v);
                    stack.push(*b);
                }
                DagExprKind::Proj(_, _, st) => stack.push(*st),
                DagExprKind::MData(inner) => stack.push(*inner),
                DagExprKind::BVar(_)
                | DagExprKind::Sort(_)
                | DagExprKind::NatVal(_)
                | DagExprKind::StrVal(_) => {}
            }
        }
        Ok(false)
    }

    fn resolve_lexical(
        &self,
        mut id: u64,
        mut env: Option<std::rc::Rc<ByteEvalEnv>>,
    ) -> Result<ByteEvalTerm, WitnessCheckError> {
        for _ in 0..=MAX_AST_DEPTH {
            id = self.strip_mdata(id)?;
            match self.exprs.get(&id).map(|e| &e.kind) {
                Some(DagExprKind::BVar(idx)) => {
                    let mut steps = usize::try_from(*idx).map_err(|_| {
                        werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "BVar index overflow")
                    })?;
                    let mut cur = env.as_ref();
                    while steps > 0 {
                        cur = cur.and_then(|n| n.parent.as_ref());
                        steps = steps.saturating_sub(1);
                    }
                    let node = cur.ok_or_else(|| {
                        werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("unbound BVar({idx}) in byte list"))
                    })?;
                    id = node.val_id;
                    env = node.val_env.clone();
                }
                Some(DagExprKind::LetE(_, val_id, body_id)) => {
                    let next_env = std::rc::Rc::new(ByteEvalEnv {
                        val_id: *val_id,
                        val_env: env.clone(),
                        parent: env,
                    });
                    id = *body_id;
                    env = Some(next_env);
                }
                Some(DagExprKind::MData(inner)) => {
                    id = *inner;
                }
                Some(
                    DagExprKind::Sort(_)
                    | DagExprKind::Const(_)
                    | DagExprKind::App(_, _)
                    | DagExprKind::Lam(_, _)
                    | DagExprKind::ForallE(_, _)
                    | DagExprKind::Proj(_, _, _)
                    | DagExprKind::NatVal(_)
                    | DagExprKind::StrVal(_),
                )
                | None => return Ok((id, env)),
            }
        }
        Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "lexical resolution depth exceeded"))
    }

    fn collect_app_spine(
        &self,
        mut id: u64,
        mut env: Option<std::rc::Rc<ByteEvalEnv>>,
    ) -> Result<(u64, Vec<ByteEvalTerm>), WitnessCheckError> {
        let mut args = Vec::with_capacity(MAX_AST_DEPTH.saturating_add(1));
        for _ in 0..=MAX_AST_DEPTH {
            (id, env) = self.resolve_lexical(id, env)?;
            if let Some(DagExpr { digest: _, kind: DagExprKind::App(f, a) }) = self.exprs.get(&id) {
                args.push((*a, env.clone()));
                id = *f;
            } else {
                args.reverse();
                return Ok((id, args));
            }
        }
        Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "App spine depth exceeded"))
    }

    fn const_name(&self, id: u64) -> Option<&str> {
        let clean = self.strip_mdata(id).ok()?;
        match self.exprs.get(&clean)?.kind {
            DagExprKind::Const(nid) => self.name_strings.get(&nid).map(String::as_str),
            DagExprKind::BVar(_)
            | DagExprKind::Sort(_)
            | DagExprKind::App(_, _)
            | DagExprKind::Lam(_, _)
            | DagExprKind::ForallE(_, _)
            | DagExprKind::LetE(_, _, _)
            | DagExprKind::Proj(_, _, _)
            | DagExprKind::NatVal(_)
            | DagExprKind::StrVal(_)
            | DagExprKind::MData(_) => None,
        }
    }

    fn resolve_zero_arg_const(&self, term: &ByteEvalTerm) -> Result<&str, WitnessCheckError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if !args.is_empty() {
            return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "expected zero-arg constant in byte list"));
        }
        self.const_name(head).ok_or_else(|| {
            werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("expected constant at expr {head}"))
        })
    }

    fn verify_bound_string_def(&self, def_name: &str, expected: &str) -> Result<(), WitnessCheckError> {
        let Some(decl) = self.decls.get(def_name).filter(|d| d.kind == DagDeclKind::Def) else {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                format!("Option B export missing bound string def `{def_name}`"),
            ));
        };
        if decl.level_params_len != 0 {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                format!("bound string def `{def_name}` must have empty levelParams"),
            ));
        }
        if self.const_name(decl.type_expr) != Some("String") {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                format!("bound string def `{def_name}` must have type `String`"),
            ));
        }
        let val_id = decl.value_expr.ok_or_else(|| {
            werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("bound string def `{def_name}` has no value"))
        })?;
        let clean_val = self.strip_mdata(val_id)?;
        match self.exprs.get(&clean_val).map(|e| &e.kind) {
            Some(DagExprKind::StrVal(s)) if s == expected => Ok(()),
            Some(DagExprKind::StrVal(s)) => Err(werr(
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                format!("bound string def `{def_name}` = `{s}` != expected `{expected}`"),
            )),
            Some(
                DagExprKind::BVar(_)
                | DagExprKind::Sort(_)
                | DagExprKind::Const(_)
                | DagExprKind::App(_, _)
                | DagExprKind::Lam(_, _)
                | DagExprKind::ForallE(_, _)
                | DagExprKind::LetE(_, _, _)
                | DagExprKind::Proj(_, _, _)
                | DagExprKind::NatVal(_)
                | DagExprKind::MData(_),
            )
            | None => Err(werr(
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                format!("bound string def `{def_name}` is not a literal String"),
            )),
        }
    }

    fn decode_exact_nat_lit(&self, term: &ByteEvalTerm) -> Result<String, WitnessCheckError> {
        let (clean, _) = self.resolve_lexical(term.0, term.1.clone())?;
        match self.exprs.get(&clean).map(|e| &e.kind) {
            Some(DagExprKind::NatVal(s)) => Ok(s.clone()),
            Some(DagExprKind::Const(nid)) if self.name_strings.get(nid).map(String::as_str) == Some("Nat.zero") => {
                Ok("0".to_string())
            }
            Some(
                DagExprKind::BVar(_)
                | DagExprKind::Sort(_)
                | DagExprKind::Const(_)
                | DagExprKind::App(_, _)
                | DagExprKind::Lam(_, _)
                | DagExprKind::ForallE(_, _)
                | DagExprKind::LetE(_, _, _)
                | DagExprKind::Proj(_, _, _)
                | DagExprKind::StrVal(_)
                | DagExprKind::MData(_),
            )
            | None => Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("expected Nat literal at expr {clean}"))),
        }
    }

    fn verify_bitvec_width_8(&self, term: &ByteEvalTerm) -> Result<(), WitnessCheckError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if args.is_empty() {
            if let Some(DagExpr {
                digest: _,
                kind: DagExprKind::NatVal(s),
            }) = self.exprs.get(&head)
            {
                if s == "8" {
                    return Ok(());
                }
            }
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                format!("BitVec.ofNat width must be exact literal 8 (expr {head})"),
            ));
        }
        if args.len() == 3 && self.const_name(head) == Some("OfNat.ofNat") {
            let ty_nm = self.resolve_zero_arg_const(&args[0])?;
            if ty_nm != "Nat" {
                return Err(werr(
                    "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                    format!("BitVec.ofNat width OfNat target must be `Nat`, found `{ty_nm}`"),
                ));
            }
            let lit_str = self.decode_exact_nat_lit(&args[1])?;
            let (inst_head, inst_args) = self.collect_app_spine(args[2].0, args[2].1.clone())?;
            if self.const_name(inst_head) == Some("instOfNatNat")
                && inst_args.len() == 1
                && lit_str == "8"
                && self.decode_exact_nat_lit(&inst_args[0])? == "8"
            {
                return Ok(());
            }
        }
        Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            "BitVec.ofNat width argument must be exact 8",
        ))
    }

    fn decode_u8_expr(&self, term: ByteEvalTerm) -> Result<u8, WitnessCheckError> {
        let mut cur = term;
        for _ in 0..64 {
            cur = self.resolve_lexical(cur.0, cur.1)?;
            if let Some(DagExpr { digest: _, kind: DagExprKind::NatVal(s) }) = self.exprs.get(&cur.0) {
                return s.parse::<u8>().map_err(|_| {
                    werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("byte literal `{s}` out of u8 range"))
                });
            }
            let (head, args) = self.collect_app_spine(cur.0, cur.1)?;
            let Some(nm) = self.const_name(head) else { break; };
            if nm == "OfNat.ofNat" && args.len() == 3 {
                let ty_nm = self.resolve_zero_arg_const(&args[0])?;
                let expected_inst = match ty_nm {
                    "UInt8" => "UInt8.instOfNat",
                    "Nat" => "instOfNatNat",
                    other => {
                        return Err(werr(
                            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                            format!("unsupported OfNat target type `{other}` in byte literal"),
                        ));
                    }
                };
                let lit_str = self.decode_exact_nat_lit(&args[1])?;
                let (inst_head, inst_args) = self.collect_app_spine(args[2].0, args[2].1.clone())?;
                if self.const_name(inst_head) != Some(expected_inst) || inst_args.len() != 1 {
                    return Err(werr(
                        "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                        format!("non-canonical OfNat instance in byte literal (expected `{expected_inst}`)"),
                    ));
                }
                let inst_lit = self.decode_exact_nat_lit(&inst_args[0])?;
                if inst_lit != lit_str {
                    return Err(werr(
                        "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                        format!("OfNat instance literal `{inst_lit}` != `{lit_str}`"),
                    ));
                }
                cur = args[1].clone();
                continue;
            }
            if (nm == "UInt8.ofNat" || nm == "UInt8.ofBitVec") && args.len() == 1 {
                cur = args[0].clone();
                continue;
            }
            if nm == "BitVec.ofNat" && args.len() == 2 {
                self.verify_bitvec_width_8(&args[0])?;
                cur = args[1].clone();
                continue;
            }
            if nm == "Nat.zero" && args.is_empty() {
                return Ok(0);
            }
            if args.is_empty() {
                if let Some(def) = self.decls.get(nm).filter(|d| d.kind == DagDeclKind::Def && d.level_params_len == 0) {
                    if let Some(v) = def.value_expr {
                        cur = (v, None);
                        continue;
                    }
                }
            }
            break;
        }
        Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("unable to decode UInt8 literal from expr {}", cur.0)))
    }

    fn verify_list_u8_type(&self, ty_id: u64, is_chunked: bool) -> Result<(), WitnessCheckError> {
        let (head, args) = self.collect_app_spine(ty_id, None)?;
        if self.const_name(head) != Some("List") || args.len() != 1 {
            return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "artifact_def type must be `List UInt8` or `List (List UInt8)`"));
        }
        if is_chunked {
            self.verify_list_u8_type(args[0].0, false)
        } else if self.resolve_zero_arg_const(&args[0])? == "UInt8" {
            Ok(())
        } else {
            Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "artifact_def element type must be `UInt8`"))
        }
    }

    fn decode_bytes_expr(&self, root_id: u64, is_chunked: bool) -> Result<Vec<u8>, WitnessCheckError> {
        let mut out = Vec::new();
        let mut stack: Vec<(u64, Option<std::rc::Rc<ByteEvalEnv>>, bool)> = vec![(root_id, None, is_chunked)];
        let mut steps = 0usize;
        while let Some((raw_id, raw_env, chunked)) = stack.pop() {
            steps = steps.saturating_add(1);
            if steps > MAX_DECODE_STEPS {
                return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "byte-list decode step cap exceeded"));
            }
            let (head, args) = self.collect_app_spine(raw_id, raw_env)?;
            let Some(nm) = self.const_name(head) else {
                return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("non-const head in byte list at expr {head}")));
            };
            match (nm, args.len()) {
                ("List.nil", 1) => {}
                ("List.cons", 3) => {
                    stack.push((args[2].0, args[2].1.clone(), chunked));
                    if chunked {
                        stack.push((args[1].0, args[1].1.clone(), false));
                    } else {
                        if out.len() >= MAX_DECODED_BYTES {
                            return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "decoded byte list exceeds 1 MiB cap"));
                        }
                        out.push(self.decode_u8_expr(args[1].clone())?);
                    }
                }
                ("List.flatten", 2) if !chunked => {
                    stack.push((args[1].0, args[1].1.clone(), true));
                }
                ("List.append", 3) => {
                    stack.push((args[2].0, args[2].1.clone(), chunked));
                    stack.push((args[1].0, args[1].1.clone(), chunked));
                }
                ("HAppend.hAppend", 6) => {
                    let (inst_head, inst_args) = self.collect_app_spine(args[3].0, args[3].1.clone())?;
                    if self.const_name(inst_head) != Some("instHAppendOfAppend") || inst_args.len() != 2 {
                        return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "non-canonical HAppend instance in byte list"));
                    }
                    let (la_head, la_args) = self.collect_app_spine(inst_args[1].0, inst_args[1].1.clone())?;
                    if self.const_name(la_head) != Some("List.instAppend") || la_args.len() != 1 {
                        return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", "non-canonical Append instance in byte list"));
                    }
                    stack.push((args[5].0, args[5].1.clone(), chunked));
                    stack.push((args[4].0, args[4].1.clone(), chunked));
                }
                (_, 0) => {
                    let Some(def) = self.decls.get(nm).filter(|d| d.kind == DagDeclKind::Def && d.level_params_len == 0) else {
                        return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("unexpected constant `{nm}` in byte list")));
                    };
                    self.verify_list_u8_type(def.type_expr, chunked)?;
                    let v = def.value_expr.ok_or_else(|| {
                        werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("byte-list helper def `{nm}` has no value"))
                    })?;
                    stack.push((v, None, chunked));
                }
                (other, arity) => {
                    return Err(werr(
                        "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
                        format!("unsupported byte-list constructor `{other}` (arity {arity})"),
                    ));
                }
            }
        }
        Ok(out)
    }

    fn has_protected_noble_decls(&self) -> bool {
        let base = OptionBPinnedBaseClosure::compiled_in_store_world();
        let prefixes = base.protected_namespace_prefixes();
        self.decls.keys().any(|name| {
            prefixes.iter().any(|p| {
                let trimmed = p.trim_end_matches('.');
                name == trimmed || name.starts_with(&format!("{trimmed}."))
            })
        })
    }
}

fn parse_dag_expr(
    map: &serde_json::Map<String, serde_json::Value>,
    names: &BTreeMap<u64, Vec<NameSeg>>,
    levels: &BTreeMap<u64, LevelEntry>,
    exprs: &BTreeMap<u64, DagExpr>,
    line_no: usize,
) -> Result<DagExpr, WitnessCheckError> {
    let inv = |msg: String| werr("E_WITNESS_LIVE_REPLAY_FAILED", msg);
    if let Some(v) = map.get("bvar").and_then(serde_json::Value::as_u64) {
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-expr/v2\0bvar:");
        h.update(&v.to_le_bytes());
        return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind: DagExprKind::BVar(v) });
    }
    if let Some(lid) = map.get("sort").and_then(serde_json::Value::as_u64) {
        let lh = levels.get(&lid).ok_or_else(|| inv(format!("dangling sort level {lid} at line {line_no}")))?.digest;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-expr/v2\0sort:");
        h.update(&lh);
        return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind: DagExprKind::Sort(lid) });
    }
    if let Some(c) = map.get("const").and_then(serde_json::Value::as_object) {
        let nid = c.get("name").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.const` name at line {line_no}")))?;
        let us = c.get("us").and_then(serde_json::Value::as_array)
            .ok_or_else(|| inv(format!("malformed `ie.const` us at line {line_no}")))?;
        let segs = names.get(&nid).ok_or_else(|| inv(format!("dangling const name {nid} at line {line_no}")))?;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-expr/v2\0const:");
        hash_name_segs(segs, &mut h);
        h.update(&(us.len() as u64).to_le_bytes());
        for uval in us {
            let u = uval.as_u64().ok_or_else(|| inv(format!("bad level in `ie.const` at line {line_no}")))?;
            let lh = levels.get(&u).ok_or_else(|| inv(format!("dangling level {u} at line {line_no}")))?.digest;
            h.update(&lh);
        }
        return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind: DagExprKind::Const(nid) });
    }
    for (key, k0, k1, dom) in [
        ("app", "fn", "arg", b"noble-pcc-optb-expr/v2\0app:" as &[u8]),
        ("lam", "type", "body", b"noble-pcc-optb-expr/v2\0lam:" as &[u8]),
        ("forallE", "type", "body", b"noble-pcc-optb-expr/v2\0forall:" as &[u8]),
    ] {
        if let Some(obj) = map.get(key).and_then(serde_json::Value::as_object) {
            let x = obj.get(k0).and_then(serde_json::Value::as_u64)
                .ok_or_else(|| inv(format!("malformed `ie.{key}.{k0}` at line {line_no}")))?;
            let y = obj.get(k1).and_then(serde_json::Value::as_u64)
                .ok_or_else(|| inv(format!("malformed `ie.{key}.{k1}` at line {line_no}")))?;
            let xh = exprs.get(&x).ok_or_else(|| inv(format!("dangling expr {x} at line {line_no}")))?.digest;
            let yh = exprs.get(&y).ok_or_else(|| inv(format!("dangling expr {y} at line {line_no}")))?.digest;
            let mut h = blake3::Hasher::new();
            h.update(dom);
            h.update(&xh);
            h.update(&yh);
            let kind = match key {
                "app" => DagExprKind::App(x, y),
                "lam" => DagExprKind::Lam(x, y),
                _ => DagExprKind::ForallE(x, y),
            };
            return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind });
        }
    }
    if let Some(obj) = map.get("letE").and_then(serde_json::Value::as_object) {
        let t = obj.get("type").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.letE.type` at line {line_no}")))?;
        let v = obj.get("value").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.letE.value` at line {line_no}")))?;
        let b = obj.get("body").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.letE.body` at line {line_no}")))?;
        let th = exprs.get(&t).ok_or_else(|| inv(format!("dangling expr {t} at line {line_no}")))?.digest;
        let vh = exprs.get(&v).ok_or_else(|| inv(format!("dangling expr {v} at line {line_no}")))?.digest;
        let bh = exprs.get(&b).ok_or_else(|| inv(format!("dangling expr {b} at line {line_no}")))?.digest;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-expr/v2\0let:");
        h.update(&th);
        h.update(&vh);
        h.update(&bh);
        return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind: DagExprKind::LetE(t, v, b) });
    }
    if let Some(obj) = map.get("proj").and_then(serde_json::Value::as_object) {
        let tn = obj.get("typeName").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.proj.typeName` at line {line_no}")))?;
        let pidx = obj.get("idx").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.proj.idx` at line {line_no}")))?;
        let sid = obj.get("struct").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.proj.struct` at line {line_no}")))?;
        let segs = names.get(&tn).ok_or_else(|| inv(format!("dangling proj name {tn} at line {line_no}")))?;
        let sh = exprs.get(&sid).ok_or_else(|| inv(format!("dangling expr {sid} at line {line_no}")))?.digest;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-expr/v2\0proj:");
        hash_name_segs(segs, &mut h);
        h.update(&pidx.to_le_bytes());
        h.update(&sh);
        return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind: DagExprKind::Proj(tn, pidx, sid) });
    }
    if let Some(s) = map.get("natVal").and_then(serde_json::Value::as_str) {
        if s.is_empty()
            || !s.bytes().all(|b| b.is_ascii_digit())
            || (s.len() > 1 && s.starts_with('0'))
        {
            return Err(inv(format!("non-canonical `ie.natVal` `{s}` at line {line_no}")));
        }
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-expr/v2\0nat:");
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
        return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind: DagExprKind::NatVal(s.to_string()) });
    }
    if let Some(s) = map.get("strVal").and_then(serde_json::Value::as_str) {
        let mut h = blake3::Hasher::new();
        h.update(b"noble-pcc-optb-expr/v2\0str:");
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
        return Ok(DagExpr { digest: *h.finalize().as_bytes(), kind: DagExprKind::StrVal(s.to_string()) });
    }
    if let Some(obj) = map.get("mdata").and_then(serde_json::Value::as_object) {
        let inner = obj.get("expr").and_then(serde_json::Value::as_u64)
            .ok_or_else(|| inv(format!("malformed `ie.mdata` at line {line_no}")))?;
        let ih = exprs.get(&inner).ok_or_else(|| inv(format!("dangling expr {inner} at line {line_no}")))?.digest;
        return Ok(DagExpr { digest: ih, kind: DagExprKind::MData(inner) });
    }
    Err(inv(format!("unrecognized `ie` expression at line {line_no}")))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DeclValuePolicy {
    Absent,
    Required,
    RequiredSafeDef,
}

fn parse_decl_obj(
    val: &serde_json::Value,
    kind: DagDeclKind,
    val_policy: DeclValuePolicy,
    name_strings: &BTreeMap<u64, String>,
    line_no: usize,
) -> Result<(String, DagDecl), WitnessCheckError> {
    let inv = |msg: String| werr("E_WITNESS_LIVE_REPLAY_FAILED", msg);
    let obj = val.as_object().ok_or_else(|| inv(format!("decl record not an object at line {line_no}")))?;
    if val_policy == DeclValuePolicy::RequiredSafeDef {
        let safety = obj.get("safety").and_then(serde_json::Value::as_str)
            .ok_or_else(|| inv(format!("def missing `safety` at line {line_no}")))?;
        if safety != "safe" {
            return Err(inv(format!("non-safe def (`{safety}`) forbidden at line {line_no}")));
        }
    }
    if obj.get("isUnsafe").and_then(serde_json::Value::as_bool) == Some(true) {
        return Err(inv(format!("isUnsafe=true declaration forbidden at line {line_no}")));
    }
    let nid = obj.get("name").and_then(serde_json::Value::as_u64)
        .ok_or_else(|| inv(format!("decl missing `name` at line {line_no}")))?;
    let name = name_strings.get(&nid)
        .ok_or_else(|| inv(format!("dangling decl name {nid} at line {line_no}")))?
        .clone();
    let type_expr = obj.get("type").and_then(serde_json::Value::as_u64)
        .ok_or_else(|| inv(format!("decl `{name}` missing `type` at line {line_no}")))?;
    let level_params_len = obj.get("levelParams").and_then(serde_json::Value::as_array)
        .ok_or_else(|| inv(format!("decl `{name}` missing `levelParams` at line {line_no}")))?
        .len();
    let value_expr = match val_policy {
        DeclValuePolicy::Absent => None,
        DeclValuePolicy::Required | DeclValuePolicy::RequiredSafeDef => Some(
            obj.get("value").and_then(serde_json::Value::as_u64)
                .ok_or_else(|| inv(format!("decl `{name}` missing `value` at line {line_no}")))?,
        ),
    };
    Ok((name, DagDecl { kind, level_params_len, type_expr, value_expr }))
}

/// Compute the canonical `noble-pcc-optb-expr/v2` BLAKE3 Merkle digest of `target_theorem`'s
/// type AST directly from raw Option B NDJSON export bytes.
pub fn compute_optb_theorem_ast_blake3_from_ndjson(
    raw_ndjson: &[u8],
    target_theorem: &str,
) -> Result<[u8; 32], WitnessCheckError> {
    let dag = ParsedExportDag::parse(raw_ndjson)?;
    let thm = dag.decls.get(target_theorem)
        .filter(|d| d.kind == DagDeclKind::Thm)
        .ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("theorem `{target_theorem}` missing from NDJSON")))?;
    let expr = dag.exprs.get(&thm.type_expr)
        .ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("dangling theorem type expr {}", thm.type_expr)))?;
    Ok(expr.digest)
}

// ============================================================================
// Pinned Live Subprocess Execution (`nanoda_bin` 8 MiB + `con-ron` + `paranoid`)
// ============================================================================

struct PrivateSandboxDir {
    path: PathBuf,
}

impl PrivateSandboxDir {
    fn create(prefix: &str) -> Result<Self, WitnessCheckError> {
        let base = Path::new("/tmp");
        let path = create_unique_private_sandbox_root(base, prefix)
            .map_err(|e| werr("E_WITNESS_LIVE_REPLAY_FAILED", format!("failed creating private replay sandbox: {e}")))?;
        Ok(Self { path })
    }
    fn path(&self) -> &Path { &self.path }
}

impl Drop for PrivateSandboxDir {
    fn drop(&mut self) {
        if let Err(_err) = fs::remove_dir_all(&self.path) {}
    }
}

struct CmdOutcome {
    exit_code: Option<i32>,
    stdout: String,
    stderr: String,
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

fn run_pinned_subprocess(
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

fn parse_con_ron_count(stdout: &str, stderr: &str) -> Result<usize, WitnessCheckError> {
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
/// 1. Parses through `noble_verify_core::option_b_dag::ExportDag::parse_ndjson`.
/// 2. Verifies EVERY declared axiom against `NOSTD_PINNED_PERMITTED_AXIOM_PINS`.
/// 3. Verifies EVERY Lean 4.35 core prelude byte-list/string/logic declaration present in the
///    export against its exact Lean 4.35 transitive Merkle digest pin.
fn verify_standalone_export_axiom_and_prelude_pins(
    raw_ndjson: &[u8],
    symbol_name: &str,
) -> Result<(), WitnessCheckError> {
    use noble_verify_core::option_b_dag::{
        decode_hex32_strict, ExportDag, NOSTD_PINNED_PERMITTED_AXIOM_PINS,
    };

    let nostd_dag = ExportDag::parse_ndjson(raw_ndjson, MAX_SYMBOL_EXPORT_BYTES as usize)
        .map_err(|e| {
            werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!("symbol `{symbol_name}` standalone ExportDag parse failed ({}): {}", e.code, e.message),
            )
        })?;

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
    }

    Ok(())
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

    let dag = ParsedExportDag::parse(&raw_ndjson)?;
    for ax in &dag.axioms {
        if ax == "sorryAx" || !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(werr(
                "E_WITNESS_LIVE_REPLAY_FAILED",
                format!("symbol `{symbol_name}` Option B export declares forbidden axiom `{ax}`"),
            ));
        }
    }

    let Some(thm) = dag.decls.get(&target_theorem).filter(|d| d.kind == DagDeclKind::Thm) else {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("symbol `{symbol_name}` target theorem `{target_theorem}` missing from Option B export"),
        ));
    };
    if thm.level_params_len != 0 {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("symbol `{symbol_name}` target theorem `{target_theorem}` has non-empty levelParams"),
        ));
    }
    if !dag.expr_references_const(thm.type_expr, &artifact_def)? {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_FAILED",
            format!("symbol `{symbol_name}` theorem `{target_theorem}` does not reference artifact_def `{artifact_def}`"),
        ));
    }
    let actual_thm_ast_b3 = dag.exprs.get(&thm.type_expr)
        .ok_or_else(|| werr("E_WITNESS_LIVE_REPLAY_FAILED", "dangling theorem type expr"))?
        .digest;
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
    if dag.has_protected_noble_decls() {
        let expected_prop = dag.materialize_ast(thm.type_expr, 0)?;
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
    verify_standalone_export_axiom_and_prelude_pins(&raw_ndjson, symbol_name)?;
    for (def_name, expected_hex) in [
        (OPTB_BINDING_DEF_SPEC_ID, encode_hex(&spec_id)),
        (OPTB_BINDING_DEF_CONTRACT_ID, encode_hex(&contract_id)),
        (OPTB_BINDING_DEF_ABI_ID, encode_hex(&abi_id)),
        (OPTB_BINDING_DEF_CANDIDATE_SSA, encode_hex(&cand_ssa_b3)),
        (OPTB_BINDING_DEF_ARTIFACT, encode_hex(&actual_slice_b3)),
    ] {
        dag.verify_bound_string_def(def_name, &expected_hex)?;
    }

    let Some(art_decl) = dag.decls.get(&artifact_def).filter(|d| d.kind == DagDeclKind::Def) else {
        return Err(werr(
            "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH",
            format!("symbol `{symbol_name}` artifact_def `{artifact_def}` missing from Option B export"),
        ));
    };
    if art_decl.level_params_len != 0 {
        return Err(werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("artifact_def `{artifact_def}` has levelParams")));
    }
    dag.verify_list_u8_type(art_decl.type_expr, artifact_chunked)?;
    let art_val_id = art_decl.value_expr.ok_or_else(|| {
        werr("E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH", format!("artifact_def `{artifact_def}` has no value"))
    })?;
    let decoded = dag.decode_bytes_expr(art_val_id, artifact_chunked)?;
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
        dag.decls.len(),
        dag.top_level_decl_count,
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

#[cfg(test)]
mod tests {
    use super::{UntrustedSidecarBinding, UntrustedSymbolOptionBExport};

    #[test]
    fn option_b_export_and_sidecar_reject_omitted_artifact_chunked() {
        let missing_export = serde_json::json!({
            "ndjson_path": "sym.ndjson",
            "target_theorem": "thm",
            "artifact_def": "bytes",
            "candidate_ssa_blake3": "00".repeat(32),
        });
        assert!(
            serde_json::from_value::<UntrustedSymbolOptionBExport>(missing_export).is_err(),
            "omitting artifact_chunked in UntrustedSymbolOptionBExport MUST fail closed"
        );

        let missing_sidecar = serde_json::json!({
            "target_theorem": "thm",
            "artifact_def": "bytes",
            "candidate_ssa_blake3": "00".repeat(32),
        });
        assert!(
            serde_json::from_value::<UntrustedSidecarBinding>(missing_sidecar).is_err(),
            "omitting artifact_chunked in UntrustedSidecarBinding MUST fail closed"
        );
    }

    #[test]
    fn p1_6_standalone_rejects_forged_propext_forged_prelude_and_leading_zero_natval() {
        // 1. Forged `axiom propext : False` in standalone mode MUST fail closed.
        let forged_propext = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n",
            "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}\n"
        );
        let err = super::verify_standalone_export_axiom_and_prelude_pins(
            forged_propext.as_bytes(),
            "sym_forged_propext",
        )
        .expect_err("forged `axiom propext : False` MUST fail closed in standalone mode");
        assert_eq!(err.code, "E_WITNESS_LIVE_REPLAY_FAILED");
        assert!(err.message.contains("forged axiom `propext`"));

        // 2. Forged `UInt8` prelude declaration in standalone mode MUST fail closed.
        let forged_uint8 = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"UInt8\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n"
        );
        let err_u8 = super::verify_standalone_export_axiom_and_prelude_pins(
            forged_uint8.as_bytes(),
            "sym_forged_uint8",
        )
        .expect_err("forged `UInt8` prelude decl MUST fail closed in standalone mode");
        assert_eq!(err_u8.code, "E_WITNESS_LIVE_REPLAY_FAILED");
        assert!(err_u8.message.contains("forged Lean 4.35 prelude decl `UInt8`"));

        // 3. Leading-zero `natVal` ("00", "01") MUST fail closed in ParsedExportDag::parse.
        for bad_nat in ["00", "01"] {
            let ndjson = format!(
                "{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n{{\"ie\":0,\"natVal\":\"{bad_nat}\"}}\n"
            );
            let err_nat = match super::ParsedExportDag::parse(ndjson.as_bytes()) {
                Err(err) => err,
                Ok(_) => panic!("leading-zero natVal `{bad_nat}` MUST fail closed"),
            };
            assert_eq!(err_nat.code, "E_WITNESS_LIVE_REPLAY_FAILED");
        }
    }

    #[test]
    fn r2_p0_5_standalone_rejects_forged_list_append_and_non_u8_bitvec_width() {
        // 1. Forged `def List.append := List.nil` in standalone export MUST be rejected by prelude pin.
        let forged_list_append = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"List\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"append\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"def\":{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"opaque\",\"safety\":\"safe\"}}\n"
        );
        let err = super::verify_standalone_export_axiom_and_prelude_pins(
            forged_list_append.as_bytes(),
            "sym_forged_list_append",
        )
        .expect_err("forged `def List.append` MUST fail closed in standalone replay");
        assert_eq!(err.code, "E_WITNESS_LIVE_REPLAY_FAILED");
        assert!(
            err.message.contains("forged Lean 4.35 prelude decl `List.append`"),
            "unexpected err: {}",
            err.message
        );

        // 2. Also verify all 5 other newly pinned prelude operators reject forged defs.
        for (parent, leaf, full) in [
            ("List", "flatten", "List.flatten"),
            ("HAppend", "hAppend", "HAppend.hAppend"),
            ("", "instHAppendOfAppend", "instHAppendOfAppend"),
            ("List", "instAppend", "List.instAppend"),
            ("BitVec", "ofNat", "BitVec.ofNat"),
        ] {
            let ndjson = if parent.is_empty() {
                format!(
                    "{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n\
                     {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{leaf}\"}}}}\n\
                     {{\"ie\":0,\"sort\":0}}\n\
                     {{\"def\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"opaque\",\"safety\":\"safe\"}}}}\n"
                )
            } else {
                format!(
                    "{{\"meta\":{{\"format\":{{\"version\":\"3.1.0\"}}}}}}\n\
                     {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{parent}\"}}}}\n\
                     {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"{leaf}\"}}}}\n\
                     {{\"ie\":0,\"sort\":0}}\n\
                     {{\"def\":{{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"opaque\",\"safety\":\"safe\"}}}}\n"
                )
            };
            let e = super::verify_standalone_export_axiom_and_prelude_pins(ndjson.as_bytes(), "sym_forged")
                .expect_err(&format!("forged `{full}` MUST fail closed"));
            assert_eq!(e.code, "E_WITNESS_LIVE_REPLAY_FAILED");
            assert!(
                e.message.contains(&format!("forged Lean 4.35 prelude decl `{full}`")),
                "unexpected err for {full}: {}",
                e.message
            );
        }

        // 3. `BitVec.ofNat` with bitwidth != 8 (e.g., 16) MUST fail closed in `decode_u8_expr`,
        //    while exact bitwidth 8 succeeds.
        let bv_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BitVec\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"ofNat\"}}\n",
            "{\"ie\":0,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"ie\":1,\"natVal\":\"8\"}\n",
            "{\"ie\":2,\"natVal\":\"16\"}\n",
            "{\"ie\":3,\"natVal\":\"42\"}\n",
            "{\"ie\":4,\"app\":{\"fn\":0,\"arg\":1}}\n",
            "{\"ie\":5,\"app\":{\"fn\":4,\"arg\":3}}\n",
            "{\"ie\":6,\"app\":{\"fn\":0,\"arg\":2}}\n",
            "{\"ie\":7,\"app\":{\"fn\":6,\"arg\":3}}\n"
        );
        let dag = super::ParsedExportDag::parse(bv_ndjson.as_bytes()).expect("valid synthetic bv dag");
        assert_eq!(dag.decode_u8_expr((5, None)).expect("BitVec.ofNat 8 42 must decode"), 42u8);
        let bad_w = dag
            .decode_u8_expr((7, None))
            .expect_err("BitVec.ofNat 16 42 MUST fail closed");
        assert_eq!(bad_w.code, "E_WITNESS_LIVE_REPLAY_BINDING_MISMATCH");
    }
}
