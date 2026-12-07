#![forbid(unsafe_code)]
//! NSSA-2A: TRUSTED Consumer-Owned `StoreWorld` Linked-ELF Proof-Carrying Code Binder (`noble-pcc`).
//!
//! **Strict TCB Architecture (`AGENTS.md §3`):**
//! - `crates/noble-pcc` has **EXCLUSIVE** ownership of Lean theorem statement generation and
//!   linked-ELF acceptance (`noble-lower` NEVER emits Lean source or proof tactics, and
//!   `noble-pcc` NEVER depends on or invokes `noble-lower`).
//! - Verification flow (`verify-store-world-pcc`):
//!   1. Resolves the consumer-requested canonical `StoreWorld` specification (`wire_echo_be` or
//!      `kv_wire_tx`) and trusted builtin callees from `noble-ssa`'s `CalleeRegistry`.
//!   2. Independently extracts the **loader-view executable `PT_LOAD` bytes** from `--elf`
//!      via `extract_elf_symbol_text_with_max_bytes` (rejecting W+X, `DT_NEEDED`, `PT_TLS`,
//!      exec `PT_GNU_STACK`, `DT_INIT`/`DT_FINI`, relocations overlapping code, etc.).
//!   3. Parses `--witness <witness.json>` strictly as **data-only** untrusted layout hints
//!      (`#[serde(deny_unknown_fields)]`, rejecting smuggled tactics or unknown fields with
//!      `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`), checking `frame_bytes`, `static_stack_bound_bytes`,
//!      `caller_len`, `linked_text_len`, and every callee's cryptographic BLAKE3 hash against
//!      `noble-pcc`'s own trusted registry.
//!   4. Generates its own consumer-owned hash-pinned Lean 4.35 verification module binding
//!      `X86_64StoreWorldSem.validateStoreWorldLinked_sound` AND
//!      `X86_64StoreWorldSem.checkStoreWorldSafe_sound` directly on the **ACTUAL extracted
//!      loader-view ELF bytes** (`<= 32 B` chunks for strict `O(N)` 8 MB `nanoda_bin` stack!).
//!   5. Compiles with SHA-256-pinned Lean 4.35 + pure-kernel axiom audit
//!      (`⊆ ["propext", "Classical.choice", "Quot.sound"]`, `0 sorryAx`, `0` native axioms).
//!   6. When `--independent-kernel` is passed, runs BOTH:
//!      - Independent Rust Lean kernel **`nanoda_bin` (strict 8 MB stack, `unpermitted_axiom_hard_error: true`)** via `leanexport`, AND
//!      - **`leanchecker-paranoid --fresh`** replaying the compiled `.olean` from scratch!
//!
//!      When omitted, reports honest `trust_model = "lean4.35-only"`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs::{self, OpenOptions};
use std::io::{BufRead as _, BufReader, Read as _, Write as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    parse_strict_json_object, validate_strict_json_object_rows, Blake3Hex, BuiltinCalleeKind,
    CalleeOrigin, CalleeRegistry, IsaRequirement, StrictJsonError,
};
pub use noble_ssa::nssa_store_world_ir::CodeBodySubrange;
use noble_ssa::nssa_store_world_ir::{
    canonical_sw_program_kind, parse_store_world_ssa_with_sw_store,
    resolve_and_validate_builtin_callee, validate_code_body_subranges, StoreWorldCalleeOrigin,
    StoreWorldCalleeRecord, StoreWorldCalleeStore, StoreWorldEntryPre, StoreWorldPriorPin,
    StoreWorldSsaProgram, StoreWorldStmt, StoreWorldStoreLock, UnifiedStoreWorldCallee,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes, PccElfError};

use crate::pcc_linked::VerifiedCallSiteInfo;
use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, extract_elf_dynamic_symbol_text_loader_view_only,
    resolve_and_verify_independent_kernel_tools, resolve_and_verify_lean_toolchain,
    resolve_private_olean_cache_root, LeanTrustOptions, VerifiedIndependentKernelTools,
    VerifiedLeanToolchain, MAX_PCC_LINKED_TEXT_BYTES, PINNED_LEAN_435_BINARY_SHA256,
    PINNED_LIBLEANSHARED_435_SHA256,
};
use crate::pcc_leaf::{
    extract_static_pvh_vaddr_bytes, parse_expected_manifest_pin, ExpectedManifestPin,
    ManifestFileLock,
};
use crate::pcc_linked::{validate_leanchecker_paranoid_output, VerifiedOleanBytes};
use crate::release::check::{
    classify_trust_model_with_label, is_release_pinned_trust, BoundObligation, DevDiagnostic,
    ReleaseChecker, StoreWorldBuiltinObligationInput, StoreWorldSsaObligationInput,
};
use crate::release::custody::{
    ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL,
};
use crate::release::receipt::ReleaseReceipt;

/// Schema tag for `verify-store-world-pcc` verification receipts.
pub const PCC_STORE_WORLD_RECEIPT_SCHEMA: &str = "noble-pcc-store-world-verify/v1";

/// Schema tag for strictly data-only `StoreWorld` layout witnesses.
pub const STORE_WORLD_WITNESS_SCHEMA: &str = "noble-store-world-witness/v1";

/// Domain tag for hashing consumer-generated Lean statement text (`stmt_blake3`).
pub const PCC_STORE_WORLD_STMT_DOMAIN: &str = "noble-pcc-store-world-stmt/v1";

/// Domain tag for hashing the `X86_64StoreWorldSem` Lean source closure.
pub const PCC_STORE_WORLD_SEMANTICS_DOMAIN: &str = "noble-pcc-store-world-semantics/v1";

/// Compiled-in cryptographic BLAKE3 pin of the `X86_64StoreWorldSem` Lean 4.35 semantics source
/// closure (`STORE_WORLD_LEAN_MODULES` under `verification/gpu-lower/proofs/`).
///
/// Update this single constant whenever any module in `STORE_WORLD_LEAN_MODULES` is updated on
/// `main`. Any `--proof-dir` whose semantics closure hash disagrees is rejected fail-closed with
/// `E_PCC_SEMANTICS_PIN_MISMATCH` unless `--allow-unpinned-semantics` is explicitly passed (which
/// marks `trust_model = "unpinned-dev"`).
pub const PINNED_STORE_WORLD_SEMANTICS_BLAKE3: &str =
    "9b7e67f231118699755558010cd9a4bffdb8722c2a3f60205ca23e481e6bd28e";

/// Schema tag for the base `.olean` cache sidecar manifest written by `ensure_store_world_oleans`.
pub const STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA: &str = "noble-pcc-storeworld-base-oleans/v1";

/// Filename of the cryptographic sidecar manifest stored inside the StoreWorld base `.olean` cache dir.
pub const STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME: &str = "base-oleans-manifest.json";

/// Domain tag for authenticating `StoreWorldBaseOleansManifest`.
pub const STORE_WORLD_BASE_OLEANS_MANIFEST_DOMAIN: &str =
    "noble-pcc-storeworld-base-oleans-manifest/v1";

/// Schema tag for hash-pinned certified `X86_64StoreWorldSem` base caches (`certify-sw-base`).
pub const SW_BASE_CERT_SCHEMA: &str = "noble-sw-base-cert/v1";

/// Filename of the certified base cache certificate inside `--cache-dir` / `--certified-base-cache`.
pub const SW_BASE_CERT_FILENAME: &str = "sw-base-cert.json";

/// Subdirectory holding immutable certified `.olean` files inside `--cache-dir` / `--certified-base-cache`.
pub const SW_BASE_CERT_OLEANS_SUBDIR: &str = "oleans";

/// Domain tag for canonical BLAKE3 authentication of `StoreWorldBaseCert` (`cert_blake3`).
pub const SW_BASE_CERT_DOMAIN: &str = "noble-sw-base-cert/v1";

/// Honest `trust_model` label when verifying a kernel module with Lean 4.35 + `nanoda_bin` (8 MiB)
/// atop an authenticated, hash-pinned `leanchecker-paranoid --fresh`-certified `X86_64StoreWorldSem`
/// base closure (`--certified-base-cache`).
pub const TRUST_MODEL_PINNED_PARANOID_BASE: &str = "lean4.35+nanoda-8MB+pinned-paranoid-base";

/// Core `X86_64StoreWorldSem` theorem roots exported to `nanoda_bin` (strict 8 MiB stack) during
/// one-time base closure certification (`certify-sw-base`).
pub const SW_BASE_CERT_NANODA_ROOTS: &[&str] = &[
    "X86_64StoreWorldSem.validateStoreWorldLinked_sound",
    "X86_64StoreWorldSem.validateStoreWorldLinked_inclusive_sound",
    "X86_64StoreWorldSem.checkSWEntryPreSat_sound_full",
    "X86_64StoreWorldSem.checkStoreWorldSafe_sound",
    "X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound",
    "X86_64StoreWorldSem.storeWorldToCalleeContract_frame_preserving",
    "X86_64StoreWorldSem.store_world_to_callee_resource_sound",
];

/// Domain tag for full contract+impl+semantics `StoreWorld` Lean module identity (`NoblePccSW_<hex16>`).
pub const PCC_SW_MODULE_ID_DOMAIN: &str = "noble-sw-module/v1";

/// Domain tag for core `StoreWorld` contract+impl identity digest (before Lean module derivation).
pub const PCC_SW_CONTRACT_CORE_DOMAIN: &str = "noble-sw-contract-core/v1";

/// Domain tag for exhaustive `StoreWorldCalleeRecord` contract digest (ZERO `..` wildcards).
pub const PCC_SW_CONTRACT_DIGEST_DOMAIN: &str = "noble-sw-callee-contract/v1";

/// Schema tag for persisted `StoreWorld` callee `.olean.binding.json` sidecars.
pub const SW_OLEAN_BINDING_SCHEMA: &str = "noble-pcc-sw-olean-binding/v1";

/// Domain tag for authenticating `StoreWorldOleanBinding` sidecars.
pub const PCC_SW_OLEAN_BINDING_DOMAIN: &str = "noble-sw-olean-binding/v1";

/// Strict 8 MB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const STORE_WORLD_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Chunk size (in bytes) for Lean `List (List UInt8)` byte literals (`O(N)` 8 MB `nanoda_bin`).
pub const STORE_WORLD_LEAN_CHUNK_BYTES: usize = 32;

/// Default Lean timeout (ms) for `StoreWorld` verification.
pub const DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS: u64 = 180_000;

/// Minimum timeout (ms) for independent dual-kernel replay (`leanchecker-paranoid --fresh`
/// replays the full 10-module `X86_64StoreWorldSem` transitive dependency closure from scratch,
/// ~215s on AMD Zen 5).
pub const DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;

/// Default `.olean` build timeout (ms) for building the `X86_64StoreWorldSem` closure.
const STORE_WORLD_OLEAN_BUILD_TIMEOUT_MS: u64 = 360_000;

/// Strict topological order of Lean modules required by `X86_64StoreWorldSem`.
pub const STORE_WORLD_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
];

const ALLOWED_WITNESS_KEYS: &[&str] = &[
    "schema",
    "program",
    "fn_name",
    "caller_len",
    "linked_text_len",
    "frame_bytes",
    "static_stack_bound_bytes",
    "callees",
    "ssa_blake3",
];

const ALLOWED_WITNESS_CALLEE_KEYS: &[&str] = &[
    "callee_idx",
    "name",
    "ssa_blake3",
    "raw_text_blake3",
    "text_blake3",
    "target_offset",
    "byte_len",
    "arity",
    "static_stack_bytes",
];

static STORE_WORLD_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// Consumer-owned canonical `StoreWorld` program selector.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StoreWorldProgram {
    WireEchoBe,
    KvWireTx,
}

impl StoreWorldProgram {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "wire_echo_be" | "wire-echo-be" | "wireEchoBE" => Ok(Self::WireEchoBe),
            "kv_wire_tx" | "kv-wire-tx" | "kvWireTx" => Ok(Self::KvWireTx),
            other => Err(PccElfError::new(
                "E_PCC_STORE_WORLD_UNKNOWN_PROGRAM",
                format!(
                    "unknown StoreWorld program `{other}` (expected `wire_echo_be` or `kv_wire_tx`)"
                ),
            )),
        }
    }

    pub const fn canonical_name(self) -> &'static str {
        match self {
            Self::WireEchoBe => "wire_echo_be",
            Self::KvWireTx => "kv_wire_tx",
        }
    }

    pub const fn expected_frame_bytes(self) -> usize {
        match self {
            Self::WireEchoBe => 96,
            Self::KvWireTx => 352,
        }
    }

    pub const fn expected_static_stack_bound_bytes(self) -> usize {
        match self {
            Self::WireEchoBe => 104,
            Self::KvWireTx => 368,
        }
    }

    pub const fn lean_prog_ident(self) -> &'static str {
        match self {
            Self::WireEchoBe => "wireEchoBEProg",
            Self::KvWireTx => "kvWireTxProg",
        }
    }

    pub const fn lean_entry_pre_ident(self) -> &'static str {
        match self {
            Self::WireEchoBe => "wireEchoBEEntryPre",
            Self::KvWireTx => "kvWireTxEntryPre",
        }
    }

    pub const fn expected_callee_names(self) -> &'static [&'static str] {
        match self {
            Self::WireEchoBe => &[],
            Self::KvWireTx => &["fnv1a_hash_u8", "bytes_eq_avx512"],
        }
    }

    /// Deterministic source-order callee indices for each static call site in a built-in
    /// `StoreWorldProgram` (`wireEchoBEProg`: 0 sites; `kvWireTxProg`: `site_0` -> `fnv1a_hash_u8`,
    /// `site_1` -> `bytes_eq_avx512`).
    pub const fn expected_call_site_callee_indices(self) -> &'static [usize] {
        match self {
            Self::WireEchoBe => &[],
            Self::KvWireTx => &[0, 1],
        }
    }
}

/// Schema tag for non-callable hash-pinned Built-In `StoreWorld` manifests (`R34 P1-A`).
pub const PCC_BUILTIN_SW_MANIFEST_SCHEMA: &str = "noble-pcc-builtin-sw-manifest/v1";

/// One non-callable Built-In `StoreWorld` authority entry (`wire_echo_be` / `kv_wire_tx`, `R34 P1-A`).
///
/// Physically disjoint from `StoreWorldCalleeStore` / `StoreWorldCalleeRecord`: contains ZERO
/// `ssa_source`, ZERO `parsed_prog`, and ZERO `entry_pre`, so built-in programs can NEVER be
/// resolved by `call_sw`, evaluated as SSA, or lowered from a fake AST.
///
/// Note: `export_blake3` intentionally has NO `skip_serializing_if` and NO `#[serde(default)]`,
/// enforcing explicit JSON presence (`"export_blake3": null` when `independent_kernel_verified=false`)
/// and exact invariant `independent_kernel_verified == export_blake3.is_some()`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedBuiltinStoreWorldEntry {
    pub program: String,
    pub fn_name: String,
    pub code_blake3: String,
    pub raw_text_blake3: String,
    pub body_subranges: Vec<CodeBodySubrange>,
    pub static_stack_bound_bytes: usize,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub independent_kernel_verified: bool,
    /// Exact `leanexport` NDJSON BLAKE3 digest from the dual-kernel publication run (`R34 P1-B`,
    /// `R35 P2-3`). Strict coverage reports require the matching receipt's `export_blake3`;
    /// ordinary unlifted runs intentionally produce a distinct export digest from lifted
    /// `--register-store` exports.
    pub export_blake3: Option<String>,
}

/// On-disk JSON container for non-callable Built-In `StoreWorld` manifests (`R34 P1-A`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedBuiltinStoreWorldManifestFile {
    pub schema: String,
    pub entries: Vec<PinnedBuiltinStoreWorldEntry>,
}

/// Validate a single `PinnedBuiltinStoreWorldEntry` fail-closed (`R34 P1-A`, `R34 P1-B`).
pub fn validate_builtin_store_world_entry(
    entry: &PinnedBuiltinStoreWorldEntry,
) -> Result<StoreWorldProgram, PccElfError> {
    let PinnedBuiltinStoreWorldEntry {
        program,
        fn_name,
        code_blake3,
        raw_text_blake3,
        body_subranges,
        static_stack_bound_bytes,
        stmt_blake3,
        semantics_blake3,
        independent_kernel_verified,
        export_blake3,
    } = entry;

    let builtin_prog = StoreWorldProgram::parse_cli(program)
        .ok()
        .filter(|p| p.canonical_name() == program)
        .ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                format!(
                    "built-in StoreWorld manifest entry has invalid program `{program}` (expected canonical `wire_echo_be` or `kv_wire_tx`)"
                ),
            )
        })?;
    if fn_name.trim().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
            format!("built-in StoreWorld manifest entry `{program}` has empty fn_name"),
        ));
    }
    if *static_stack_bound_bytes != builtin_prog.expected_static_stack_bound_bytes() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
            format!(
                "built-in StoreWorld manifest entry `{program}` (`{fn_name}`) static_stack_bound_bytes ({static_stack_bound_bytes}) disagrees with canonical ({})",
                builtin_prog.expected_static_stack_bound_bytes()
            ),
        ));
    }
    for (field, val) in [
        ("code_blake3", code_blake3.as_str()),
        ("raw_text_blake3", raw_text_blake3.as_str()),
        ("stmt_blake3", stmt_blake3.as_str()),
        ("semantics_blake3", semantics_blake3.as_str()),
    ] {
        Blake3Hex::parse(val).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                format!(
                    "built-in StoreWorld manifest entry `{program}` (`{fn_name}`) has invalid {field} `{val}` (expected 64-hex lowercase BLAKE3)"
                ),
            )
        })?;
    }
    if body_subranges.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
            format!(
                "built-in StoreWorld manifest entry `{program}` (`{fn_name}`) has empty body_subranges"
            ),
        ));
    }
    let max_end = body_subranges
        .last()
        .map(|s| s.end_offset)
        .unwrap_or(0);
    validate_code_body_subranges(
        body_subranges,
        max_end,
        &format!("built-in StoreWorld manifest `{program}` (`{fn_name}`)"),
    )
    .map_err(|e| PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", e.message))?;
    if *independent_kernel_verified != export_blake3.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
            format!(
                "built-in StoreWorld manifest entry `{program}` (`{fn_name}`) violates provenance invariant: independent_kernel_verified ({independent_kernel_verified}) != export_blake3.is_some() ({})",
                export_blake3.is_some()
            ),
        ));
    }
    if let Some(exp) = export_blake3 {
        Blake3Hex::parse(exp).map_err(|_| {
            PccElfError::new(
                "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                format!(
                    "built-in StoreWorld manifest entry `{program}` (`{fn_name}`) has invalid export_blake3 `{exp}` (expected 64-hex lowercase BLAKE3)"
                ),
            )
        })?;
    }
    Ok(builtin_prog)
}

/// Linux `MAXSYMLINKS` / `SYMLOOP_MAX` cap enforced during POSIX filesystem-order path resolution
/// (`R36-P2-1`).
const MAX_POSIX_SYMLINK_HOPS: usize = 40;

#[derive(Clone, Debug)]
struct ResolvedStoreWorldOutputPath {
    canonical_path: PathBuf,
    #[cfg(unix)]
    dev_ino: Option<(u64, u64)>,
}

#[derive(Clone, Debug)]
enum PosixPathStep {
    Root,
    CurDir,
    ParentDir,
    Normal(std::ffi::OsString),
    RequireDir,
}

/// Returns `true` when raw path bytes carry POSIX terminal directory semantics
/// (trailing `/`, `/.`, `/..`, or bare `.` / `..`), which `Path::components()` would
/// otherwise silently strip (`R37-P2-1`).
fn has_terminal_dir_semantics(path: &Path) -> bool {
    let bytes = path.as_os_str().as_encoded_bytes();
    bytes.ends_with(b"/")
        || bytes.ends_with(b"/.")
        || bytes.ends_with(b"/..")
        || bytes == b"."
        || bytes == b".."
}

fn push_posix_path_steps_front(queue: &mut VecDeque<PosixPathStep>, path: &Path) {
    use std::path::Component;
    let steps: Vec<PosixPathStep> = path
        .components()
        .filter_map(|c| match c {
            Component::Prefix(_) => None,
            Component::RootDir => Some(PosixPathStep::Root),
            Component::CurDir => Some(PosixPathStep::CurDir),
            Component::ParentDir => Some(PosixPathStep::ParentDir),
            Component::Normal(seg) => Some(PosixPathStep::Normal(seg.to_os_string())),
        })
        .collect();
    for step in steps.into_iter().rev() {
        queue.push_front(step);
    }
}

/// Strict POSIX filesystem-order path resolver for StoreWorld manifest/receipt alias rejection
/// (`R36-P2-1`):
/// - Resolves components left-to-right against the real filesystem, NEVER collapsing `..`
///   lexically before resolving preceding symlinks.
/// - Follows symlinks (including dangling final symlinks) up to `MAX_POSIX_SYMLINK_HOPS` (40);
///   exceeding 40 hops or encountering a symlink loop fails closed with
///   `E_PCC_MANIFEST_PATH_UNRESOLVABLE`.
/// - Permits an absent final leaf ONLY inside an existing, fully resolved parent directory; any
///   missing intermediate directory, `..`/`.` past a missing component or non-directory, or OS I/O
///   error fails closed with `E_PCC_MANIFEST_PATH_UNRESOLVABLE`.
fn resolve_store_world_output_path_strict(
    path: &Path,
) -> Result<ResolvedStoreWorldOutputPath, PccElfError> {
    if path.as_os_str().is_empty() {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            "cannot resolve empty manifest/output path",
        ));
    }
    if has_terminal_dir_semantics(path) {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "manifest/output path `{}` has terminal directory semantics (trailing `/`, `/.`, `/..`, `.`, or `..`) and cannot name a file",
                path.display()
            ),
        ));
    }

    let mut cur = if path.is_absolute() {
        PathBuf::from("/")
    } else {
        let cwd = std::env::current_dir().map_err(|e| {
            PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "failed determining current working directory to resolve `{}`: {e}",
                    path.display()
                ),
            )
        })?;
        fs::canonicalize(&cwd).map_err(|e| {
            PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "failed canonicalizing current working directory `{}`: {e}",
                    cwd.display()
                ),
            )
        })?
    };

    let mut queue: VecDeque<PosixPathStep> = VecDeque::new();
    push_posix_path_steps_front(&mut queue, path);

    let mut symlink_hops: usize = 0;
    let mut cur_is_dir = true;
    let mut missing_tail = false;

    while let Some(step) = queue.pop_front() {
        match step {
            PosixPathStep::Root => {
                if missing_tail {
                    return Err(PccElfError::new(
                        "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                        format!(
                            "unexpected root component after missing path segment in `{}`",
                            path.display()
                        ),
                    ));
                }
                cur = PathBuf::from("/");
                cur_is_dir = true;
            }
            PosixPathStep::CurDir => {
                if missing_tail || !cur_is_dir {
                    return Err(PccElfError::new(
                        "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                        format!(
                            "cannot traverse `.` through missing or non-directory `{}` while resolving `{}`",
                            cur.display(),
                            path.display()
                        ),
                    ));
                }
            }
            PosixPathStep::ParentDir => {
                if missing_tail || !cur_is_dir {
                    return Err(PccElfError::new(
                        "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                        format!(
                            "cannot traverse `..` through missing or non-directory `{}` while resolving `{}`",
                            cur.display(),
                            path.display()
                        ),
                    ));
                }
                cur.pop();
                cur_is_dir = true;
            }
            PosixPathStep::RequireDir => {
                if missing_tail || !cur_is_dir || queue.is_empty() {
                    return Err(PccElfError::new(
                        "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                        format!(
                            "path `{}` requires `{}` to be an existing directory with a following file component",
                            path.display(),
                            cur.display()
                        ),
                    ));
                }
            }
            PosixPathStep::Normal(seg) => {
                if missing_tail || !cur_is_dir {
                    return Err(PccElfError::new(
                        "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                        format!(
                            "parent directory `{}` does not exist or is not a directory while resolving `{}`",
                            cur.display(),
                            path.display()
                        ),
                    ));
                }
                cur.push(&seg);
                match fs::symlink_metadata(&cur) {
                    Ok(meta) => {
                        if meta.file_type().is_symlink() {
                            symlink_hops += 1;
                            if symlink_hops > MAX_POSIX_SYMLINK_HOPS {
                                return Err(PccElfError::new(
                                    "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                    format!(
                                        "symlink traversal for `{}` exceeded {MAX_POSIX_SYMLINK_HOPS} hops (possible symlink loop or deep chain)",
                                        path.display()
                                    ),
                                ));
                            }
                            let target = fs::read_link(&cur).map_err(|e| {
                                PccElfError::new(
                                    "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                    format!(
                                        "failed reading symlink `{}` while resolving `{}`: {e}",
                                        cur.display(),
                                        path.display()
                                    ),
                                )
                            })?;
                            if target.as_os_str().is_empty() {
                                return Err(PccElfError::new(
                                    "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                    format!(
                                        "symlink `{}` has empty target while resolving `{}`",
                                        cur.display(),
                                        path.display()
                                    ),
                                ));
                            }
                            let target_has_dir_semantics = has_terminal_dir_semantics(&target);
                            if queue.is_empty() && target_has_dir_semantics {
                                return Err(PccElfError::new(
                                    "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                                    format!(
                                        "terminal symlink `{}` in `{}` targets directory-semantics path `{}`",
                                        cur.display(),
                                        path.display(),
                                        target.display()
                                    ),
                                ));
                            }
                            if target.is_absolute() {
                                cur = PathBuf::from("/");
                            } else {
                                cur.pop();
                            }
                            cur_is_dir = true;
                            if target_has_dir_semantics {
                                queue.push_front(PosixPathStep::RequireDir);
                            }
                            push_posix_path_steps_front(&mut queue, &target);
                        } else {
                            cur_is_dir = meta.is_dir();
                        }
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        missing_tail = true;
                        cur_is_dir = false;
                    }
                    Err(e) => {
                        return Err(PccElfError::new(
                            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                            format!(
                                "failed inspecting `{}` while resolving `{}`: {e}",
                                cur.display(),
                                path.display()
                            ),
                        ));
                    }
                }
            }
        }
    }

    if !missing_tail && cur_is_dir {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
            format!(
                "manifest/output path `{}` resolved to existing directory `{}`",
                path.display(),
                cur.display()
            ),
        ));
    }

    #[cfg(unix)]
    let dev_ino = if missing_tail {
        None
    } else {
        use std::os::unix::fs::MetadataExt;
        let meta = fs::symlink_metadata(&cur).map_err(|e| {
            PccElfError::new(
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE",
                format!(
                    "failed final stat on resolved path `{}`: {e}",
                    cur.display()
                ),
            )
        })?;
        Some((meta.dev(), meta.ino()))
    };

    Ok(ResolvedStoreWorldOutputPath {
        canonical_path: cur,
        #[cfg(unix)]
        dev_ino,
    })
}

fn reject_aliased_store_world_paths(
    manifest_path: &Path,
    other_path: &Path,
    manifest_flag: &str,
    other_flag: &str,
) -> Result<PathBuf, PccElfError> {
    let resolved_manifest = resolve_store_world_output_path_strict(manifest_path)?;
    let resolved_other = resolve_store_world_output_path_strict(other_path)?;
    let mut aliased = resolved_manifest.canonical_path == resolved_other.canonical_path;
    #[cfg(unix)]
    if !aliased {
        if let (Some(dm), Some(do_)) = (resolved_manifest.dev_ino, resolved_other.dev_ino) {
            if dm == do_ {
                aliased = true;
            }
        }
    }
    if aliased {
        return Err(PccElfError::new(
            "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS",
            format!(
                "{manifest_flag} `{}` (resolved `{}`) aliases {other_flag} `{}` (resolved `{}`); manifest and receipt/file paths MUST be distinct to prevent overwriting a published manifest",
                manifest_path.display(),
                resolved_manifest.canonical_path.display(),
                other_path.display(),
                resolved_other.canonical_path.display()
            ),
        ));
    }
    Ok(resolved_manifest.canonical_path)
}

/// Fail closed with `E_PCC_MANIFEST_RECEIPT_PATH_ALIAS` if `--write-builtin-manifest` aliases a
/// receipt `--out` destination, or `E_PCC_MANIFEST_PATH_UNRESOLVABLE` if either path has >40
/// symlink hops or an unresolvable parent (`R35-P2-2`, `R36-P2-1`).
pub fn reject_aliased_builtin_manifest_output_path(
    manifest_path: &Path,
    receipt_out_path: &Path,
) -> Result<(), PccElfError> {
    let _ = reject_aliased_store_world_paths(
        manifest_path,
        receipt_out_path,
        "--write-builtin-manifest",
        "--out",
    )?;
    Ok(())
}

/// Fail closed with `E_PCC_MANIFEST_RECEIPT_PATH_ALIAS` if `--write-builtin-manifest` aliases
/// any input/store file passed to `verify-store-world-pcc` (`--witness`, `--elf`, `--callee-store`,
/// `R35-P2-2`, `R36-P2-1`), returning the verified resolved manifest path.
fn reject_aliased_builtin_manifest_args(
    manifest_path: &Path,
    args: &VerifyStoreWorldPccArgs,
) -> Result<PathBuf, PccElfError> {
    let resolved_manifest = reject_aliased_store_world_paths(
        manifest_path,
        &args.witness_path,
        "--write-builtin-manifest",
        "--witness",
    )?;
    let _ = reject_aliased_store_world_paths(
        manifest_path,
        &args.elf_path,
        "--write-builtin-manifest",
        "--elf",
    )?;
    if let Some(ref callee_store_path) = args.callee_store {
        let (store_json, _) = StoreWorldCalleeStore::resolve_store_paths(callee_store_path);
        let _ = reject_aliased_store_world_paths(
            manifest_path,
            &store_json,
            "--write-builtin-manifest",
            "--callee-store",
        )?;
    }
    Ok(resolved_manifest)
}

/// Fail-closed pairing and syntax gate for `verify-store-world-pcc --write-builtin-manifest` +
/// `--expected-builtin-sw-manifest-blake3 <HEX|absent>` (`R35 P1-1`).
pub fn validate_builtin_sw_manifest_write_gate(
    write_builtin_manifest: Option<&Path>,
    expected_builtin_sw_manifest_blake3: Option<&str>,
) -> Result<Option<ExpectedManifestPin>, PccElfError> {
    match (write_builtin_manifest, expected_builtin_sw_manifest_blake3) {
        (None, None) => Ok(None),
        (Some(_), None) | (None, Some(_)) => Err(PccElfError::new(
            "E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED",
            "verify-store-world-pcc requires --write-builtin-manifest <PATH> and --expected-builtin-sw-manifest-blake3 <HEX|absent> to be supplied together",
        )),
        (Some(_), Some(raw)) => Ok(Some(parse_expected_manifest_pin(
            raw,
            "--expected-builtin-sw-manifest-blake3",
            "E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH",
        )?)),
    }
}

/// Verifier-owned locked atomic writer for `PinnedBuiltinStoreWorldManifestFile` (`R34 P1-A`,
/// `R35 P1-1`).
///
/// Private to `pcc_store_world`: production callers can ONLY publish via verified
/// `run_verify_store_world_pcc` / `run_verify_store_world_pcc_with_registration`.
/// Holds an exclusive `ManifestFileLock` across the ENTIRE predecessor check -> strict JSON
/// parse/validate -> append -> serialize -> hash -> temp write + `sync_all` -> atomic commit,
/// returning the exact raw BLAKE3 hex digest of the committed manifest bytes.
fn publish_builtin_store_world_manifest(
    manifest_path: &Path,
    expected_pin: &ExpectedManifestPin,
    entry: PinnedBuiltinStoreWorldEntry,
) -> Result<String, PccElfError> {
    let _ = validate_builtin_store_world_entry(&entry)?;
    let lock = ManifestFileLock::acquire(manifest_path, 100, Duration::from_millis(20))?;
    let canon_path = lock.canon_path();

    let mut file = match expected_pin {
        ExpectedManifestPin::Absent => match fs::symlink_metadata(canon_path) {
            Ok(_) => {
                return Err(PccElfError::new(
                    "E_PCC_BUILTIN_MANIFEST_UNEXPECTED_EXISTING",
                    format!(
                        "built-in StoreWorld manifest {} already exists, violating --expected-builtin-sw-manifest-blake3 absent",
                        canon_path.display()
                    ),
                ));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                PinnedBuiltinStoreWorldManifestFile {
                    schema: PCC_BUILTIN_SW_MANIFEST_SCHEMA.to_string(),
                    entries: Vec::new(),
                }
            }
            Err(e) => {
                return Err(PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed stat on built-in StoreWorld manifest {}: {e}",
                        canon_path.display()
                    ),
                ));
            }
        },
        ExpectedManifestPin::Digest(expected_hex) => {
            let meta = match fs::symlink_metadata(canon_path) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    return Err(PccElfError::new(
                        "E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH",
                        format!(
                            "built-in StoreWorld manifest {} does not exist (expected predecessor BLAKE3 `{}`)",
                            canon_path.display(),
                            expected_hex.as_str()
                        ),
                    ));
                }
                Err(e) => {
                    return Err(PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!(
                            "failed stat on built-in StoreWorld manifest {}: {e}",
                            canon_path.display()
                        ),
                    ));
                }
            };
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                    format!(
                        "built-in StoreWorld manifest path {} must be a regular non-symlink file",
                        canon_path.display()
                    ),
                ));
            }
            let existing_raw = fs::read(canon_path).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed reading existing built-in StoreWorld manifest {}: {e}",
                        canon_path.display()
                    ),
                )
            })?;
            let actual_b3 = blake3::hash(&existing_raw).to_hex().to_string();
            if actual_b3 != expected_hex.as_str() {
                return Err(PccElfError::new(
                    "E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH",
                    format!(
                        "existing built-in StoreWorld manifest {} BLAKE3 `{actual_b3}` disagrees with --expected-builtin-sw-manifest-blake3 `{}`",
                        canon_path.display(),
                        expected_hex.as_str()
                    ),
                ));
            }
            let existing_str = std::str::from_utf8(&existing_raw).map_err(|e| {
                PccElfError::new(
                    "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                    format!(
                        "existing built-in StoreWorld manifest {} is not valid UTF-8: {e}",
                        canon_path.display()
                    ),
                )
            })?;
            let existing_val = parse_strict_json_object(existing_str).map_err(|e| match e {
                StrictJsonError::DuplicateKey(k) => PccElfError::new(
                    "E_PCC_DUPLICATE_JSON_KEY",
                    format!(
                        "existing built-in StoreWorld manifest {} contains duplicate JSON key `{k}`",
                        canon_path.display()
                    ),
                ),
                other => PccElfError::new(
                    "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                    format!(
                        "malformed existing built-in StoreWorld manifest {}: {other}",
                        canon_path.display()
                    ),
                ),
            })?;
            validate_strict_json_object_rows(
                &existing_val,
                "entries",
                Some("export_blake3"),
                &format!("existing built-in StoreWorld manifest {}", canon_path.display()),
            )
            .map_err(|msg| PccElfError::new("E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST", msg))?;
            let parsed: PinnedBuiltinStoreWorldManifestFile = serde_json::from_value(existing_val)
                .map_err(|e| {
                    PccElfError::new(
                        "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                        format!(
                            "malformed existing built-in StoreWorld manifest {}: {e}",
                            canon_path.display()
                        ),
                    )
                })?;
            if parsed.schema != PCC_BUILTIN_SW_MANIFEST_SCHEMA {
                return Err(PccElfError::new(
                    "E_PCC_REPORT_INVALID_BUILTIN_SW_MANIFEST",
                    format!(
                        "existing built-in StoreWorld manifest {} has unsupported schema `{}` (expected `{PCC_BUILTIN_SW_MANIFEST_SCHEMA}`)",
                        canon_path.display(),
                        parsed.schema
                    ),
                ));
            }
            for existing in &parsed.entries {
                let _ = validate_builtin_store_world_entry(existing)?;
            }
            parsed
        }
    };

    if !file.entries.contains(&entry) {
        file.entries.push(entry);
    }
    let json = serde_json::to_string_pretty(&file).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing built-in StoreWorld manifest: {e}"),
        )
    })?;
    let payload = format!("{json}\n");
    let manifest_blake3 = blake3::hash(payload.as_bytes()).to_hex().to_string();

    let seq = STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let file_name = canon_path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("builtin-sw-manifest.json");
    let tmp_path = canon_path.with_file_name(format!(
        ".{file_name}.tmp.{}.{seq}",
        std::process::id()
    ));
    let mut tmp = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)
        .map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!(
                    "failed creating temp built-in StoreWorld manifest {}: {e}",
                    tmp_path.display()
                ),
            )
        })?;
    if let Err(e) = tmp.write_all(payload.as_bytes()).and_then(|()| tmp.sync_all()) {
        let _ = fs::remove_file(&tmp_path);
        return Err(PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed writing temp built-in StoreWorld manifest {}: {e}",
                tmp_path.display()
            ),
        ));
    }
    drop(tmp);

    match expected_pin {
        ExpectedManifestPin::Absent => {
            if let Err(e) = fs::hard_link(&tmp_path, canon_path) {
                let _ = fs::remove_file(&tmp_path);
                if e.kind() == std::io::ErrorKind::AlreadyExists {
                    return Err(PccElfError::new(
                        "E_PCC_BUILTIN_MANIFEST_UNEXPECTED_EXISTING",
                        format!(
                            "built-in StoreWorld manifest {} appeared concurrently, violating --expected-builtin-sw-manifest-blake3 absent",
                            canon_path.display()
                        ),
                    ));
                }
                return Err(PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed committing new built-in StoreWorld manifest {}: {e}",
                        canon_path.display()
                    ),
                ));
            }
            let _ = fs::remove_file(&tmp_path);
        }
        ExpectedManifestPin::Digest(_) => {
            fs::rename(&tmp_path, canon_path).map_err(|e| {
                let _ = fs::remove_file(&tmp_path);
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed committing built-in StoreWorld manifest {}: {e}",
                        canon_path.display()
                    ),
                )
            })?;
        }
    }
    drop(lock);
    Ok(manifest_blake3)
}

#[cfg(test)]
pub(crate) fn publish_builtin_store_world_manifest_for_test(
    manifest_path: &Path,
    expected_pin: &ExpectedManifestPin,
    entry: PinnedBuiltinStoreWorldEntry,
) -> Result<String, PccElfError> {
    publish_builtin_store_world_manifest(manifest_path, expected_pin, entry)
}

/// Collect verifier-emitted canonical call-site entries (`site_0`, `site_1`, ...) for a built-in
/// `StoreWorldProgram` (R23 P1 #1).
pub fn collect_verified_store_world_builtin_call_sites(
    program: StoreWorldProgram,
    verified_callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<Vec<VerifiedCallSiteInfo>, PccElfError> {
    let mut sites = Vec::with_capacity(program.expected_call_site_callee_indices().len());
    for (site_idx, &callee_idx) in program
        .expected_call_site_callee_indices()
        .iter()
        .enumerate()
    {
        let callee = verified_callees.get(callee_idx).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "built-in StoreWorld `{}` call site {site_idx} references callee_idx {callee_idx} out of bounds (callees.len() = {})",
                    program.canonical_name(),
                    verified_callees.len()
                ),
            )
        })?;
        if callee.callee_idx != callee_idx {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "verified_callees[{callee_idx}].callee_idx = {} (expected {callee_idx})",
                    callee.callee_idx
                ),
            ));
        }
        sites.push(VerifiedCallSiteInfo {
            site_id: format!("site_{site_idx}"),
            callee_index: callee_idx,
            callee_fn: callee.name.clone(),
            callee_code_blake3: callee.raw_text_blake3.clone(),
            callee_ssa_blake3: callee.ssa_blake3.clone(),
            callee_contract_blake3: None,
        });
    }
    Ok(sites)
}

/// Collect verifier-emitted canonical call-site entries (`site_0`, `site_1`, ...) directly from
/// a consumer-parsed `StoreWorldStmt` in deterministic left-to-right source order (R23 P1 #1).
pub fn collect_verified_store_world_ssa_call_sites(
    stmt: &StoreWorldStmt,
    verified_callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<Vec<VerifiedCallSiteInfo>, PccElfError> {
    fn visit(
        stmt: &StoreWorldStmt,
        verified_callees: &[VerifiedStoreWorldCalleeInfo],
        out: &mut Vec<VerifiedCallSiteInfo>,
    ) -> Result<(), PccElfError> {
        match stmt {
            StoreWorldStmt::Nop
            | StoreWorldStmt::SetConst { .. }
            | StoreWorldStmt::Copy { .. }
            | StoreWorldStmt::BinOp { .. }
            | StoreWorldStmt::Load { .. }
            | StoreWorldStmt::LoadBE { .. }
            | StoreWorldStmt::Store { .. }
            | StoreWorldStmt::StoreBE { .. } => Ok(()),
            StoreWorldStmt::Call { callee_idx, .. }
            | StoreWorldStmt::CallSW { callee_idx, .. } => {
                let callee = verified_callees.get(*callee_idx).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                        format!(
                            "StoreWorld call site {} references callee_idx {} out of bounds (callees.len() = {})",
                            out.len(),
                            callee_idx,
                            verified_callees.len()
                        ),
                    )
                })?;
                if callee.callee_idx != *callee_idx {
                    return Err(PccElfError::new(
                        "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                        format!(
                            "verified_callees[{callee_idx}].callee_idx = {} (expected {callee_idx})",
                            callee.callee_idx
                        ),
                    ));
                }
                let site_id = format!("site_{}", out.len());
                out.push(VerifiedCallSiteInfo {
                    site_id,
                    callee_index: *callee_idx,
                    callee_fn: callee.name.clone(),
                    callee_code_blake3: callee.raw_text_blake3.clone(),
                    callee_ssa_blake3: callee.ssa_blake3.clone(),
                    callee_contract_blake3: None,
                });
                Ok(())
            }
            StoreWorldStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                visit(then_body, verified_callees, out)?;
                visit(else_body, verified_callees, out)
            }
            StoreWorldStmt::ForLoop { body, .. } => visit(body, verified_callees, out),
            StoreWorldStmt::Pair(a, b) => {
                visit(a, verified_callees, out)?;
                visit(b, verified_callees, out)
            }
        }
    }

    let mut sites = Vec::new();
    visit(stmt, verified_callees, &mut sites)?;
    Ok(sites)
}

/// Strictly data-only untrusted callee layout entry (`#[serde(deny_unknown_fields)]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldCalleeWitness {
    pub callee_idx: usize,
    pub name: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
}

/// Strictly data-only untrusted layout witness (`#[serde(deny_unknown_fields)]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldWitness {
    pub schema: String,
    pub program: String,
    pub fn_name: String,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub callees: Vec<StoreWorldCalleeWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
}

/// Consumer-owned specification source for `verify-store-world-pcc`:
/// either a canonical built-in program (`--program wire_echo_be|kv_wire_tx`) or an
/// arbitrary consumer-supplied `.nssa` source file (`--ssa <FILE.nssa>`).
#[derive(Clone, Debug)]
pub enum StoreWorldVerifySpec {
    Builtin(StoreWorldProgram),
    SsaFile(PathBuf),
}

/// CLI / library request for `noble-pcc verify-store-world-pcc`.
#[derive(Clone, Debug)]
pub struct VerifyStoreWorldPccArgs {
    pub spec: StoreWorldVerifySpec,
    pub elf_path: PathBuf,
    pub witness_path: PathBuf,
    pub elf_symbol: Option<String>,
    /// Optional static PVH `ET_EXEC` virtual address (`--vaddr <HEX_OR_DEC>`).
    /// When set, extracts exact `PF_X && !PF_W` bytes at `[vaddr, vaddr + linked_text_len)`
    /// under `enforce_static_pvh_vaddr_policy` instead of `--elf-symbol`.
    pub vaddr: Option<u64>,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub olean_dir: Option<PathBuf>,
    /// Optional hash-pinned, `leanchecker-paranoid --fresh` + `nanoda_bin` 8 MiB certified
    /// `X86_64StoreWorldSem` base cache produced by `noble-pcc certify-sw-base --cache-dir <DIR>`.
    /// Mutually exclusive with `olean_dir`. Never mutated by `verify-store-world-pcc`.
    pub certified_base_cache: Option<PathBuf>,
    /// Optional certified `StoreWorld` callee store (`--callee-store <DIR_OR_JSON>`) for `call_sw`.
    pub callee_store: Option<PathBuf>,
    /// Optional external BLAKE3 pin of the admitted `--callee-store` index JSON
    /// (`--expected-callee-store-blake3 <HEX>`, closing R8 P0).
    pub expected_callee_store_blake3: Option<String>,
    /// Require `--expected-callee-store-blake3` whenever `--callee-store` is used
    /// (`--require-pinned-store`, failing closed with `E_PCC_CALLEE_STORE_PIN_REQUIRED`).
    pub require_pinned_store: bool,
    /// Explicit diagnostic opt-in (`--allow-unpinned-callee-store`) permitting an unpinned
    /// `--callee-store` (downgrades `trust_model` to `"unpinned-dev"` and is forbidden on
    /// `--register-store`, R10 P1-3).
    pub allow_unpinned_callee_store: bool,
    /// Optional certified `StoreWorld` registration store (`--register-store <DIR_OR_JSON>`).
    /// Requires `--independent-kernel` and strict pinned Lean 4.35 + semantics trust!
    pub register_store: Option<PathBuf>,
    /// Destination store provenance pin (`--expected-dest-store-blake3 <HEX|absent>`, R10 P1-1).
    /// Required whenever `--register-store` targets an existing nonempty destination index
    /// (unless `--callee-store` + `--expected-callee-store-blake3` targets the exact same file).
    pub expected_dest_store_blake3: Option<String>,
    /// Optional non-callable Built-In `StoreWorld` manifest output path
    /// (`--write-builtin-manifest <PATH>`, `R34 P1-A`, `R35 P1-1`; ONLY for built-in
    /// `wire_echo_be`/`kv_wire_tx`). MUST be paired with `expected_builtin_sw_manifest_blake3`.
    pub write_builtin_manifest: Option<PathBuf>,
    /// Required predecessor pin (`absent|<64-hex>`) when `write_builtin_manifest` is set
    /// (`--expected-builtin-sw-manifest-blake3 <HEX|absent>`, `R35 P1-1`).
    pub expected_builtin_sw_manifest_blake3: Option<String>,
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Verified callee metadata echoed in the `StoreWorld` PCC receipt.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedStoreWorldCalleeInfo {
    pub callee_idx: usize,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub builtin_kind: Option<BuiltinCalleeKind>,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    /// Complete sorted deduplicated transitive ISA feature set required by this callee
    /// (populated for BOTH builtin and non-builtin `ssa:...` StoreWorld callees, R19 P1 #2).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub isa_required: Vec<String>,
    /// Exact non-padding verified machine-code subranges `[start_offset, end_offset)` relative to
    /// this callee's base offset `0` (`R27 P1-B`, `R28 P1-B`). Always explicitly required and
    /// non-empty (`[[0, byte_len)]` for atomic leaf callees; recursive non-padding body intervals
    /// for composite nested `StoreWorld` callees).
    pub body_subranges: Vec<CodeBodySubrange>,
}

/// Compute exact sorted, non-overlapping non-padding `CodeBodySubrange`s relative to base `0`
/// for a `StoreWorld` artifact (`[0, caller_len)` PLUS every direct callee's translated
/// `body_subranges`, excluding both outer and nested internal alignment padding; `R27 P1-B`).
pub fn compute_store_world_body_subranges(
    caller_len: usize,
    linked_len: usize,
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<Vec<CodeBodySubrange>, PccElfError> {
    if caller_len == 0 || caller_len > linked_len {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!("StoreWorld caller_len ({caller_len}) outside [1, {linked_len}]"),
        ));
    }

    let mut ordered: Vec<&VerifiedStoreWorldCalleeInfo> = callees.iter().collect();
    ordered.sort_unstable_by_key(|c| (c.target_offset, c.byte_len, c.callee_idx));

    let mut subranges: Vec<CodeBodySubrange> = Vec::with_capacity(1 + callees.len());
    subranges.push(CodeBodySubrange {
        start_offset: 0,
        end_offset: caller_len as u64,
    });

    let mut prev_callee_end = caller_len;
    for c in ordered {
        if c.byte_len == 0 {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "StoreWorld callee[{}] (`{}`) has zero byte_len",
                    c.callee_idx, c.name
                ),
            ));
        }
        if c.target_offset < prev_callee_end {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "StoreWorld callee[{}] (`{}`) target_offset ({}) overlaps previous range end ({prev_callee_end})",
                    c.callee_idx, c.name, c.target_offset
                ),
            ));
        }
        let end_off = c.target_offset.checked_add(c.byte_len).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "StoreWorld callee[{}] (`{}`) offset+len overflow",
                    c.callee_idx, c.name
                ),
            )
        })?;
        if end_off > linked_len {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "StoreWorld callee[{}] (`{}`) slice [{}..{end_off}) exceeds linked_len ({linked_len})",
                    c.callee_idx, c.name, c.target_offset
                ),
            ));
        }
        prev_callee_end = end_off;

        let base = c.target_offset as u64;
        if c.body_subranges.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_SW_MISSING_BODY_SUBRANGES",
                format!(
                    "StoreWorld callee[{}] (`{}`) has empty body_subranges (silent full-span fallback is forbidden)",
                    c.callee_idx, c.name
                ),
            ));
        }
        validate_code_body_subranges(
            &c.body_subranges,
            c.byte_len as u64,
            &format!("StoreWorld callee[{}] (`{}`)", c.callee_idx, c.name),
        )
        .map_err(|e| PccElfError::new("E_PCC_SW_MISSING_BODY_SUBRANGES", e.message))?;
        for sub in &c.body_subranges {
            let CodeBodySubrange {
                start_offset,
                end_offset,
            } = *sub;
            let s = base.checked_add(start_offset).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                    format!(
                        "StoreWorld callee[{}] (`{}`) body_subrange start overflow",
                        c.callee_idx, c.name
                    ),
                )
            })?;
            let e = base.checked_add(end_offset).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                    format!(
                        "StoreWorld callee[{}] (`{}`) body_subrange end overflow",
                        c.callee_idx, c.name
                    ),
                )
            })?;
            subranges.push(CodeBodySubrange {
                start_offset: s,
                end_offset: e,
            });
        }
    }

    validate_code_body_subranges(&subranges, linked_len as u64, "StoreWorld artifact")
        .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_WITNESS_MISMATCH", e.message))?;
    Ok(subranges)
}

/// Independent dual-kernel recheck report (`nanoda_bin` 8 MB stack + `leanchecker-paranoid --fresh`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreWorldIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    /// Exact BLAKE3 digest of the `leanexport` NDJSON payload for this verification run (`R35 P2-3`).
    ///
    /// When `--register-store` is used, `StoreWorldCalleeRecord.export_blake3` pins this exact
    /// lifted registration export digest; strict coverage reports therefore require the matching
    /// registration receipt's `export_blake3` (ordinary unlifted verification runs intentionally
    /// produce a distinct export digest).
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
    /// Exact named theorem roots passed to `leanexport` and verified present in the exported
    /// closure before `nanoda_bin` 8 MiB recheck (including direct & transitive child obligations).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exported_theorem_roots: Vec<String>,
}

/// Extraction policy under which `verify-store-world-pcc` extracted verified bytes from `--elf`.
///
/// Modeled as a closed enum (never a raw `String`) so `pcc_store_world` and `pcc_report` enforce
/// exhaustive policy binding at compile time.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StoreWorldExtractionMode {
    #[serde(rename = "static_pvh_vaddr")]
    StaticPvhVaddr,
    #[serde(rename = "symbol")]
    DynamicSymbol,
}

impl StoreWorldExtractionMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StaticPvhVaddr => "static_pvh_vaddr",
            Self::DynamicSymbol => "symbol",
        }
    }
}

/// Internal verified ELF slice returned by `verify-store-world-pcc`'s loader-view extraction,
/// carrying non-optional `elf_blake3` and `extraction_mode` so missing ELF/policy binding on the
/// receipt construction path is a Rust compile error.
struct VerifiedStoreWorldSlice {
    vaddr_start: u64,
    bytes: Vec<u8>,
    elf_blake3: String,
    extraction_mode: StoreWorldExtractionMode,
}

/// Receipt returned on successful `noble-pcc verify-store-world-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyStoreWorldPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub trust_model: String,
    pub program: String,
    pub fn_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    /// Full BLAKE3 digest over the verified `--elf` image bytes.
    /// `#[serde(default)]` preserves backwards compat only for legacy non-strict JSON; strict
    /// provenance mode in `pcc_report` requires this to match `blake3(elf_bytes)` fail-closed.
    #[serde(default)]
    pub elf_blake3: String,
    /// Extraction policy (`"static_pvh_vaddr"` when `--vaddr` is set, `"symbol"` otherwise).
    /// Strict provenance mode in `pcc_report` requires this field and re-enforces
    /// `enforce_static_pvh_vaddr_policy(elf_bytes)` whenever `StaticPvhVaddr`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub extraction_mode: Option<StoreWorldExtractionMode>,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub linked_text_blake3: String,
    pub raw_linked_text_blake3: String,
    pub verified_linked_text_hex: String,
    pub vaddr_start: u64,
    pub vaddr_end: u64,
    pub callees: Vec<VerifiedStoreWorldCalleeInfo>,
    /// Verifier-emitted canonical call-site-to-callee map in deterministic source order
    /// (`site_0`, `site_1`, ...) for exact 1-to-1 site-level linkset closure (R23 P1 #1).
    #[serde(default)]
    pub call_sites: Vec<VerifiedCallSiteInfo>,
    /// Complete sorted deduplicated transitive ISA feature set required by this StoreWorld
    /// function and all of its direct and transitive builtin + `ssa:...` callees (R19 P1 #2).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub transitive_isa_required: Vec<String>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    /// Honest disclosure of whether `sw_inclusive_resource_sound` (`validateStoreWorldLinked_inclusive_sound`)
    /// was generated, axiom-audited, and dual-kernel verified (`totalSteps ≤ swInclusiveStepBound`).
    #[serde(default)]
    pub inclusive_resource_verified: bool,
    /// Honest disclosure of whether `sw_entry_pre_nonvacuous` (`checkSWEntryPreSat_sound_full`)
    /// was generated, axiom-audited, and dual-kernel verified, proving the program's entry
    /// precondition + stack alignment/disjointness is constructively satisfiable (non-vacuous).
    #[serde(default)]
    pub entry_pre_nonvacuous_verified: bool,
    /// Observed per-module BLAKE3 digests of the base semantics `.olean`s used in this run.
    /// Diagnostic/observed only; for release pinning, consume `authenticated_base_olean_pins`!
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub base_olean_pins: BTreeMap<String, String>,
    /// Authenticated per-module BLAKE3 digests of the base semantics `.olean`s, populated ONLY
    /// when ALL THREE release-pinning conditions hold (R11 P1 #2):
    /// 1. `base_oleans_authenticated == true` (cold build from pinned `src_snapshot/` or warm
    ///    reuse verified against explicit `--require-pinned-oleans --expected-olean-blake3` pins),
    /// 2. `semantics_pinned && !allow_unpinned_semantics`, AND
    /// 3. strict release Lean 4.35 trust (`!allow_unpinned_lean` and exact
    ///    `PINNED_LEAN_435_BINARY_SHA256` / `PINNED_LIBLEANSHARED_435_SHA256`).
    ///
    /// Always `None` on diagnostic/unpinned runs or unauthenticated warm cache reuse.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub authenticated_base_olean_pins: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<StoreWorldIndependentKernelReport>,
    /// Exact raw BLAKE3 digest of the committed `PinnedBuiltinStoreWorldManifestFile` written
    /// when `--write-builtin-manifest` + `--expected-builtin-sw-manifest-blake3` was supplied
    /// (`R35 P1-1`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub builtin_manifest_blake3: Option<String>,
    /// Exact canonical BLAKE3 digest (`cert_blake3`) of the authenticated `sw-base-cert.json`
    /// when verified against a certified `X86_64StoreWorldSem` base cache (`--certified-base-cache`).
    /// Always `None` on full-paranoid or uncached runs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_cert_blake3: Option<String>,
    /// Canonical `ReleaseReceipt::receipt_blake3()` minted ONLY when `ReleaseChecker::certify`
    /// succeeds under pinned triple-kernel release custody (`None` on dev/unpinned/single-kernel runs).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    /// Full v2 triple-kernel `ReleaseReceipt` minted ONLY when `ReleaseChecker::certify`
    /// succeeds under pinned release custody (`None` on dev/unpinned/single-kernel runs or
    /// when deserialized from untrusted JSON — readers MUST parse `release_receipt` as
    /// `UntrustedReceipt` and revalidate via `UntrustedReceipt::revalidate_against`).
    #[serde(skip_serializing_if = "Option::is_none", skip_deserializing)]
    pub release_receipt: Option<ReleaseReceipt>,
}

/// Metadata emitted when `verify-store-world-pcc --register-store` atomically publishes a
/// dual-kernel-verified `StoreWorld` callee record + authenticated `.olean` sidecar.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegisteredStoreWorldCalleeReceipt {
    pub lean_module: String,
    pub olean_blake3: String,
    pub contract_digest: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub store_index_blake3: String,
}

// ============================================================================
// NSSA-2C: Certified Mutable `StoreWorld` Callee Store Admission & Binding
// ============================================================================

/// Consumer-derived canonical Lean identifiers for a certified mutable `StoreWorld` callee.
///
/// Keyed by the FULL contract-and-implementation-and-semantics identity
/// `BLAKE3("noble-sw-module/v1", contract_core_digest || linked_text_blake3 || semantics_blake3)[..16]`
/// so two distinct verified contracts for identical machine bytes coexist cleanly without
/// colliding or overwriting each other!
///
/// All fields are private so the Lean renderer and store publisher can NEVER consume raw
/// unvalidated disk strings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalStoreWorldCalleeIds {
    lean_module: String,
    lean_callee_fn: String,
    lean_contract_theorem: String,
    lean_frame_theorem: String,
    lean_resource_theorem: String,
}

impl CanonicalStoreWorldCalleeIds {
    /// Derive canonical Lean identifiers from `(contract_core_digest, linked_text_blake3, semantics_blake3)`.
    pub fn from_identity_hashes(
        contract_core_digest: &str,
        linked_text_blake3: &str,
        semantics_blake3: &str,
    ) -> Result<Self, PccElfError> {
        for (label, h) in [
            ("contract_core_digest", contract_core_digest),
            ("linked_text_blake3", linked_text_blake3),
            ("semantics_blake3", semantics_blake3),
        ] {
            if h.len() != 64 || !h.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err(PccElfError::new(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!("invalid {label} `{h}` (expected 64 hex chars)"),
                ));
            }
        }
        let mut buf = Vec::with_capacity(200);
        buf.extend_from_slice(contract_core_digest.as_bytes());
        buf.push(0);
        buf.extend_from_slice(linked_text_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(semantics_blake3.as_bytes());
        buf.push(0);
        let id = blake3_domain(PCC_SW_MODULE_ID_DOMAIN, &buf);
        let lean_module = format!("NoblePccSW_{}", &id[..16]);
        Ok(Self {
            lean_callee_fn: format!("{lean_module}_as_sw_callee"),
            lean_contract_theorem: format!("{lean_module}_lifted_contract"),
            lean_frame_theorem: format!("{lean_module}_lifted_frame_preserving"),
            lean_resource_theorem: format!("{lean_module}_lifted_resource_sound"),
            lean_module,
        })
    }
}

pub struct DeriveValidateSwCalleeIdsInput<'a> {
    pub contract_core_digest: &'a str,
    pub linked_text_blake3: &'a str,
    pub semantics_blake3: &'a str,
    pub record_module: &'a str,
    pub record_callee_fn: &'a str,
    pub record_contract_theorem: &'a str,
    pub record_frame_theorem: &'a str,
    pub record_resource_theorem: &'a str,
}

impl CanonicalStoreWorldCalleeIds {
    /// Derive canonical identifiers from the cryptographic identity triple and fail-closed with
    /// `E_PCC_SW_CALLEE_BINDING_MISMATCH` if ANY persisted record field deviates.
    pub fn derive_and_validate(
        input: DeriveValidateSwCalleeIdsInput<'_>,
    ) -> Result<Self, PccElfError> {
        let DeriveValidateSwCalleeIdsInput {
            contract_core_digest,
            linked_text_blake3,
            semantics_blake3,
            record_module,
            record_callee_fn,
            record_contract_theorem,
            record_frame_theorem,
            record_resource_theorem,
        } = input;
        let canon = Self::from_identity_hashes(
            contract_core_digest,
            linked_text_blake3,
            semantics_blake3,
        )?;
        if record_module != canon.lean_module
            || record_callee_fn != canon.lean_callee_fn
            || record_contract_theorem != canon.lean_contract_theorem
            || record_frame_theorem != canon.lean_frame_theorem
            || record_resource_theorem != canon.lean_resource_theorem
        {
            return Err(PccElfError::new(
                "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                format!(
                    "StoreWorld callee Lean identifiers disagree with canonical identity `{}` (got module=`{record_module}`, fn=`{record_callee_fn}`, contract=`{record_contract_theorem}`, frame=`{record_frame_theorem}`, resource=`{record_resource_theorem}`)",
                    canon.lean_module
                ),
            ));
        }
        Ok(canon)
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn lean_callee_fn(&self) -> &str {
        &self.lean_callee_fn
    }

    pub fn lean_contract_theorem(&self) -> &str {
        &self.lean_contract_theorem
    }

    pub fn lean_frame_theorem(&self) -> &str {
        &self.lean_frame_theorem
    }

    pub fn lean_resource_theorem(&self) -> &str {
        &self.lean_resource_theorem
    }
}

/// Cryptographic sidecar (`<lean_module>.olean.binding.json`) authenticating a registered
/// `StoreWorld` callee's `.olean` against its exact SSA, machine bytes, contract digest,
/// semantics closure, and dual-kernel provenance.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldOleanBinding {
    pub schema: String,
    pub lean_module: String,
    pub olean_blake3: String,
    pub ssa_blake3: String,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub contract_digest: String,
    pub semantics_closure_blake3: String,
    pub independent_kernel_verified: bool,
    pub trust_model: String,
    pub binding_blake3: String,
}

/// Authenticated in-memory `.olean` + consumer-derived canonical IDs for an explicitly admitted
/// `StoreWorld` callee ready for private `0o400`/`0o500` staging (zero TOCTOU!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedStoreWorldCalleeOlean {
    canon_ids: CanonicalStoreWorldCalleeIds,
    olean: VerifiedOleanBytes,
}

impl AdmittedStoreWorldCalleeOlean {
    pub fn from_verified(
        canon_ids: CanonicalStoreWorldCalleeIds,
        olean: VerifiedOleanBytes,
    ) -> Self {
        Self { canon_ids, olean }
    }

    pub fn canon_ids(&self) -> &CanonicalStoreWorldCalleeIds {
        &self.canon_ids
    }

    pub fn lean_module(&self) -> &str {
        self.canon_ids.lean_module()
    }

    pub fn olean(&self) -> &VerifiedOleanBytes {
        &self.olean
    }
}

/// Encode `StoreWorldEntryPre` exhaustively (ZERO `..` wildcards!).
fn encode_sw_entry_pre_for_digest(pre: &StoreWorldEntryPre, buf: &mut Vec<u8>) {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    buf.push(u8::from(*has_world_token));
    buf.extend_from_slice(&(readable_const.len() as u64).to_le_bytes());
    for &(a, n) in readable_const {
        buf.extend_from_slice(&(a as u64).to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(&(writable_const.len() as u64).to_le_bytes());
    for &(a, n) in writable_const {
        buf.extend_from_slice(&(a as u64).to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(&(readable_slices.len() as u64).to_le_bytes());
    for &(p, l, m) in readable_slices {
        buf.extend_from_slice(&(p as u64).to_le_bytes());
        buf.extend_from_slice(&(l as u64).to_le_bytes());
        buf.extend_from_slice(&m.to_le_bytes());
    }
    buf.extend_from_slice(&(writable_tables.len() as u64).to_le_bytes());
    for t in writable_tables {
        let noble_ssa::nssa_store_world_ir::WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = t;
        buf.extend_from_slice(&(*ptr_arg as u64).to_le_bytes());
        buf.extend_from_slice(&(*cap_arg as u64).to_le_bytes());
        buf.extend_from_slice(&elem_stride.to_le_bytes());
        buf.extend_from_slice(&max_cap.to_le_bytes());
    }
    buf.extend_from_slice(&(arg_bounds.len() as u64).to_le_bytes());
    for &(a, lo, hi) in arg_bounds {
        buf.extend_from_slice(&(a as u64).to_le_bytes());
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }
}

/// Compute the core contract-and-implementation digest BEFORE Lean module ID derivation.
pub fn compute_store_world_contract_core_digest(
    parsed: &StoreWorldSsaProgram,
    raw_text_blake3: &str,
    text_blake3: &str,
) -> String {
    let mut buf = Vec::with_capacity(512);
    buf.extend_from_slice(&(parsed.arity() as u64).to_le_bytes());
    buf.extend_from_slice(&(parsed.frame_bytes() as u64).to_le_bytes());
    buf.extend_from_slice(&(parsed.static_stack_bound_bytes() as u64).to_le_bytes());
    buf.extend_from_slice(&(parsed.depth() as u64).to_le_bytes());
    buf.extend_from_slice(parsed.derived_isa_required().as_str().as_bytes());
    buf.push(0);
    buf.extend_from_slice(parsed.ssa_blake3().as_bytes());
    buf.push(0);
    buf.extend_from_slice(raw_text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(text_blake3.as_bytes());
    buf.push(0);
    encode_sw_entry_pre_for_digest(parsed.entry_pre(), &mut buf);
    buf.extend_from_slice(&(parsed.sw_callees().len() as u64).to_le_bytes());
    for c in parsed.sw_callees() {
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes());
        buf.push(0);
    }
    blake3_domain(PCC_SW_CONTRACT_CORE_DOMAIN, &buf)
}

/// Compute the exhaustive domain-separated BLAKE3 contract digest over EVERY field of
/// `StoreWorldCalleeRecord` and `StoreWorldCalleeOrigin` (ZERO `..` wildcards!).
pub fn compute_store_world_callee_contract_digest(
    rec: &StoreWorldCalleeRecord,
) -> Result<String, PccElfError> {
    let StoreWorldCalleeRecord {
        origin,
        program,
        canonical_name,
        depth,
        arity,
        frame_bytes,
        static_stack_bytes,
        isa_required,
        ssa_blake3,
        stmt_blake3,
        raw_text_blake3,
        text_blake3,
        text_bytes,
        text_hex,
        body_subranges,
        entry_pre,
        independent_kernel_verified,
        trust_model,
        export_blake3,
        semantics_closure_blake3,
        dependency_sw_hashes,
    } = rec;

    let mut buf = Vec::with_capacity(512);
    // R8 P1 #2: `canonical_name` is a non-semantic alpha-renamable display label; excluded so
    // module ID, store index key, and sidecar binding digest are 100% alpha-invariant and
    // two alpha-equivalent functions share ONE immutable content-addressed entry.
    // R32 P1-C: bind explicit canonical program kind (`"ssa"` vs built-in `"wire_echo_be"` /
    // `"kv_wire_tx"`) AND consumer-owned Lean `stmt_blake3` directly into the contract digest!
    let _ = canonical_name;
    buf.extend_from_slice(canonical_sw_program_kind(program).as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(*depth as u64).to_le_bytes());
    buf.extend_from_slice(&(*arity as u64).to_le_bytes());
    buf.extend_from_slice(&(*frame_bytes as u64).to_le_bytes());
    buf.extend_from_slice(&(*static_stack_bytes as u64).to_le_bytes());
    buf.extend_from_slice(isa_required.as_str().as_bytes());
    buf.push(0);
    buf.extend_from_slice(ssa_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(stmt_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(raw_text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(text_bytes.len() as u64).to_le_bytes());
    let _ = text_hex; // cryptographically equivalent to text_bytes (verified by verify_record_integrity)
    buf.extend_from_slice(&(body_subranges.len() as u64).to_le_bytes());
    for sub in body_subranges {
        let CodeBodySubrange {
            start_offset,
            end_offset,
        } = *sub;
        buf.extend_from_slice(&start_offset.to_le_bytes());
        buf.extend_from_slice(&end_offset.to_le_bytes());
    }
    encode_sw_entry_pre_for_digest(entry_pre, &mut buf);
    buf.push(u8::from(*independent_kernel_verified));
    buf.extend_from_slice(trust_model.as_bytes());
    buf.push(0);
    match export_blake3 {
        Some(exp) => {
            buf.push(1);
            buf.extend_from_slice(exp.as_bytes());
        }
        None => {
            buf.push(0);
        }
    }
    buf.push(0);
    buf.extend_from_slice(semantics_closure_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(dependency_sw_hashes.len() as u64).to_le_bytes());
    for h in dependency_sw_hashes {
        buf.extend_from_slice(h.as_bytes());
        buf.push(0);
    }

    match origin {
        StoreWorldCalleeOrigin::Builtin { name } => {
            return Err(PccElfError::new(
                "E_SW_STORE_BUILTIN_FORBIDDEN",
                format!("cannot compute contract digest for forbidden Builtin `{name}`"),
            ));
        }
        StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: origin_depth,
            lean_module,
            lean_callee_fn,
            lean_contract_theorem,
            lean_frame_theorem,
            lean_resource_theorem,
            olean_dir,
            olean_blake3,
            callee_target_offsets,
            parsed_prog,
        } => {
            buf.push(1);
            buf.extend_from_slice(&(*origin_depth as u64).to_le_bytes());
            buf.extend_from_slice(lean_module.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_callee_fn.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_contract_theorem.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_frame_theorem.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_resource_theorem.as_bytes());
            buf.push(0);
            // `olean_dir` is host-local and `olean_blake3` is bound by `StoreWorldOleanBinding`;
            // bind both explicitly with ZERO `..` wildcard.
            let _ = (olean_dir, olean_blake3);
            buf.extend_from_slice(&(callee_target_offsets.len() as u64).to_le_bytes());
            for &(cidx, off) in callee_target_offsets {
                buf.extend_from_slice(&(cidx as u64).to_le_bytes());
                buf.extend_from_slice(&(off as u64).to_le_bytes());
            }
            // Non-semantic `parsed_prog.fn_name()` excluded for alpha-invariance (R8 P1 #2).
            buf.extend_from_slice(&(parsed_prog.arity() as u64).to_le_bytes());
            buf.extend_from_slice(&(parsed_prog.num_slots() as u64).to_le_bytes());
            buf.extend_from_slice(&(parsed_prog.ret_slot() as u64).to_le_bytes());
            buf.extend_from_slice(parsed_prog.ssa_blake3().as_bytes());
            buf.push(0);
        }
    }

    Ok(blake3_domain(PCC_SW_CONTRACT_DIGEST_DOMAIN, &buf))
}

pub struct SwOleanBindingDigestInput<'a> {
    pub olean_blake3: &'a str,
    pub ssa_blake3: &'a str,
    pub text_blake3: &'a str,
    pub raw_text_blake3: &'a str,
    pub contract_digest: &'a str,
    pub semantics_closure_blake3: &'a str,
    pub lean_module: &'a str,
    pub independent_kernel_verified: bool,
    pub trust_model: &'a str,
}

pub fn compute_sw_olean_binding_blake3(input: SwOleanBindingDigestInput<'_>) -> String {
    let SwOleanBindingDigestInput {
        olean_blake3,
        ssa_blake3,
        text_blake3,
        raw_text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
        independent_kernel_verified,
        trust_model,
    } = input;
    let ind_flag = if independent_kernel_verified { "1" } else { "0" };
    let mut buf = Vec::with_capacity(512);
    for part in [
        SW_OLEAN_BINDING_SCHEMA,
        olean_blake3,
        ssa_blake3,
        text_blake3,
        raw_text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
        ind_flag,
        trust_model,
    ] {
        buf.extend_from_slice(part.as_bytes());
        buf.push(0);
    }
    blake3_domain(PCC_SW_OLEAN_BINDING_DOMAIN, &buf)
}

/// Parsed `--expected-dest-store-blake3 <HEX|absent>` destination store provenance pin (R10 P1-1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExpectedDestStorePin {
    /// Destination store index MUST NOT exist on disk yet.
    Absent,
    /// Destination store index MUST exist on disk and match this exact BLAKE3 hex digest.
    Exact(Blake3Hex),
}

/// Parse `--expected-dest-store-blake3 <HEX|absent>` fail-closed.
pub fn parse_expected_dest_store_pin(raw: &str) -> Result<ExpectedDestStorePin, PccElfError> {
    let trimmed = raw.trim();
    if trimmed.eq_ignore_ascii_case("absent") {
        return Ok(ExpectedDestStorePin::Absent);
    }
    let lower = trimmed.to_ascii_lowercase();
    Blake3Hex::parse(&lower)
        .map(ExpectedDestStorePin::Exact)
        .map_err(|_| {
            PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "invalid --expected-dest-store-blake3 `{raw}` (expected `absent` or 64 hex chars)"
                ),
            )
        })
}

/// Fail-closed pre-flight gate for external `--callee-store` index pinning (R8 P0 + R10 P1-3).
///
/// Rejects ANY `--callee-store` lacking `--expected-callee-store-blake3` BEFORE rendering or
/// importing any `.olean` into Lean with `E_PCC_CALLEE_STORE_PIN_REQUIRED`, UNLESS explicit
/// `--allow-unpinned-callee-store` diagnostic opt-in is passed (and `--require-pinned-store` is
/// not set).
pub fn validate_callee_store_pin(
    actual_store_blake3: Option<&str>,
    expected_pin: Option<&str>,
    require_pinned_store: bool,
    allow_unpinned_callee_store: bool,
) -> Result<(), PccElfError> {
    if let Some(raw_pin) = expected_pin {
        let pin = raw_pin.trim().to_ascii_lowercase();
        if pin.len() != 64 || !pin.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_STORE_PIN_MISMATCH",
                format!(
                    "invalid --expected-callee-store-blake3 `{raw_pin}` (expected 64 hex chars)"
                ),
            ));
        }
        let Some(actual) = actual_store_blake3 else {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_STORE_PIN_MISMATCH",
                "--expected-callee-store-blake3 was supplied without --callee-store",
            ));
        };
        if actual != pin {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_STORE_PIN_MISMATCH",
                format!(
                    "callee store index BLAKE3 ({actual}) disagrees with --expected-callee-store-blake3 ({pin})"
                ),
            ));
        }
    } else if actual_store_blake3.is_some()
        && (require_pinned_store || !allow_unpinned_callee_store)
    {
        return Err(PccElfError::new(
            "E_PCC_CALLEE_STORE_PIN_REQUIRED",
            "--callee-store requires --expected-callee-store-blake3 <HEX> before importing any .olean (pass --allow-unpinned-callee-store only for downgraded unpinned-dev diagnostics)",
        ));
    }
    Ok(())
}

/// Fail-closed pre-flight gate for `--register-store` on `verify-store-world-pcc`.
pub fn validate_sw_register_store_gate(
    register_store: Option<&Path>,
    independent_kernel: bool,
    allow_unpinned_callee_store: bool,
    expected_dest_store_blake3: Option<&str>,
    trust: &LeanTrustOptions,
) -> Result<Option<ExpectedDestStorePin>, PccElfError> {
    let parsed_dest_pin = match expected_dest_store_blake3 {
        Some(raw) => Some(parse_expected_dest_store_pin(raw)?),
        None => None,
    };
    if register_store.is_none() {
        if parsed_dest_pin.is_some() {
            return Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                "--expected-dest-store-blake3 was supplied without --register-store",
            ));
        }
        return Ok(None);
    }
    if allow_unpinned_callee_store {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
            "--register-store forbids --allow-unpinned-callee-store",
        ));
    }
    if trust.allow_unpinned_base_cache {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
            "--register-store forbids --allow-unpinned-base-cache",
        ));
    }
    if !independent_kernel {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            "--register-store requires --independent-kernel (strict Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid --fresh)",
        ));
    }
    if trust.allow_unpinned_semantics
        || trust.allow_unpinned_lean
        || !is_pinned_release_lean_trust(trust, PINNED_LEAN_435_BINARY_SHA256)
    {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
            "--register-store requires strict pinned Lean 4.35 release trust and PINNED_STORE_WORLD_SEMANTICS_BLAKE3 (cannot combine with --allow-unpinned-semantics, --allow-unpinned-lean, or custom Lean binary pins)",
        ));
    }
    Ok(parsed_dest_pin)
}

/// Authenticate a persisted `StoreWorldCalleeRecord`'s `.olean` file and cryptographic binding
/// sidecar ONCE into `AdmittedStoreWorldCalleeOlean` (zero TOCTOU, rejecting symlinks, `Builtin`
/// origins, unpinned trust, and any digest/identifier mismatch fail-closed).
pub fn verify_and_read_sw_callee_olean_binding_with_trust(
    rec: &StoreWorldCalleeRecord,
    expected_semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<AdmittedStoreWorldCalleeOlean, PccElfError> {
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth: _,
        lean_module,
        lean_callee_fn,
        lean_contract_theorem,
        lean_frame_theorem,
        lean_resource_theorem,
        olean_dir,
        olean_blake3,
        callee_target_offsets: _,
        parsed_prog,
    } = &rec.origin
    else {
        return Err(PccElfError::new(
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!(
                "StoreWorld callee `{}` has forbidden non-CertifiedStoreWorld origin",
                rec.canonical_name
            ),
        ));
    };

    if rec.body_subranges.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_SW_MISSING_BODY_SUBRANGES",
            format!(
                "StoreWorld callee `{}` has empty body_subranges",
                rec.canonical_name
            ),
        ));
    }
    validate_code_body_subranges(
        &rec.body_subranges,
        rec.text_bytes.len() as u64,
        &format!("StoreWorld callee `{}`", rec.canonical_name),
    )
    .map_err(|e| PccElfError::new("E_PCC_SW_MISSING_BODY_SUBRANGES", e.message))?;

    StoreWorldCalleeStore::verify_record_integrity(rec).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "StoreWorld callee `{}` integrity check failed: {}",
                rec.canonical_name, e.message
            ),
        )
    })?;

    if !rec.independent_kernel_verified {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            format!(
                "StoreWorld callee `{}` lacks independent_kernel_verified=true",
                rec.canonical_name
            ),
        ));
    }
    if !(trust.allow_unpinned_semantics || trust.allow_unpinned_lean)
        && rec.trust_model != RELEASE_TRUST_MODEL
        && rec.trust_model != LEGACY_DUAL_KERNEL_TRUST_MODEL
    {
        return Err(PccElfError::new(
            "E_PCC_UNPINNED_CALLEE_STORE_ENTRY",
            format!(
                "StoreWorld callee `{}` has non-pinned trust_model `{}` (strict mode requires `{RELEASE_TRUST_MODEL}` or historical `{LEGACY_DUAL_KERNEL_TRUST_MODEL}`)",
                rec.canonical_name, rec.trust_model
            ),
        ));
    }
    if rec.semantics_closure_blake3 != expected_semantics_blake3 {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "StoreWorld callee `{}` semantics_closure_blake3 ({}) disagrees with current closure ({expected_semantics_blake3})",
                rec.canonical_name, rec.semantics_closure_blake3
            ),
        ));
    }

    let core_digest = compute_store_world_contract_core_digest(
        parsed_prog,
        rec.raw_text_blake3.as_str(),
        rec.text_blake3.as_str(),
    );
    let canon_ids = CanonicalStoreWorldCalleeIds::derive_and_validate(
        DeriveValidateSwCalleeIdsInput {
            contract_core_digest: &core_digest,
            linked_text_blake3: rec.text_blake3.as_str(),
            semantics_blake3: expected_semantics_blake3,
            record_module: lean_module,
            record_callee_fn: lean_callee_fn,
            record_contract_theorem: lean_contract_theorem,
            record_frame_theorem: lean_frame_theorem,
            record_resource_theorem: lean_resource_theorem,
        },
    )?;

    let (Some(dir), Some(expected_olean_hash)) = (olean_dir.as_deref(), olean_blake3.as_deref())
    else {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "StoreWorld callee `{}` missing required olean_dir or olean_blake3 pin",
                rec.canonical_name
            ),
        ));
    };

    let olean_path = Path::new(dir).join(format!("{}.olean", canon_ids.lean_module()));
    let olean_meta = fs::symlink_metadata(&olean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!("missing StoreWorld callee olean {}: {e}", olean_path.display()),
        )
    })?;
    if olean_meta.file_type().is_symlink() || !olean_meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "StoreWorld callee olean {} must be a regular non-symlink file",
                olean_path.display()
            ),
        ));
    }
    let olean_bytes = fs::read(&olean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!("failed reading StoreWorld callee olean {}: {e}", olean_path.display()),
        )
    })?;
    let verified_olean = VerifiedOleanBytes::from_authenticated_bytes(
        olean_bytes,
        expected_olean_hash,
        "E_PCC_SW_OLEAN_HASH_MISMATCH",
        &format!("tampered StoreWorld callee olean `{}.olean`", canon_ids.lean_module()),
    )?;

    let binding_path =
        Path::new(dir).join(format!("{}.olean.binding.json", canon_ids.lean_module()));
    let binding_meta = fs::symlink_metadata(&binding_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "missing StoreWorld callee binding sidecar {}: {e}",
                binding_path.display()
            ),
        )
    })?;
    if binding_meta.file_type().is_symlink() || !binding_meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "StoreWorld callee binding sidecar {} must be a regular non-symlink file",
                binding_path.display()
            ),
        ));
    }
    let binding_raw = fs::read_to_string(&binding_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "failed reading StoreWorld callee binding sidecar {}: {e}",
                binding_path.display()
            ),
        )
    })?;
    let binding: StoreWorldOleanBinding = serde_json::from_str(&binding_raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "malformed StoreWorld callee binding sidecar {}: {e}",
                binding_path.display()
            ),
        )
    })?;

    let expected_contract_digest = compute_store_world_callee_contract_digest(rec)?;
    let expected_binding_b3 = compute_sw_olean_binding_blake3(SwOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(),
        ssa_blake3: rec.ssa_blake3.as_str(),
        text_blake3: rec.text_blake3.as_str(),
        raw_text_blake3: rec.raw_text_blake3.as_str(),
        contract_digest: &expected_contract_digest,
        semantics_closure_blake3: expected_semantics_blake3,
        lean_module: canon_ids.lean_module(),
        independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: &rec.trust_model,
    });
    if binding.schema != SW_OLEAN_BINDING_SCHEMA
        || binding.lean_module != canon_ids.lean_module()
        || binding.olean_blake3 != verified_olean.blake3()
        || binding.ssa_blake3 != rec.ssa_blake3.as_str()
        || binding.text_blake3 != rec.text_blake3.as_str()
        || binding.raw_text_blake3 != rec.raw_text_blake3.as_str()
        || binding.contract_digest != expected_contract_digest
        || binding.semantics_closure_blake3 != expected_semantics_blake3
        || !binding.independent_kernel_verified
        || binding.trust_model != rec.trust_model
        || binding.binding_blake3 != expected_binding_b3
    {
        return Err(PccElfError::new(
            "E_PCC_SW_OLEAN_HASH_MISMATCH",
            format!(
                "StoreWorld callee `{}` cryptographic binding sidecar mismatch",
                canon_ids.lean_module()
            ),
        ));
    }

    Ok(AdmittedStoreWorldCalleeOlean::from_verified(
        canon_ids,
        verified_olean,
    ))
}

/// Consumer-authenticated `StoreWorld` callee binding used to emit consumer-owned Lean
/// definitional equality theorems (`sw_callee_binding_*`) binding each imported `.olean`'s
/// `StoreWorldCallee` directly to `store_world_to_callee_contract` on the consumer-reconstructed
/// AST, entry precondition, machine bytes, and honest `execSWLinkedCalleeInclusiveFn` /
/// `peakStackSWLinkedCalleeInclusiveFn` executors (R8 P0).
#[derive(Clone, Debug)]
pub struct AuthenticatedSwCalleeBinding {
    pub canon_ids: CanonicalStoreWorldCalleeIds,
    pub record: StoreWorldCalleeRecord,
}

/// Recursively authenticate all direct and transitive `StoreWorld` callees referenced by `parsed`
/// from `sw_store` into in-memory `AdmittedStoreWorldCalleeOlean`s (returns direct callee binding
/// map keyed by `callee_idx` plus deduplicated list of all transitive admitted `.olean`s to stage).
fn authenticate_transitive_sw_callees(
    parsed: &StoreWorldSsaProgram,
    sw_store: Option<&StoreWorldCalleeStore>,
    expected_semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<
    (
        BTreeMap<usize, AuthenticatedSwCalleeBinding>,
        Vec<AdmittedStoreWorldCalleeOlean>,
    ),
    PccElfError,
> {
    if parsed.sw_callees().is_empty() {
        return Ok((BTreeMap::new(), Vec::new()));
    }
    let store = sw_store.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_SW_CALLEE_BINDING_MISMATCH",
            "StoreWorld program invokes `call_sw` but --callee-store was not supplied",
        )
    })?;

    let mut direct_bindings: BTreeMap<usize, AuthenticatedSwCalleeBinding> = BTreeMap::new();
    let mut visited: BTreeSet<(String, String)> = BTreeSet::new();
    let mut admitted_all: Vec<AdmittedStoreWorldCalleeOlean> = Vec::new();
    let mut worklist: Vec<(Option<usize>, String, String)> = parsed
        .sw_callees()
        .iter()
        .map(|c| {
            (
                Some(c.callee_idx),
                c.ssa_blake3.as_str().to_string(),
                c.raw_text_blake3.as_str().to_string(),
            )
        })
        .collect();

    while let Some((direct_idx, ssa_b3, raw_b3)) = worklist.pop() {
        let rec = store
            .find_by_ssa_and_raw_hash(&ssa_b3, &raw_b3)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!(
                        "StoreWorld callee (ssa={ssa_b3}, raw={raw_b3}) missing from --callee-store"
                    ),
                )
            })?;
        if !rec.program.starts_with("ssa:") {
            return Err(PccElfError::new(
                "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                format!(
                    "StoreWorld callee `{}` (program=`{}`) is a built-in program record and cannot be bound as an `ssa:*` call_sw AST callee",
                    rec.canonical_name, rec.program
                ),
            ));
        }
        let admitted = verify_and_read_sw_callee_olean_binding_with_trust(
            rec,
            expected_semantics_blake3,
            trust,
        )?;
        if let Some(idx) = direct_idx {
            direct_bindings.insert(
                idx,
                AuthenticatedSwCalleeBinding {
                    canon_ids: admitted.canon_ids().clone(),
                    record: rec.clone(),
                },
            );
        }
        let key = (ssa_b3, raw_b3);
        if visited.insert(key) {
            if let StoreWorldCalleeOrigin::CertifiedStoreWorld { parsed_prog, .. } = &rec.origin {
                for child in parsed_prog.sw_callees() {
                    worklist.push((
                        None,
                        child.ssa_blake3.as_str().to_string(),
                        child.raw_text_blake3.as_str().to_string(),
                    ));
                }
            }
            admitted_all.push(admitted);
        }
    }

    Ok((direct_bindings, admitted_all))
}

/// Write bytes into a unique exclusive (`create_new(true)`) temporary file inside `dir`,
/// using PID + wall-clock nanos + atomic counter (NEVER PID-only!).
pub(crate) fn write_unique_exclusive_tmp(
    dir: &Path,
    prefix: &str,
    bytes: &[u8],
) -> Result<PathBuf, PccElfError> {
    let pid = std::process::id();
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    for _ in 0..64 {
        let seq = STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_path = dir.join(format!(".{prefix}.tmp.{pid}.{nanos}.{seq}"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&tmp_path)
        {
            Ok(mut f) => {
                if let Err(e) = f.write_all(bytes).and_then(|()| f.sync_all()) {
                    drop(f);
                    let _ = fs::remove_file(&tmp_path);
                    return Err(PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed writing exclusive tmp {}: {e}", tmp_path.display()),
                    ));
                }
                return Ok(tmp_path);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating exclusive tmp {}: {e}", tmp_path.display()),
                ));
            }
        }
    }
    Err(PccElfError::new(
        "E_PCC_TEMP_IO",
        format!("exhausted retries creating unique exclusive tmp for `{prefix}`"),
    ))
}

/// Publish an immutable file with atomic no-replace semantics (`hard_link` from unique exclusive
/// temp file). If `dest` already exists, verifies byte-for-byte equality else fails closed with
/// `E_SW_STORE_HASH_MISMATCH` without ever overwriting `dest` (`R9 P1 #3`).
pub(crate) fn publish_immutable_no_replace(
    dir: &Path,
    dest: &Path,
    tmp_prefix: &str,
    bytes: &[u8],
    label: &str,
) -> Result<(), PccElfError> {
    let tmp_path = write_unique_exclusive_tmp(dir, tmp_prefix, bytes)?;
    match fs::hard_link(&tmp_path, dest) {
        Ok(()) => {
            let _ = fs::remove_file(&tmp_path);
            Ok(())
        }
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            let _ = fs::remove_file(&tmp_path);
            let meta = fs::symlink_metadata(dest).map_err(|me| {
                PccElfError::new(
                    "E_SW_STORE_HASH_MISMATCH",
                    format!("failed stat on existing immutable {label} {}: {me}", dest.display()),
                )
            })?;
            if meta.file_type().is_symlink() || !meta.is_file() {
                return Err(PccElfError::new(
                    "E_SW_STORE_HASH_MISMATCH",
                    format!(
                        "existing immutable {label} {} is not a regular non-symlink file",
                        dest.display()
                    ),
                ));
            }
            let existing = fs::read(dest).map_err(|re| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed reading existing immutable {label} {}: {re}", dest.display()),
                )
            })?;
            if existing != bytes {
                return Err(PccElfError::new(
                    "E_SW_STORE_HASH_MISMATCH",
                    format!(
                        "refusing to overwrite existing immutable {label} {} with different content",
                        dest.display()
                    ),
                ));
            }
            Ok(())
        }
        Err(e) => {
            let _ = fs::remove_file(&tmp_path);
            Err(PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed no-replace publish of {label} {}: {e}", dest.display()),
            ))
        }
    }
}

/// Resolve whether `callee_store` and `register_store` target the exact same store JSON file.
fn same_store_json_path(a: &Path, b: &Path) -> bool {
    let (a_json, a_dir) = StoreWorldCalleeStore::resolve_store_paths(a);
    let (b_json, b_dir) = StoreWorldCalleeStore::resolve_store_paths(b);
    if let (Ok(ca), Ok(cb)) = (fs::canonicalize(&a_json), fs::canonicalize(&b_json)) {
        return ca == cb;
    }
    if let (Ok(da), Ok(db), Some(na), Some(nb)) = (
        fs::canonicalize(&a_dir),
        fs::canonicalize(&b_dir),
        a_json.file_name(),
        b_json.file_name(),
    ) {
        return da == db && na == nb;
    }
    a_json == b_json
}

/// Enforce R10 P1-1 destination store provenance rules against the observed on-disk digest
/// `prior_index_blake3` (`None` if destination index is absent, `Some(hex)` if nonempty):
/// - Absent destination: allows `ExpectedDestStorePin::Absent` or omitted pin; rejects any hex pin
///   with `E_PCC_DEST_STORE_PIN_MISMATCH`.
/// - Nonempty destination: REQUIRES an explicit matching prior digest (either
///   `--expected-dest-store-blake3 <HEX>` or `--expected-callee-store-blake3 <HEX>` when input
///   and destination canonicalize to the exact same store path); rejects unpinned nonempty
///   destinations with `E_PCC_DEST_STORE_PIN_REQUIRED` and mismatched digests (including
///   `--expected-dest-store-blake3 absent`) with `E_PCC_DEST_STORE_PIN_MISMATCH`.
fn resolve_dest_store_prior_pin(
    prior_index_blake3: Option<&str>,
    expected_dest_pin: Option<&ExpectedDestStorePin>,
    same_path_callee_pin: Option<&str>,
) -> Result<StoreWorldPriorPin, PccElfError> {
    let parsed_same_path_callee_pin: Option<Blake3Hex> = match same_path_callee_pin {
        Some(raw) => Some(
            Blake3Hex::parse(&raw.trim().to_ascii_lowercase()).map_err(|_| {
                PccElfError::new(
                    "E_PCC_CALLEE_STORE_PIN_MISMATCH",
                    format!("invalid --expected-callee-store-blake3 `{raw}`"),
                )
            })?,
        ),
        None => None,
    };
    if let (Some(dest_pin), Some(callee_pin)) = (expected_dest_pin, &parsed_same_path_callee_pin) {
        match dest_pin {
            ExpectedDestStorePin::Absent => {
                return Err(PccElfError::new(
                    "E_PCC_DEST_STORE_PIN_MISMATCH",
                    format!(
                        "--expected-dest-store-blake3 absent conflicts with --expected-callee-store-blake3 {} on the same store path",
                        callee_pin.as_str()
                    ),
                ));
            }
            ExpectedDestStorePin::Exact(dest_hex) if dest_hex != callee_pin => {
                return Err(PccElfError::new(
                    "E_PCC_DEST_STORE_PIN_MISMATCH",
                    format!(
                        "--expected-dest-store-blake3 ({}) conflicts with --expected-callee-store-blake3 ({}) on the same store path",
                        dest_hex.as_str(),
                        callee_pin.as_str()
                    ),
                ));
            }
            ExpectedDestStorePin::Exact(_) => {}
        }
    }

    match prior_index_blake3 {
        None => match expected_dest_pin {
            Some(ExpectedDestStorePin::Exact(exp)) => Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination StoreWorld store index is absent, but --expected-dest-store-blake3 `{}` was supplied",
                    exp.as_str()
                ),
            )),
            Some(ExpectedDestStorePin::Absent) => Ok(StoreWorldPriorPin::Absent),
            None => {
                // R11 P1 #1: a supplied same-path callee digest MUST NEVER resolve to Absent!
                if let Some(callee_hex) = parsed_same_path_callee_pin {
                    Err(PccElfError::new(
                        "E_PCC_DEST_STORE_PIN_MISMATCH",
                        format!(
                            "destination StoreWorld store index is absent, disagreeing with same-path --expected-callee-store-blake3 `{}`",
                            callee_hex.as_str()
                        ),
                    ))
                } else {
                    Ok(StoreWorldPriorPin::Absent)
                }
            }
        },
        Some(actual) => match expected_dest_pin {
            Some(ExpectedDestStorePin::Absent) => Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination StoreWorld store index already exists (BLAKE3 `{actual}`), violating --expected-dest-store-blake3 absent"
                ),
            )),
            Some(ExpectedDestStorePin::Exact(exp)) => {
                if actual != exp.as_str() {
                    return Err(PccElfError::new(
                        "E_PCC_DEST_STORE_PIN_MISMATCH",
                        format!(
                            "destination StoreWorld store index BLAKE3 (`{actual}`) disagrees with --expected-dest-store-blake3 (`{}`)",
                            exp.as_str()
                        ),
                    ));
                }
                Ok(StoreWorldPriorPin::Exact(exp.clone()))
            }
            None => {
                if let Some(callee_hex) = parsed_same_path_callee_pin {
                    if actual != callee_hex.as_str() {
                        return Err(PccElfError::new(
                            "E_PCC_DEST_STORE_PIN_MISMATCH",
                            format!(
                                "destination StoreWorld store index BLAKE3 (`{actual}`) disagrees with same-path --expected-callee-store-blake3 (`{}`)",
                                callee_hex.as_str()
                            ),
                        ));
                    }
                    Ok(StoreWorldPriorPin::Exact(callee_hex))
                } else {
                    Err(PccElfError::new(
                        "E_PCC_DEST_STORE_PIN_REQUIRED",
                        format!(
                            "destination StoreWorld store index already exists (BLAKE3 `{actual}`); --register-store requires --expected-dest-store-blake3 <HEX> (or matching same-path --expected-callee-store-blake3 <HEX>)"
                        ),
                    ))
                }
            }
        },
    }
}

/// Parameters for serialized, CAS-checked transactional publication of a verified genuine `ssa:*`
/// `StoreWorld` record (`R34 P1-A`, `R34 P1-B`). Built-in programs (`wire_echo_be` / `kv_wire_tx`)
/// are strictly forbidden here and belong in `publish_builtin_store_world_manifest`.
pub(crate) struct PublishStoreWorldRecordParams<'a> {
    pub register_store_path: &'a Path,
    pub program: &'a str,
    pub canon_ids: &'a CanonicalStoreWorldCalleeIds,
    pub verified_olean: &'a VerifiedOleanBytes,
    pub parsed: &'a StoreWorldSsaProgram,
    pub linked_image_bytes: &'a [u8],
    pub callee_target_offsets: Vec<(usize, usize)>,
    pub body_subranges: Vec<CodeBodySubrange>,
    pub stmt_blake3: &'a str,
    pub semantics_blake3: &'a str,
    pub trust_model: &'a str,
    pub export_blake3: &'a str,
    pub prior_pin: &'a StoreWorldPriorPin,
}

/// Serialized, CAS-checked transactional publication of a newly dual-kernel-verified `ssa:*`
/// `StoreWorld` record, `.olean`, cryptographic binding sidecar, and updated store index
/// (`R8 P1 #2 + R9 P1 #3 + R10 P1-1 + R34 P1-A/P1-B`).
pub(crate) fn publish_store_world_record(
    params: PublishStoreWorldRecordParams<'_>,
) -> Result<(StoreWorldCalleeRecord, String, String), PccElfError> {
    let PublishStoreWorldRecordParams {
        register_store_path,
        program,
        canon_ids,
        verified_olean,
        parsed,
        linked_image_bytes,
        callee_target_offsets,
        body_subranges,
        stmt_blake3,
        semantics_blake3,
        trust_model,
        export_blake3,
        prior_pin,
    } = params;
    let expected_ssa_prog = format!("ssa:{}", parsed.fn_name());
    if !program.starts_with("ssa:") || program != expected_ssa_prog {
        return Err(PccElfError::new(
            "E_SW_STORE_INVALID",
            format!(
                "publish_store_world_record accepts ONLY genuine `ssa:<fn_name>` programs (expected `{expected_ssa_prog}`, got `{program}`); built-in programs belong in PinnedBuiltinStoreWorldManifest"
            ),
        ));
    }
    let validated_export_blake3 = Blake3Hex::parse(export_blake3)
        .map_err(|e| PccElfError::new("E_SW_STORE_INVALID", e.message))?;
    let (store_json_rel, store_root_dir) =
        StoreWorldCalleeStore::resolve_store_paths(register_store_path);
    fs::create_dir_all(&store_root_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed creating StoreWorld register-store dir {}: {e}",
                store_root_dir.display()
            ),
        )
    })?;
    let canon_store_dir = fs::canonicalize(&store_root_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed canonicalizing StoreWorld register-store dir {}: {e}",
                store_root_dir.display()
            ),
        )
    })?;
    let store_json_name = store_json_rel
        .file_name()
        .ok_or_else(|| PccElfError::new("E_SW_STORE_INVALID", "invalid store JSON filename"))?;
    let canon_store_json = canon_store_dir.join(store_json_name);
    let olean_sub_dir = canon_store_dir.join("oleans");
    fs::create_dir_all(&olean_sub_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed creating StoreWorld oleans dir {}: {e}",
                olean_sub_dir.display()
            ),
        )
    })?;

    // Acquire exclusive cross-publisher store publication lockfile on exact canonical destination
    // JSON (R13 #1; released unconditionally on drop).
    let lock = StoreWorldStoreLock::acquire(&canon_store_json, 100, Duration::from_millis(20))
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    if body_subranges.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_SW_CALLEE_BINDING_MISMATCH",
            format!(
                "StoreWorld callee `{}` registration requires non-empty body_subranges",
                parsed.fn_name()
            ),
        ));
    }
    validate_code_body_subranges(
        &body_subranges,
        linked_image_bytes.len() as u64,
        &format!("StoreWorld callee `{}`", parsed.fn_name()),
    )
    .map_err(|e| PccElfError::new("E_PCC_SW_CALLEE_BINDING_MISMATCH", e.message))?;

    let raw_text_blake3 = Blake3Hex::parse(&blake3::hash(linked_image_bytes).to_hex())
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let text_blake3 = Blake3Hex::parse(&hash_pcc_text_bytes(linked_image_bytes))
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let ssa_blake3 = Blake3Hex::parse(parsed.ssa_blake3())
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    let rec = StoreWorldCalleeRecord {
        origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: parsed.depth(),
            lean_module: canon_ids.lean_module().to_string(),
            lean_callee_fn: canon_ids.lean_callee_fn().to_string(),
            lean_contract_theorem: canon_ids.lean_contract_theorem().to_string(),
            lean_frame_theorem: canon_ids.lean_frame_theorem().to_string(),
            lean_resource_theorem: canon_ids.lean_resource_theorem().to_string(),
            olean_dir: Some(olean_sub_dir.display().to_string()),
            olean_blake3: Some(verified_olean.blake3().to_string()),
            callee_target_offsets,
            parsed_prog: Box::new(parsed.clone()),
        },
        program: program.to_string(),
        canonical_name: parsed.fn_name().to_string(),
        depth: parsed.depth(),
        arity: parsed.arity(),
        frame_bytes: parsed.frame_bytes(),
        static_stack_bytes: parsed.static_stack_bound_bytes(),
        isa_required: parsed.derived_isa_required(),
        ssa_blake3,
        stmt_blake3: stmt_blake3.to_string(),
        raw_text_blake3,
        text_blake3,
        text_bytes: linked_image_bytes.to_vec(),
        text_hex: bytes_to_hex(linked_image_bytes),
        body_subranges,
        entry_pre: parsed.entry_pre().clone(),
        independent_kernel_verified: true,
        trust_model: trust_model.to_string(),
        export_blake3: Some(validated_export_blake3.as_str().to_string()),
        semantics_closure_blake3: semantics_blake3.to_string(),
        dependency_sw_hashes: parsed
            .sw_callees()
            .iter()
            .map(|c| c.raw_text_blake3.as_str().to_string())
            .collect(),
    };
    StoreWorldCalleeStore::verify_record_integrity(&rec)
        .map_err(|e| PccElfError::new("E_PCC_SW_CALLEE_BINDING_MISMATCH", e.message))?;

    let contract_digest = compute_store_world_callee_contract_digest(&rec)?;
    let binding_blake3 = compute_sw_olean_binding_blake3(SwOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(),
        ssa_blake3: rec.ssa_blake3.as_str(),
        text_blake3: rec.text_blake3.as_str(),
        raw_text_blake3: rec.raw_text_blake3.as_str(),
        contract_digest: &contract_digest,
        semantics_closure_blake3: semantics_blake3,
        lean_module: canon_ids.lean_module(),
        independent_kernel_verified: true,
        trust_model,
    });
    let binding = StoreWorldOleanBinding {
        schema: SW_OLEAN_BINDING_SCHEMA.to_string(),
        lean_module: canon_ids.lean_module().to_string(),
        olean_blake3: verified_olean.blake3().to_string(),
        ssa_blake3: rec.ssa_blake3.as_str().to_string(),
        text_blake3: rec.text_blake3.as_str().to_string(),
        raw_text_blake3: rec.raw_text_blake3.as_str().to_string(),
        contract_digest: contract_digest.clone(),
        semantics_closure_blake3: semantics_blake3.to_string(),
        independent_kernel_verified: true,
        trust_model: trust_model.to_string(),
        binding_blake3,
    };
    let binding_json = serde_json::to_string_pretty(&binding).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing StoreWorld olean binding: {e}"),
        )
    })?;
    let binding_payload = format!("{binding_json}\n");

    // Step 1 (Transactional destination provenance + conflict pre-flight under lock, R11 P1 #1):
    // load store & `prior_index_blake3` and enforce the EXACT immutable `prior_pin` resolved at
    // preflight (NEVER re-resolving or weakening an Exact pin to Absent if the index disappeared),
    // then dry-run `register_record` + `verify_recursive_dependencies` BEFORE touching ANY object!
    let (mut store, prior_index_blake3) = if fs::symlink_metadata(&canon_store_json).is_ok() {
        let (s, b3) = StoreWorldCalleeStore::load_from_path_with_blake3(&canon_store_json)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        (s, Some(b3))
    } else {
        (StoreWorldCalleeStore::new(), None)
    };
    match (prior_pin, prior_index_blake3.as_deref()) {
        (StoreWorldPriorPin::Absent, None) => {}
        (StoreWorldPriorPin::Absent, Some(actual)) => {
            return Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination StoreWorld store index appeared concurrently (BLAKE3 `{actual}`), violating preflight Absent pin"
                ),
            ));
        }
        (StoreWorldPriorPin::Exact(exp), Some(actual)) if actual == exp.as_str() => {}
        (StoreWorldPriorPin::Exact(exp), Some(actual)) => {
            return Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination StoreWorld store index BLAKE3 (`{actual}`) disagrees with preflight pin (`{}`)",
                    exp.as_str()
                ),
            ));
        }
        (StoreWorldPriorPin::Exact(exp), None) => {
            return Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination StoreWorld store index disappeared since preflight pin (`{}`)",
                    exp.as_str()
                ),
            ));
        }
    }
    store
        .register_record(rec.clone())
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    store
        .verify_recursive_dependencies()
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let dest_olean = olean_sub_dir.join(format!("{}.olean", canon_ids.lean_module()));
    let dest_binding =
        olean_sub_dir.join(format!("{}.olean.binding.json", canon_ids.lean_module()));

    // Step 2: Publish immutable `.olean` and `.olean.binding.json` with atomic no-replace semantics.
    publish_immutable_no_replace(
        &olean_sub_dir,
        &dest_olean,
        &format!("{}.olean", canon_ids.lean_module()),
        verified_olean.as_bytes(),
        "StoreWorld callee .olean",
    )?;
    publish_immutable_no_replace(
        &olean_sub_dir,
        &dest_binding,
        &format!("{}.olean.binding.json", canon_ids.lean_module()),
        binding_payload.as_bytes(),
        "StoreWorld callee .olean.binding.json",
    )?;

    // Step 3: Commit atomically under `StoreWorldStoreLock` with CAS check on `prior_pin` (R10 P2 + R11 P1 #1).
    let store_index_blake3 = store
        .commit_atomic_cas_with_lock(&canon_store_json, &lock, prior_pin)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    Ok((rec, contract_digest, store_index_blake3))
}

// ============================================================================
// Strictly Data-Only Untrusted Witness Parser (Zero Tactic Smuggling)
// ============================================================================

/// Parse an untrusted `StoreWorldWitness` JSON payload fail-closed.
/// Rejects any forbidden tactic/Lean field or unknown key with `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`.
pub fn parse_store_world_witness_data_only(raw_json: &str) -> Result<StoreWorldWitness, PccElfError> {
    let val: serde_json::Value = serde_json::from_str(raw_json).map_err(|e| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            format!("invalid JSON in StoreWorld witness: {e}"),
        )
    })?;
    let obj = val.as_object().ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            "StoreWorld witness JSON must be an object",
        )
    })?;
    for forbidden in [
        "lean_proof_tactic",
        "lean_stub",
        "lean_source",
        "proof_script",
        "tactic",
        "lean_theorem",
    ] {
        if obj.contains_key(forbidden) {
            return Err(PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!(
                    "witness carries forbidden field `{forbidden}`; witness must be strictly data-only"
                ),
            ));
        }
    }
    let schema = obj.get("schema").and_then(|v| v.as_str());
    if schema != Some(STORE_WORLD_WITNESS_SCHEMA) {
        return Err(PccElfError::new(
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
            format!(
                "unsupported StoreWorld witness schema {schema:?} (expected `{STORE_WORLD_WITNESS_SCHEMA}`)"
            ),
        ));
    }
    for key in obj.keys() {
        if !ALLOWED_WITNESS_KEYS.contains(&key.as_str()) {
            return Err(PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!("witness carries forbidden unknown key `{key}`"),
            ));
        }
    }
    if let Some(arr) = obj.get("callees").and_then(|v| v.as_array()) {
        for (i, item) in arr.iter().enumerate() {
            let Some(cobj) = item.as_object() else {
                return Err(PccElfError::new(
                    "E_PCC_INVALID_WITNESS",
                    format!("witness callees[{i}] must be a JSON object"),
                ));
            };
            for key in cobj.keys() {
                if !ALLOWED_WITNESS_CALLEE_KEYS.contains(&key.as_str()) {
                    return Err(PccElfError::new(
                        "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                        format!("witness callees[{i}] carries forbidden unknown key `{key}`"),
                    ));
                }
            }
        }
    }
    serde_json::from_value(val).map_err(|e| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            format!("failed deserializing StoreWorld witness: {e}"),
        )
    })
}

/// Validate an untrusted `StoreWorldWitness` against the consumer-owned canonical program
/// specification, trusted builtin `CalleeRegistry`, and extracted loader-view ELF length.
fn expand_sw_isa_requirement(dst: &mut BTreeSet<String>, req: IsaRequirement) {
    match req {
        IsaRequirement::BaselineX86_64 => {}
        IsaRequirement::Avx2YmmXcr0 => {
            dst.insert("avx2".to_string());
            dst.insert("popcnt".to_string());
            dst.insert("xcr0_ymm".to_string());
        }
        IsaRequirement::Avx512BwZmmXcr0 => {
            dst.insert("avx512bw".to_string());
            dst.insert("avx512f".to_string());
            dst.insert("xcr0_opmask".to_string());
            dst.insert("xcr0_ymm".to_string());
            dst.insert("xcr0_zmm".to_string());
        }
    }
}

fn close_sw_xcr0_isa_requirements(dst: &mut BTreeSet<String>) {
    let needs_avx512 = dst.iter().any(|f| f.starts_with("avx512"));
    let needs_avx2 = needs_avx512 || dst.contains("avx2");
    if needs_avx2 {
        dst.insert("xcr0_ymm".to_string());
    }
    if needs_avx512 {
        dst.insert("xcr0_opmask".to_string());
        dst.insert("xcr0_ymm".to_string());
        dst.insert("xcr0_zmm".to_string());
    }
}

fn expand_sw_builtin_kind_isa(dst: &mut BTreeSet<String>, kind: BuiltinCalleeKind) {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8
        | BuiltinCalleeKind::Rfc1071CksumU8
        | BuiltinCalleeKind::K1BaseScalar
        | BuiltinCalleeKind::K1FastBitmask => {}
        BuiltinCalleeKind::K1Avx2Lut => {
            expand_sw_isa_requirement(dst, IsaRequirement::Avx2YmmXcr0);
        }
        BuiltinCalleeKind::BytesEqAvx512 => {
            expand_sw_isa_requirement(dst, IsaRequirement::Avx512BwZmmXcr0);
        }
        BuiltinCalleeKind::RespIndexLfAvx512 => {
            expand_sw_isa_requirement(dst, IsaRequirement::Avx512BwZmmXcr0);
            dst.insert("bmi1".to_string());
            dst.insert("bmi2".to_string());
        }
    }
}

fn expand_sw_known_name_isa(dst: &mut BTreeSet<String>, name: &str) {
    match name {
        "bytes_eq_avx512" => expand_sw_builtin_kind_isa(dst, BuiltinCalleeKind::BytesEqAvx512),
        "resp_index_lf_avx512" => {
            expand_sw_builtin_kind_isa(dst, BuiltinCalleeKind::RespIndexLfAvx512)
        }
        "k1_avx2_lut" => expand_sw_builtin_kind_isa(dst, BuiltinCalleeKind::K1Avx2Lut),
        _ => {}
    }
}

fn collect_sw_program_isa_features(
    dst: &mut BTreeSet<String>,
    prog: &StoreWorldSsaProgram,
    sw_store: Option<&StoreWorldCalleeStore>,
    visited: &mut BTreeSet<String>,
) {
    for bc in prog.callees() {
        expand_sw_isa_requirement(dst, bc.isa_required);
        expand_sw_known_name_isa(dst, &bc.canonical_name);
    }
    for sc in prog.sw_callees() {
        expand_sw_isa_requirement(dst, sc.isa_required);
        expand_sw_known_name_isa(dst, &sc.canonical_name);
        if let Some(store) = sw_store {
            if let Some(child_rec) =
                store.find_by_ssa_and_raw_hash(sc.ssa_blake3.as_str(), sc.raw_text_blake3.as_str())
            {
                collect_sw_record_isa_features(dst, child_rec, Some(store), visited);
            }
        }
    }
}

fn collect_sw_record_isa_features(
    dst: &mut BTreeSet<String>,
    rec: &StoreWorldCalleeRecord,
    sw_store: Option<&StoreWorldCalleeStore>,
    visited: &mut BTreeSet<String>,
) {
    if !visited.insert(rec.raw_text_blake3.as_str().to_string()) {
        return;
    }
    expand_sw_isa_requirement(dst, rec.isa_required);
    expand_sw_known_name_isa(dst, &rec.canonical_name);
    match &rec.origin {
        StoreWorldCalleeOrigin::Builtin { name } => {
            expand_sw_known_name_isa(dst, name);
        }
        StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: _,
            lean_module: _,
            lean_callee_fn: _,
            lean_contract_theorem: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            callee_target_offsets: _,
            parsed_prog,
        } => {
            collect_sw_program_isa_features(dst, parsed_prog, sw_store, visited);
        }
    }
    if let Some(store) = sw_store {
        for dep_hash in &rec.dependency_sw_hashes {
            if let Some(dep_rec) = store.find_by_raw_hash(dep_hash) {
                collect_sw_record_isa_features(dst, dep_rec, Some(store), visited);
            }
        }
    }
}

/// Compute the complete sorted deduplicated transitive ISA feature set for a `StoreWorld`
/// verification run across all direct and transitive builtin + `ssa:...` callees (R19 P1 #2).
pub fn compute_store_world_transitive_isa_required(
    callees: &[VerifiedStoreWorldCalleeInfo],
    parsed: Option<&StoreWorldSsaProgram>,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Vec<String> {
    let mut isa = BTreeSet::new();
    for callee in callees {
        for feat in &callee.isa_required {
            let trimmed = feat.trim();
            if !trimmed.is_empty() {
                isa.insert(trimmed.to_string());
            }
        }
        if let Some(kind) = callee.builtin_kind {
            expand_sw_builtin_kind_isa(&mut isa, kind);
        }
        expand_sw_known_name_isa(&mut isa, &callee.name);
    }
    if let Some(prog) = parsed {
        let mut visited = BTreeSet::new();
        collect_sw_program_isa_features(&mut isa, prog, sw_store, &mut visited);
    }
    close_sw_xcr0_isa_requirements(&mut isa);
    isa.into_iter().collect()
}

pub fn validate_store_world_witness(
    program: StoreWorldProgram,
    witness: &StoreWorldWitness,
    extracted_len: usize,
) -> Result<Vec<VerifiedStoreWorldCalleeInfo>, PccElfError> {
    if witness.program != program.canonical_name() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness program `{}` disagrees with consumer-requested `{}`",
                witness.program,
                program.canonical_name()
            ),
        ));
    }
    if witness.frame_bytes != program.expected_frame_bytes() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH",
            format!(
                "witness frame_bytes ({}) disagrees with consumer-owned frame_bytes ({})",
                witness.frame_bytes,
                program.expected_frame_bytes()
            ),
        ));
    }
    if witness.static_stack_bound_bytes != program.expected_static_stack_bound_bytes() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH",
            format!(
                "witness static_stack_bound_bytes ({}) disagrees with consumer-owned staticStackBound ({})",
                witness.static_stack_bound_bytes,
                program.expected_static_stack_bound_bytes()
            ),
        ));
    }
    if witness.caller_len == 0 || witness.caller_len > extracted_len {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness caller_len ({}) out of bounds for extracted ELF PT_LOAD length ({extracted_len})",
                witness.caller_len
            ),
        ));
    }
    if witness.linked_text_len != extracted_len {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness linked_text_len ({}) disagrees with extracted ELF PT_LOAD length ({extracted_len})",
                witness.linked_text_len
            ),
        ));
    }

    let expected_names = program.expected_callee_names();
    if witness.callees.len() != expected_names.len() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness callee count ({}) disagrees with consumer-expected ({})",
                witness.callees.len(),
                expected_names.len()
            ),
        ));
    }

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut verified_callees = Vec::with_capacity(expected_names.len());
    let mut prev_end = witness.caller_len;

    for (idx, (&expected_name, w_callee)) in expected_names
        .iter()
        .zip(witness.callees.iter())
        .enumerate()
    {
        if w_callee.callee_idx != idx {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "witness callees[{idx}].callee_idx = {} (expected {idx})",
                    w_callee.callee_idx
                ),
            ));
        }
        if w_callee.name != expected_name {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callees[{idx}].name = `{}` (expected `{expected_name}`)",
                    w_callee.name
                ),
            ));
        }
        let rec = reg.find_by_name(expected_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!("trusted builtin callee `{expected_name}` missing from registry"),
            )
        })?;
        CalleeRegistry::verify_record_integrity(rec)
            .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message))?;

        if w_callee.raw_text_blake3 != rec.raw_text_blake3
            || w_callee.ssa_blake3 != rec.ssa_blake3
            || w_callee.text_blake3 != rec.text_blake3
        {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callee[{idx}] (`{}`) BLAKE3 hash disagrees with trusted store (witness raw={}, trusted raw={})",
                    w_callee.name, w_callee.raw_text_blake3, rec.raw_text_blake3
                ),
            ));
        }
        if w_callee.arity != rec.arity || w_callee.byte_len != rec.text_bytes.len() {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callee[{idx}] arity/len ({}/{}) disagrees with trusted store ({}/{})",
                    w_callee.arity,
                    w_callee.byte_len,
                    rec.arity,
                    rec.text_bytes.len()
                ),
            ));
        }
        if w_callee.static_stack_bytes != rec.static_stack_bytes {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH",
                format!(
                    "witness callee[{idx}] static_stack_bytes ({}) disagrees with trusted store ({})",
                    w_callee.static_stack_bytes, rec.static_stack_bytes
                ),
            ));
        }
        if w_callee.target_offset < prev_end
            || w_callee
                .target_offset
                .checked_add(rec.text_bytes.len())
                .is_none_or(|end| end > extracted_len)
        {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "witness callee[{idx}] offset range [{}, +{}) invalid for extracted ELF length {extracted_len}",
                    w_callee.target_offset,
                    rec.text_bytes.len()
                ),
            ));
        }
        prev_end = w_callee.target_offset + rec.text_bytes.len();
        let builtin_kind = match rec.origin {
            CalleeOrigin::Builtin { kind } => Some(kind),
            _ => None,
        };
        let mut callee_isa = BTreeSet::new();
        expand_sw_isa_requirement(&mut callee_isa, rec.isa_required);
        if let Some(kind) = builtin_kind {
            expand_sw_builtin_kind_isa(&mut callee_isa, kind);
        }
        expand_sw_known_name_isa(&mut callee_isa, &rec.canonical_name);
        verified_callees.push(VerifiedStoreWorldCalleeInfo {
            callee_idx: idx,
            name: rec.canonical_name.clone(),
            builtin_kind,
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            target_offset: w_callee.target_offset,
            byte_len: rec.text_bytes.len(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            isa_required: callee_isa.into_iter().collect(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: rec.text_bytes.len() as u64,
            }],
        });
    }

    // Enforce exact `linked_text_len` with ZERO arbitrary trailing pad beyond `caller_len`
    // (when callees is empty) or beyond the last callee's `target_offset + byte_len`.
    if witness.linked_text_len != prev_end {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness linked_text_len ({}) disagrees with exact end ({prev_end}) — arbitrary trailing pad is forbidden",
                witness.linked_text_len
            ),
        ));
    }

    Ok(verified_callees)
}

/// Validate an untrusted `StoreWorldWitness` against a consumer-parsed `StoreWorldSsaProgram`,
/// trusted builtin `CalleeRegistry` + optional certified `StoreWorldCalleeStore`, and extracted
/// loader-view ELF length.
pub fn validate_store_world_ssa_witness_with_sw_store(
    parsed: &StoreWorldSsaProgram,
    witness: &StoreWorldWitness,
    extracted_len: usize,
    sw_store: Option<&StoreWorldCalleeStore>,
) -> Result<Vec<VerifiedStoreWorldCalleeInfo>, PccElfError> {
    let expected_program = format!("ssa:{}", parsed.fn_name());
    if witness.program != expected_program {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness program `{}` disagrees with consumer-parsed `{expected_program}`",
                witness.program
            ),
        ));
    }
    if witness.fn_name != parsed.fn_name() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness fn_name `{}` disagrees with consumer-parsed `{}`",
                witness.fn_name,
                parsed.fn_name()
            ),
        ));
    }
    if let Some(ref w_ssa) = witness.ssa_blake3 {
        if w_ssa != parsed.ssa_blake3() {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "witness ssa_blake3 ({w_ssa}) disagrees with consumer-parsed ssa_blake3 ({})",
                    parsed.ssa_blake3()
                ),
            ));
        }
    }
    if witness.frame_bytes != parsed.frame_bytes() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH",
            format!(
                "witness frame_bytes ({}) disagrees with consumer-parsed frame_bytes ({})",
                witness.frame_bytes,
                parsed.frame_bytes()
            ),
        ));
    }
    let expected_stack = parsed.static_stack_bound_bytes();
    if witness.static_stack_bound_bytes != expected_stack {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH",
            format!(
                "witness static_stack_bound_bytes ({}) disagrees with consumer-parsed staticStackBound ({expected_stack})",
                witness.static_stack_bound_bytes
            ),
        ));
    }
    if witness.caller_len == 0 || witness.caller_len > extracted_len {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness caller_len ({}) out of bounds for extracted ELF PT_LOAD length ({extracted_len})",
                witness.caller_len
            ),
        ));
    }
    if witness.linked_text_len != extracted_len {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness linked_text_len ({}) disagrees with extracted ELF PT_LOAD length ({extracted_len})",
                witness.linked_text_len
            ),
        ));
    }
    let unified = parsed.unified_link_callees();
    if witness.callees.len() != unified.len() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness callee count ({}) disagrees with consumer-parsed ({})",
                witness.callees.len(),
                unified.len()
            ),
        ));
    }

    let mut verified_callees = Vec::with_capacity(unified.len());
    let mut prev_end = witness.caller_len;

    for (idx, (expected_callee, w_callee)) in unified.iter().zip(witness.callees.iter()).enumerate()
    {
        if w_callee.callee_idx != idx || expected_callee.callee_idx() != idx {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "witness callees[{idx}].callee_idx = {} (expected {idx})",
                    w_callee.callee_idx
                ),
            ));
        }
        if w_callee.name != expected_callee.canonical_name() {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callees[{idx}].name = `{}` (expected `{}`)",
                    w_callee.name,
                    expected_callee.canonical_name()
                ),
            ));
        }

        let (
            rec_name,
            rec_kind,
            rec_ssa,
            rec_raw,
            rec_text,
            rec_arity,
            rec_len,
            rec_stack,
            rec_isa,
            rec_body_subranges,
        ) = match expected_callee {
            UnifiedStoreWorldCallee::Builtin(c) => {
                let (kind, rec) = resolve_and_validate_builtin_callee(c).map_err(|e| {
                    PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message)
                })?;
                CalleeRegistry::verify_record_integrity(&rec).map_err(|e| {
                    PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message)
                })?;
                let mut isa = BTreeSet::new();
                expand_sw_isa_requirement(&mut isa, rec.isa_required);
                expand_sw_builtin_kind_isa(&mut isa, kind);
                expand_sw_known_name_isa(&mut isa, &rec.canonical_name);
                let len = rec.text_bytes.len();
                (
                    rec.canonical_name,
                    Some(kind),
                    rec.ssa_blake3,
                    rec.raw_text_blake3,
                    rec.text_blake3,
                    rec.arity,
                    len,
                    rec.static_stack_bytes,
                    isa.into_iter().collect::<Vec<String>>(),
                    vec![CodeBodySubrange {
                        start_offset: 0,
                        end_offset: len as u64,
                    }],
                )
            }
            UnifiedStoreWorldCallee::StoreWorld(sw) => {
                let store = sw_store.ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                        format!(
                            "StoreWorld callee `{}` requires --callee-store",
                            sw.canonical_name
                        ),
                    )
                })?;
                let rec = store
                    .find_by_ssa_and_raw_hash(sw.ssa_blake3.as_str(), sw.raw_text_blake3.as_str())
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                            format!(
                                "StoreWorld callee `{}` missing from --callee-store",
                                sw.canonical_name
                            ),
                        )
                    })?;
                if rec.body_subranges.is_empty() {
                    return Err(PccElfError::new(
                        "E_PCC_SW_MISSING_BODY_SUBRANGES",
                        format!(
                            "StoreWorld callee `{}` has empty body_subranges (silent full-span fallback is forbidden)",
                            rec.canonical_name
                        ),
                    ));
                }
                validate_code_body_subranges(
                    &rec.body_subranges,
                    rec.text_bytes.len() as u64,
                    &format!("StoreWorld callee `{}`", rec.canonical_name),
                )
                .map_err(|e| PccElfError::new("E_PCC_SW_MISSING_BODY_SUBRANGES", e.message))?;

                StoreWorldCalleeStore::verify_record_integrity(rec).map_err(|e| {
                    PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message)
                })?;
                let mut isa = BTreeSet::new();
                let mut visited = BTreeSet::new();
                expand_sw_isa_requirement(&mut isa, sw.isa_required);
                collect_sw_record_isa_features(&mut isa, rec, Some(store), &mut visited);
                let len = rec.text_bytes.len();
                let body_subranges = rec.body_subranges.clone();
                (
                    rec.canonical_name.clone(),
                    None,
                    rec.ssa_blake3.as_str().to_string(),
                    rec.raw_text_blake3.as_str().to_string(),
                    rec.text_blake3.as_str().to_string(),
                    rec.arity,
                    len,
                    rec.static_stack_bytes,
                    isa.into_iter().collect::<Vec<String>>(),
                    body_subranges,
                )
            }
        };

        if w_callee.raw_text_blake3 != rec_raw
            || w_callee.ssa_blake3 != rec_ssa
            || w_callee.text_blake3 != rec_text
            || expected_callee.raw_text_blake3() != rec_raw
        {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callee[{idx}] (`{}`) BLAKE3 hash disagrees with trusted store",
                    w_callee.name
                ),
            ));
        }
        if w_callee.arity != rec_arity || w_callee.byte_len != rec_len {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callee[{idx}] arity/len ({}/{}) disagrees with trusted store ({rec_arity}/{rec_len})",
                    w_callee.arity, w_callee.byte_len
                ),
            ));
        }
        if w_callee.static_stack_bytes != rec_stack {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH",
                format!(
                    "witness callee[{idx}] static_stack_bytes ({}) disagrees with trusted store ({rec_stack})",
                    w_callee.static_stack_bytes
                ),
            ));
        }
        if w_callee.target_offset < prev_end
            || w_callee
                .target_offset
                .checked_add(rec_len)
                .is_none_or(|end| end > extracted_len)
        {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "witness callee[{idx}] offset range [{}, +{rec_len}) invalid for extracted ELF length {extracted_len}",
                    w_callee.target_offset
                ),
            ));
        }
        prev_end = w_callee.target_offset + rec_len;
        verified_callees.push(VerifiedStoreWorldCalleeInfo {
            callee_idx: idx,
            name: rec_name,
            builtin_kind: rec_kind,
            ssa_blake3: rec_ssa,
            raw_text_blake3: rec_raw,
            text_blake3: rec_text,
            target_offset: w_callee.target_offset,
            byte_len: rec_len,
            arity: rec_arity,
            static_stack_bytes: rec_stack,
            isa_required: rec_isa,
            body_subranges: rec_body_subranges,
        });
    }

    // Enforce exact `linked_text_len` with ZERO arbitrary trailing pad beyond `caller_len`
    // (when callees is empty) or beyond the last callee's `target_offset + byte_len`.
    if witness.linked_text_len != prev_end {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness linked_text_len ({}) disagrees with exact end ({prev_end}) — arbitrary trailing pad is forbidden",
                witness.linked_text_len
            ),
        ));
    }

    Ok(verified_callees)
}

/// Backwards-compatible wrapper for builtin-only `StoreWorldSsaProgram` witness validation.
pub fn validate_store_world_ssa_witness(
    parsed: &StoreWorldSsaProgram,
    witness: &StoreWorldWitness,
    extracted_len: usize,
) -> Result<Vec<VerifiedStoreWorldCalleeInfo>, PccElfError> {
    validate_store_world_ssa_witness_with_sw_store(parsed, witness, extracted_len, None)
}

// ============================================================================
// Consumer-Owned Hash-Pinned Lean 4.35 Statement Generator
// ============================================================================

/// Read and hash the complete `STORE_WORLD_LEAN_MODULES` Lean semantics source closure in memory
/// ONCE (`BTreeMap<mod_name, source_bytes>`), returning `(semantics_blake3, source_snapshot)`.
///
/// Cold `.olean` builds materialize these exact pinned in-memory bytes into a private read-only
/// sandbox `src_snapshot/` directory (`0o400` files inside `0o500` dir) so zero TOCTOU can occur
/// between hashing `proof_dir` and compiling `.olean`s.
pub fn read_and_hash_store_world_semantics_snapshot(
    proof_dir: &Path,
) -> Result<(String, BTreeMap<String, Vec<u8>>), PccElfError> {
    let mut buf = Vec::new();
    let mut snapshot = BTreeMap::new();
    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let path = proof_dir.join(format!("{mod_name}.lean"));
        let bytes = fs::read(&path).map_err(|e| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("failed reading {}: {e}", path.display()),
            )
        })?;
        buf.extend_from_slice(mod_name.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&bytes);
        buf.push(0);
        snapshot.insert(mod_name.to_string(), bytes);
    }
    Ok((blake3_domain(PCC_STORE_WORLD_SEMANTICS_DOMAIN, &buf), snapshot))
}

/// Compute BLAKE3 over the complete `X86_64StoreWorldSem` Lean semantics source closure.
pub fn compute_store_world_semantics_blake3(proof_dir: &Path) -> Result<String, PccElfError> {
    read_and_hash_store_world_semantics_snapshot(proof_dir).map(|(hash, _)| hash)
}

fn format_lean_byte_chunk_slice(chunks: &[&[u8]]) -> String {
    if chunks.is_empty() {
        return "[]".to_string();
    }
    if chunks.len() > 128 {
        let mid = chunks.len() / 2;
        let left = format_lean_byte_chunk_slice(&chunks[..mid]);
        let right = format_lean_byte_chunk_slice(&chunks[mid..]);
        return format!("({left} ++\n{right})");
    }
    let mut out = String::from("[\n");
    for (ci, chunk) in chunks.iter().enumerate() {
        if ci > 0 {
            out.push_str(",\n");
        }
        out.push_str("  [");
        for (bi, &b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("0x{b:02x}"));
        }
        out.push(']');
    }
    out.push_str("\n]");
    out
}

fn format_lean_byte_chunks(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let chunks: Vec<&[u8]> = bytes.chunks(STORE_WORLD_LEAN_CHUNK_BYTES).collect();
    format_lean_byte_chunk_slice(&chunks)
}

fn fmt_lean_sw_stmt(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)"));
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push_str(&format!(".copy {dst} {src}"));
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor()));
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".load {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".loadBE {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".store {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".storeBE {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" ["));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&a.to_string());
            }
            out.push(']');
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            out.push_str(&format!(".callSW {dst} {callee_idx} \"{callee_hash}\" ["));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&a.to_string());
            }
            out.push(']');
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_lean_sw_stmt(then_body, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_stmt(else_body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_lean_sw_stmt(body, out, indent + 2);
            out.push(')');
        }
        StoreWorldStmt::Pair(a, b) => {
            let pad = " ".repeat(indent);
            out.push_str(".pair\n");
            out.push_str(&format!("{pad}("));
            fmt_lean_sw_stmt(a, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_stmt(b, out, indent + 2);
            out.push(')');
        }
    }
}

fn fmt_lean_sw_entry_pre(pre: &StoreWorldEntryPre, out: &mut String) -> Result<(), PccElfError> {
    out.push_str("  readableConst := [");
    for (i, &(a, n)) in pre.readable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("]\n  writableConst := [");
    for (i, &(a, n)) in pre.writable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("]\n  readableSlices := [");
    for (i, &(p, l, m)) in pre.readable_slices.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({p}, {l}, {m})"));
    }
    out.push_str("]\n  writableTables := [");
    for (i, t) in pre.writable_tables.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let shift = t
            .stride_shift()
            .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_INVALID_PRE", e.message))?;
        out.push_str(&format!(
            "{{ baseArgIdx := {}, maskArgIdx := {}, strideShift := {shift}, maxMask := {} }}",
            t.ptr_arg, t.cap_arg, t.max_cap
        ));
    }
    out.push_str("]\n  argBounds := [");
    for (i, &(a, lo, hi)) in pre.arg_bounds.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {lo}, {hi})"));
    }
    out.push_str(&format!(
        "]\n  hasWorldToken := {}\n",
        if pre.has_world_token { "true" } else { "false" }
    ));
    Ok(())
}

/// Emit a consumer-owned Lean definitional binding theorem `sw_callee_binding_<tag>` for an
/// imported `StoreWorldCallee` (and recursively for any transitive `call_sw` grandchildren).
///
/// Proves by `⟨rfl, rfl, rfl, rfl, rfl, rfl⟩` that the imported `.olean`'s `StoreWorldCallee`
/// was constructed via `store_world_to_callee_contract` on the consumer's independently parsed
/// `StoreWorldProg`, `StoreWorldEntryPre`, extracted `calleeBytes`, `targetOff`, and honest
/// `execSWLinkedCalleeInclusiveFn` / `peakStackSWLinkedCalleeInclusiveFn` executors (R8 P0).
struct EmitSwCalleeBindingInput<'a> {
    tag: &'a str,
    target_offset: usize,
    canon_ids: &'a CanonicalStoreWorldCalleeIds,
    rec: &'a StoreWorldCalleeRecord,
    sw_store: Option<&'a StoreWorldCalleeStore>,
}

fn emit_consumer_owned_sw_callee_binding(
    input: EmitSwCalleeBindingInput<'_>,
    out: &mut String,
    imported_sw_mods: &mut BTreeSet<String>,
    binding_theorems: &mut Vec<String>,
) -> Result<(), PccElfError> {
    let EmitSwCalleeBindingInput {
        tag,
        target_offset,
        canon_ids,
        rec,
        sw_store,
    } = input;
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        callee_target_offsets,
        parsed_prog,
        ..
    } = &rec.origin
    else {
        return Err(PccElfError::new(
            "E_SW_STORE_BUILTIN_FORBIDDEN",
            format!(
                "cannot bind non-CertifiedStoreWorld callee `{}`",
                rec.canonical_name
            ),
        ));
    };

    let unified = parsed_prog.unified_link_callees();
    let offset_map: BTreeMap<usize, usize> = callee_target_offsets.iter().copied().collect();

    // Recursively emit bindings for any transitive `call_sw` grandchildren first.
    let mut child_sw_entries: BTreeMap<usize, (String, usize, String)> = BTreeMap::new();
    for u in &unified {
        if let UnifiedStoreWorldCallee::StoreWorld(gc) = u {
            let store = sw_store.ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!(
                        "transitive StoreWorld callee `{}` requires --callee-store for binding",
                        gc.canonical_name
                    ),
                )
            })?;
            let gc_rec = store
                .find_by_ssa_and_raw_hash(gc.ssa_blake3.as_str(), gc.raw_text_blake3.as_str())
                .ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!(
                            "transitive StoreWorld callee `{}` missing from --callee-store",
                            gc.canonical_name
                        ),
                    )
                })?;
            let gc_target_off = offset_map.get(&gc.callee_idx).copied().ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                    format!(
                        "StoreWorld callee `{}` missing callee_target_offsets for grandchild idx {}",
                        rec.canonical_name, gc.callee_idx
                    ),
                )
            })?;
            let StoreWorldCalleeOrigin::CertifiedStoreWorld {
                lean_module,
                lean_callee_fn,
                lean_contract_theorem,
                lean_frame_theorem,
                lean_resource_theorem,
                parsed_prog: gc_prog,
                ..
            } = &gc_rec.origin
            else {
                return Err(PccElfError::new(
                    "E_SW_STORE_BUILTIN_FORBIDDEN",
                    format!("grandchild `{}` has forbidden Builtin origin", gc.canonical_name),
                ));
            };
            let gc_core = compute_store_world_contract_core_digest(
                gc_prog,
                gc_rec.raw_text_blake3.as_str(),
                gc_rec.text_blake3.as_str(),
            );
            let gc_ids = CanonicalStoreWorldCalleeIds::derive_and_validate(
                DeriveValidateSwCalleeIdsInput {
                    contract_core_digest: &gc_core,
                    linked_text_blake3: gc_rec.text_blake3.as_str(),
                    semantics_blake3: &gc_rec.semantics_closure_blake3,
                    record_module: lean_module,
                    record_callee_fn: lean_callee_fn,
                    record_contract_theorem: lean_contract_theorem,
                    record_frame_theorem: lean_frame_theorem,
                    record_resource_theorem: lean_resource_theorem,
                },
            )?;
            imported_sw_mods.insert(gc_ids.lean_module().to_string());
            let gc_tag = format!("{tag}_{}", gc.callee_idx);
            emit_consumer_owned_sw_callee_binding(
                EmitSwCalleeBindingInput {
                    tag: &gc_tag,
                    target_offset: gc_target_off,
                    canon_ids: &gc_ids,
                    rec: gc_rec,
                    sw_store,
                },
                out,
                imported_sw_mods,
                binding_theorems,
            )?;
            child_sw_entries.insert(
                gc.callee_idx,
                (
                    gc_ids.lean_callee_fn().to_string(),
                    gc_target_off,
                    gc_ids.lean_resource_theorem().to_string(),
                ),
            );
        }
    }

    out.push_str(&format!(
        "-- Consumer-owned child binding for `{}` (R8 P0 hostile-store closure)\n",
        canon_ids.lean_module()
    ));
    out.push_str(&format!(
        "def swChildProg_{tag} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed_prog.num_slots(),
        parsed_prog.frame_bytes(),
        parsed_prog.ret_slot()
    ));
    fmt_lean_sw_stmt(parsed_prog.body(), out, 6);
    out.push_str("\n\n");

    out.push_str(&format!(
        "def swChildEntryPre_{tag} : StoreWorldEntryPre where\n"
    ));
    fmt_lean_sw_entry_pre(parsed_prog.entry_pre(), out)?;
    out.push('\n');

    out.push_str(&format!(
        "def swChildBytesChunks_{tag} : List (List UInt8) :=\n"
    ));
    out.push_str(&format_lean_byte_chunks(&rec.text_bytes));
    out.push_str("\n\n");

    let child_nc = if child_sw_entries.is_empty() {
        ""
    } else {
        "noncomputable "
    };
    out.push_str(&format!(
        "{child_nc}def swChildLinkedCallees_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n"
    ));
    let mut child_res_proofs: Vec<String> = Vec::with_capacity(unified.len());
    for (i, u) in unified.iter().enumerate() {
        let comma = if i + 1 < unified.len() { "," } else { "" };
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                let (fn_ident, off, res_thm) = &child_sw_entries[&gc.callee_idx];
                out.push_str(&format!(
                    "  ({fn_ident} {off} ymmInit zmmHiInit kInit).linked{comma}\n"
                ));
                child_res_proofs.push(format!("{res_thm} {off} ymmInit zmmHiInit kInit"));
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                let off = offset_map.get(&b.callee_idx).copied().ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                        format!(
                            "StoreWorld callee `{}` missing callee_target_offsets for builtin `{}` (idx {})",
                            rec.canonical_name, b.canonical_name, b.callee_idx
                        ),
                    )
                })?;
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b)
                    .map_err(|e| PccElfError::new("E_SW_BUILTIN_METADATA_MISMATCH", e.message))?;
                let raw_hex = Blake3Hex::parse(&canon_rec.raw_text_blake3)
                    .map_err(|e| PccElfError::new("E_SW_BUILTIN_METADATA_MISMATCH", e.message))?;
                match kind {
                    BuiltinCalleeKind::Fnv1aHashU8 => {
                        out.push_str(&format!(
                            "  {{ targetOff := {off},\n    contract := fnv1aHashU8Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,\n    execFn := execFnv1aCallee,\n    peakStackFn := execFnv1aPeakStack,\n    sound := fnv1a_hash_u8_callee_sound (fnHash := \"{raw_hex}\") }}{comma}\n"
                        ));
                        child_res_proofs.push(format!("fnv1a_hash_u8_resource_sound \"{raw_hex}\""));
                    }
                    BuiltinCalleeKind::BytesEqAvx512 => {
                        out.push_str(&format!(
                            "  {{ targetOff := {off},\n    contract := bytesEqAvx512Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,\n    execFn := execBytesEqCalleeWithVec ymmInit zmmHiInit kInit,\n    peakStackFn := execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit,\n    sound := bytes_eq_avx512_callee_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit }}{comma}\n"
                        ));
                        child_res_proofs.push(format!(
                            "bytes_eq_avx512_resource_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit"
                        ));
                    }
                    BuiltinCalleeKind::Rfc1071CksumU8 => {
                        out.push_str(&format!(
                            "  {{ targetOff := {off},\n    contract := rfc1071CksumU8Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64CksumSem.rfc1071CksumBytes,\n    execFn := execCksumCallee,\n    peakStackFn := execCksumPeakStack,\n    sound := rfc1071_cksum_u8_callee_sound (fnHash := \"{raw_hex}\") }}{comma}\n"
                        ));
                        child_res_proofs
                            .push(format!("rfc1071_cksum_u8_resource_sound \"{raw_hex}\""));
                    }
                    BuiltinCalleeKind::RespIndexLfAvx512
                    | BuiltinCalleeKind::K1BaseScalar
                    | BuiltinCalleeKind::K1FastBitmask
                    | BuiltinCalleeKind::K1Avx2Lut => {
                        return Err(PccElfError::new(
                            "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                            format!("unsupported builtin callee kind `{kind:?}` inside StoreWorld child"),
                        ));
                    }
                }
            }
        }
    }
    out.push_str("]\n\n");

    out.push_str(&format!(
        "theorem swChildCalleesResSound_{tag}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n"
    ));
    if child_res_proofs.is_empty() {
        out.push_str("  intro lc hlc\n  cases hlc\n\n");
    } else if child_res_proofs.len() == 1 {
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [swChildLinkedCallees_{tag}, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  subst hlc\n  exact {}\n\n",
            child_res_proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; child_res_proofs.len()].join(" | ");
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [swChildLinkedCallees_{tag}, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  rcases hlc with {disj}\n"
        ));
        for rp in &child_res_proofs {
            out.push_str(&format!("  · exact {rp}\n"));
        }
        out.push('\n');
    }

    let binding_thm = format!("sw_callee_binding_{tag}");
    out.push_str(&format!(
        "theorem {binding_thm}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20let swc := {} {target_offset} ymmInit zmmHiInit kInit\n\
         \x20\x20let childCallees := swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit\n\
         \x20\x20let childLinkTable := childCallees.map LinkedCallee.toLinkEntry\n\
         \x20\x20let childStackLim := swStaticStackBound swChildProg_{tag} childLinkTable\n\
         \x20\x20swc.swEntryPre = swChildEntryPre_{tag} ∧\n\
         \x20\x20swc.linked.targetOff = {target_offset} ∧\n\
         \x20\x20swc.linked.calleeBytes = swChildBytesChunks_{tag}.flatten ∧\n\
         \x20\x20swc.linked.contract = storeWorldToCalleeContract \"{}\" {} swChildProg_{tag} childLinkTable swChildEntryPre_{tag} rfl ∧\n\
         \x20\x20swc.linked.execFn = execSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim ∧\n\
         \x20\x20swc.linked.peakStackFn = peakStackSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim :=\n\
         \x20\x20⟨rfl, rfl, rfl, rfl, rfl, rfl⟩\n\n",
        canon_ids.lean_callee_fn(),
        rec.raw_text_blake3,
        rec.arity,
    ));
    binding_theorems.push(binding_thm);

    // R9 P1 #2: Consumer-stated universal child certificate obligation covering arbitrary
    // `stackMem0 : Mem` and arbitrary `havoc : Nat → CallerSavedHavoc`, stated 100% over
    // consumer-reconstructed `swChildProg`, `swChildEntryPre`, `swChildBytesChunks`, and
    // `swChildLinkedCallees`, discharged directly by the imported child's lifted theorem!
    let universal_res_thm = format!("sw_callee_universal_res_{tag}");
    out.push_str(&format!(
        "theorem {universal_res_thm}\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20let childCallees := swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit\n\
         \x20\x20let childLinkTable := childCallees.map LinkedCallee.toLinkEntry\n\
         \x20\x20let childContract := storeWorldToCalleeContract \"{}\" {} swChildProg_{tag} childLinkTable swChildEntryPre_{tag} rfl\n\
         \x20\x20let childStackLim := swStaticStackBound swChildProg_{tag} childLinkTable\n\
         \x20\x20let childExec := execSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim\n\
         \x20\x20let childPeak := peakStackSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim\n\
         \x20\x20CalleeResourceSound childExec childPeak swChildBytesChunks_{tag}.flatten childContract ∧\n\
         \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 →\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 childContract.calleeStackBytes init.readable writable →\n\
         \x20\x20\x20\x20childContract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →\n\
         \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes swChildBytesChunks_{tag}.flatten childCallees havoc steps totalSteps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable childContract.calleeStackBytes stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ swStepBound swChildProg_{tag} childLinkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20totalSteps ≤ childContract.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = childContract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = childContract.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ childContract.calleeStackBytes) := by\n\
         \x20\x20have hb := sw_callee_binding_{tag} ymmInit zmmHiInit kInit\n\
         \x20\x20have hraw := {} {target_offset} ymmInit zmmHiInit kInit\n\
         \x20\x20have hprog : {}.swParsedProg = swChildProg_{tag} := rfl\n\
         \x20\x20have hcal : {}.swLinkedCallees ymmInit zmmHiInit kInit = swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit := rfl\n\
         \x20\x20dsimp only at hb hraw ⊢\n\
         \x20\x20rw [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, hprog, hcal] at hraw\n\
         \x20\x20exact hraw\n\n",
        rec.raw_text_blake3,
        rec.arity,
        canon_ids.lean_contract_theorem(),
        canon_ids.lean_module(),
        canon_ids.lean_module(),
    ));
    binding_theorems.push(universal_res_thm);
    Ok(())
}

struct RenderStoreWorldLeanInnerParams<'a> {
    parsed_defs: Option<&'a StoreWorldSsaProgram>,
    prog_ident: &'a str,
    entry_pre_ident: &'a str,
    static_stack: usize,
    caller_bytes: &'a [u8],
    linked_image_bytes: &'a [u8],
    callees: &'a [VerifiedStoreWorldCalleeInfo],
    sw_callee_bindings: &'a BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&'a StoreWorldCalleeStore>,
    export_lifted: Option<(&'a CanonicalStoreWorldCalleeIds, &'a Blake3Hex, usize)>,
}

fn render_store_world_pcc_lean_module_inner(
    params: RenderStoreWorldLeanInnerParams<'_>,
) -> Result<(String, Vec<String>), PccElfError> {
    let RenderStoreWorldLeanInnerParams {
        parsed_defs,
        prog_ident,
        entry_pre_ident,
        static_stack,
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings,
        sw_store,
        export_lifted,
    } = params;
    let mut imported_sw_mods: BTreeSet<String> = BTreeSet::new();
    for b in sw_callee_bindings.values() {
        imported_sw_mods.insert(b.canon_ids.lean_module().to_string());
    }

    // Pre-render consumer-owned child bindings so any transitive grandchild module imports are
    // discovered before emitting the top-level `import` block.
    let mut child_bindings_src = String::new();
    let mut binding_theorems: Vec<String> = Vec::new();
    for (idx, c) in callees.iter().enumerate() {
        if let Some(binding) = sw_callee_bindings.get(&idx) {
            let tag = idx.to_string();
            emit_consumer_owned_sw_callee_binding(
                EmitSwCalleeBindingInput {
                    tag: &tag,
                    target_offset: c.target_offset,
                    canon_ids: &binding.canon_ids,
                    rec: &binding.record,
                    sw_store,
                },
                &mut child_bindings_src,
                &mut imported_sw_mods,
                &mut binding_theorems,
            )?;
        }
    }

    let mut out = String::with_capacity(linked_image_bytes.len() * 6 + child_bindings_src.len() + 4096);
    out.push_str("/- Consumer-owned hash-pinned Noble PCC verification module (`verify-store-world-pcc`). -/\n");
    out.push_str("import X86_64StoreWorldSem\n");
    for mod_name in &imported_sw_mods {
        out.push_str(&format!("import {mod_name}\n"));
    }
    out.push('\n');
    out.push_str("open NobleMemSem\n");
    out.push_str("open X86_64MemSem\n");
    out.push_str("open X86_64Avx2Sem\n");
    out.push_str("open X86_64CallLinkSem\n");
    out.push_str("open X86_64StoreWorldSem\n\n");
    out.push_str("set_option maxRecDepth 65536\n");
    out.push_str("set_option maxHeartbeats 16000000\n\n");

    // When exporting a reusable `--register-store` callee module, scope all internal helper
    // defs/theorems inside `namespace <lean_module>` so arbitrary multi-layer callers importing
    // one or more certified `StoreWorld` callees NEVER collide on `swParsedProg`/`swLinkedCallees`!
    let internal_ns = export_lifted.map(|(ids, _, _)| ids.lean_module());
    if let Some(ns) = internal_ns {
        out.push_str(&format!("namespace {ns}\n\n"));
    }

    // 0A. Consumer-owned child callee constructor/AST/bytes/execFn/peakStackFn binding theorems
    //     (R8 P0: closes hostile `--callee-store` provenance gap in Lean + `nanoda_bin`!).
    if !child_bindings_src.is_empty() {
        out.push_str(&child_bindings_src);
    }

    // 0B. Optional consumer-parsed `StoreWorldProg` + `StoreWorldEntryPre` (`--ssa` mode)
    if let Some(parsed) = parsed_defs {
        out.push_str(&format!(
            "def {prog_ident} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
            parsed.num_slots(),
            parsed.frame_bytes(),
            parsed.ret_slot()
        ));
        fmt_lean_sw_stmt(parsed.body(), &mut out, 6);
        out.push_str("\n\n");

        out.push_str(&format!("def {entry_pre_ident} : StoreWorldEntryPre where\n"));
        fmt_lean_sw_entry_pre(parsed.entry_pre(), &mut out)?;
        out.push('\n');
    }

    // 1. Actual extracted loader-view ELF caller & linked-image byte chunks
    out.push_str("def swCallerChunks : List (List UInt8) :=\n");
    out.push_str(&format_lean_byte_chunks(caller_bytes));
    out.push_str("\n\n");

    out.push_str("def swLinkedImageChunks : List (List UInt8) :=\n");
    out.push_str(&format_lean_byte_chunks(linked_image_bytes));
    out.push_str("\n\n");

    // 2. Consumer-owned trusted callee contracts at untrusted witness offsets, parameterized
    //    universally over arbitrary incoming SIMD/opmask state `(ymmInit, zmmHiInit, kInit)`!
    let nc_prefix = if sw_callee_bindings.is_empty() {
        ""
    } else {
        "noncomputable "
    };
    out.push_str(&format!(
        "{nc_prefix}def swLinkedCallees\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n"
    ));
    let mut frame_proofs: Vec<String> = Vec::with_capacity(callees.len());
    let mut resource_proofs: Vec<String> = Vec::with_capacity(callees.len());
    let mut sw_pre_map_entries: Vec<(usize, String)> = Vec::new();
    let mut sw_pre_sound_proofs: Vec<(usize, String)> = Vec::new();
    for (idx, c) in callees.iter().enumerate() {
        let comma = if idx + 1 < callees.len() { "," } else { "" };
        if let Some(binding) = sw_callee_bindings.get(&idx) {
            let canon = &binding.canon_ids;
            let swc_expr = format!(
                "({} {} ymmInit zmmHiInit kInit)",
                canon.lean_callee_fn(),
                c.target_offset
            );
            let swc_zero = format!(
                "({} {} (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64))",
                canon.lean_callee_fn(),
                c.target_offset
            );
            out.push_str(&format!("  {swc_expr}.linked{comma}\n"));
            frame_proofs.push(format!(
                "{} {} ymmInit zmmHiInit kInit",
                canon.lean_frame_theorem(),
                c.target_offset
            ));
            resource_proofs.push(format!(
                "{} {} ymmInit zmmHiInit kInit",
                canon.lean_resource_theorem(),
                c.target_offset
            ));
            sw_pre_map_entries.push((idx, format!("{swc_zero}.swEntryPre")));
            sw_pre_sound_proofs.push((idx, format!("{swc_expr}.pre_sound")));
            continue;
        }
        let raw_hex = Blake3Hex::parse(&c.raw_text_blake3)
            .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message))?;
        let Some(kind) = c.builtin_kind else {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!("StoreWorld callee `{}` missing typed BuiltinCalleeKind", c.name),
            ));
        };
        match kind {
            BuiltinCalleeKind::Fnv1aHashU8 => {
                out.push_str(&format!(
                    "  {{ targetOff := {},\n    contract := fnv1aHashU8Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,\n    execFn := execFnv1aCallee,\n    peakStackFn := execFnv1aPeakStack,\n    sound := fnv1a_hash_u8_callee_sound (fnHash := \"{raw_hex}\") }}{comma}\n",
                    c.target_offset
                ));
                frame_proofs.push(format!("fnv1a_frame_preserving \"{raw_hex}\""));
                resource_proofs.push(format!("fnv1a_hash_u8_resource_sound \"{raw_hex}\""));
            }
            BuiltinCalleeKind::BytesEqAvx512 => {
                out.push_str(&format!(
                    "  {{ targetOff := {},\n    contract := bytesEqAvx512Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,\n    execFn := execBytesEqCalleeWithVec ymmInit zmmHiInit kInit,\n    peakStackFn := execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit,\n    sound := bytes_eq_avx512_callee_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit }}{comma}\n",
                    c.target_offset
                ));
                frame_proofs.push(format!("bytesEq_frame_preserving \"{raw_hex}\""));
                resource_proofs.push(format!(
                    "bytes_eq_avx512_resource_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit"
                ));
            }
            BuiltinCalleeKind::Rfc1071CksumU8 => {
                out.push_str(&format!(
                    "  {{ targetOff := {},\n    contract := rfc1071CksumU8Contract (fnHash := \"{raw_hex}\"),\n    calleeBytes := X86_64CksumSem.rfc1071CksumBytes,\n    execFn := execCksumCallee,\n    peakStackFn := execCksumPeakStack,\n    sound := rfc1071_cksum_u8_callee_sound (fnHash := \"{raw_hex}\") }}{comma}\n",
                    c.target_offset
                ));
                frame_proofs.push(format!("rfc1071_frame_preserving \"{raw_hex}\""));
                resource_proofs.push(format!("rfc1071_cksum_u8_resource_sound \"{raw_hex}\""));
            }
            BuiltinCalleeKind::RespIndexLfAvx512
            | BuiltinCalleeKind::K1BaseScalar
            | BuiltinCalleeKind::K1FastBitmask
            | BuiltinCalleeKind::K1Avx2Lut => {
                return Err(PccElfError::new(
                    "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                    format!("unsupported StoreWorld builtin callee kind `{kind:?}`"),
                ));
            }
        }
    }
    out.push_str("]\n\n");

    let use_sw_pre_map = !sw_pre_map_entries.is_empty() || export_lifted.is_some();
    if use_sw_pre_map {
        out.push_str(&format!(
            "{nc_prefix}def swPreMap : List (Nat × StoreWorldEntryPre) := [\n"
        ));
        for (i, (cidx, pre_expr)) in sw_pre_map_entries.iter().enumerate() {
            let comma = if i + 1 < sw_pre_map_entries.len() {
                ","
            } else {
                ""
            };
            out.push_str(&format!("  ({cidx}, {pre_expr}){comma}\n"));
        }
        out.push_str("]\n\n");

        out.push_str(
            "theorem sw_pre_map_sound\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20SWPreMapSound ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) swPreMap := by\n",
        );
        if sw_pre_sound_proofs.is_empty() {
            out.push_str("  exact SWPreMapSound.nil _\n\n");
        } else {
            out.push_str("  unfold swPreMap\n");
            for (cidx, pre_prf) in &sw_pre_sound_proofs {
                out.push_str(&format!(
                    "  refine SWPreMapSound.cons (idx := {cidx}) (hget := rfl) (hpre := {pre_prf}) ?_\n"
                ));
            }
            out.push_str("  exact SWPreMapSound.nil _\n\n");
        }
    }

    // 3. Reflective validations via `rfl` (ZERO per-function tactics; closed-term `rfl` +
    //    O(1) congruence over `(ymmInit, zmmHiInit, kInit)` so large programs stay O(N) and
    //    well within strict 8 MB `nanoda_bin` stack!)
    out.push_str(
        "theorem sw_link_table_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20(swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry =\n\
         \x20\x20(swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)).map LinkedCallee.toLinkEntry := rfl\n\n",
    );
    out.push_str(
        "theorem sw_callees_stream_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n\
         \x20\x20(cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n\
         \x20\x20validateCalleesStream (swLinkedCallees ymmInit zmmHiInit kInit) cur rest pc =\n\
         \x20\x20validateCalleesStream (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) cur rest pc := rfl\n\n",
    );
    out.push_str(&format!(
        "theorem sw_validate_linked_closed :\n\
         \x20\x20validateStoreWorldLinked {prog_ident} (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) swCallerChunks swLinkedImageChunks = true := rfl\n\n"
    ));
    out.push_str(
        "private theorem sw_validate_congr\n\
         \x20\x20(prog : StoreWorldProg) (c1 c2 : List LinkedCallee)\n\
         \x20\x20(callerChunks linkedImageChunks : List (List UInt8))\n\
         \x20\x20(hmap : c1.map LinkedCallee.toLinkEntry = c2.map LinkedCallee.toLinkEntry)\n\
         \x20\x20(hstream : ∀ cur rest pc, validateCalleesStream c1 cur rest pc = validateCalleesStream c2 cur rest pc) :\n\
         \x20\x20validateStoreWorldLinked prog c1 callerChunks linkedImageChunks =\n\
         \x20\x20validateStoreWorldLinked prog c2 callerChunks linkedImageChunks := by\n\
         \x20\x20unfold validateStoreWorldLinked\n\
         \x20\x20dsimp only\n\
         \x20\x20rw [hmap]\n\
         \x20\x20cases validateStoreWorldProg prog (c2.map LinkedCallee.toLinkEntry) callerChunks with\n\
         \x20\x20| false => rfl\n\
         \x20\x20| true =>\n\
         \x20\x20\x20\x20cases validateStoreWorldCallerPrefix prog (c2.map LinkedCallee.toLinkEntry) linkedImageChunks with\n\
         \x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20| ok cur3 rest3 pc3 => exact hstream cur3 rest3 pc3\n\n",
    );
    out.push_str(&format!(
        "theorem sw_validate_linked\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20validateStoreWorldLinked {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks = true :=\n\
         \x20\x20(sw_validate_congr {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) swCallerChunks swLinkedImageChunks (sw_link_table_eq ymmInit zmmHiInit kInit) (sw_callees_stream_eq ymmInit zmmHiInit kInit)).trans sw_validate_linked_closed\n\n"
    ));
    if use_sw_pre_map {
        out.push_str(&format!(
            "theorem sw_check_safe\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20checkStoreWorldSafeWithCallees {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} swPreMap = true := by\n\
             \x20\x20rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n\
             \x20\x20rfl\n\n"
        ));
    } else {
        out.push_str(&format!(
            "theorem sw_check_safe\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20checkStoreWorldSafe {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} = true := by\n\
             \x20\x20rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n\
             \x20\x20rfl\n\n"
        ));
    }
    out.push_str(&format!(
        "theorem sw_static_stack_bound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) = {static_stack} := by\n\
         \x20\x20rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20rfl\n\n"
    ));

    // 4. Callee frame-preservation discharge
    out.push_str(
        "theorem sw_callees_frame_preserving\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ swLinkedCallees ymmInit zmmHiInit kInit, CalleeFramePreserving lc.contract := by\n",
    );
    if frame_proofs.is_empty() {
        out.push_str("  intro lc hlc\n  cases hlc\n\n");
    } else if frame_proofs.len() == 1 {
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [swLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  subst hlc\n  exact {}\n\n",
            frame_proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; frame_proofs.len()].join(" | ");
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [swLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  rcases hlc with {disj}\n"
        ));
        for fp in &frame_proofs {
            out.push_str(&format!("  · exact {fp}\n"));
        }
        out.push('\n');
    }

    let hsafe_discharge = if use_sw_pre_map {
        format!(
            "checkStoreWorldSafeWithCallees_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} swPreMap\n    (sw_check_safe ymmInit zmmHiInit kInit) (sw_pre_map_sound ymmInit zmmHiInit kInit) init writable hpre"
        )
    } else {
        format!(
            "checkStoreWorldSafe_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident}\n    (sw_check_safe ymmInit zmmHiInit kInit) init writable hpre"
        )
    };

    // 5. Top-level concrete linked-binary certification theorem combining
    //    `validateStoreWorldLinked_sound` + `checkStoreWorldSafe*_sound` on actual ELF bytes,
    //    quantified UNIVERSALLY over arbitrary incoming vector & opmask state `(ymmInit, zmmHiInit, kInit)`!
    out.push_str(&format!(
        "theorem sw_store_world_pcc_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm)\n\
         \x20\x20(zmmHiInit : YmmReg → BitVec 256)\n\
         \x20\x20(kInit : KReg → BitVec 64)\n\
         \x20\x20(init : MemAbiInitState)\n\
         \x20\x20(writable : List MemRange)\n\
         \x20\x20(stackLimit : Nat)\n\
         \x20\x20(stackMem0 : Mem)\n\
         \x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20(hstack : {static_stack} ≤ stackLimit)\n\
         \x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20(hpre : SWEntryPreSat {entry_pre_ident} init writable) :\n\
         \x20\x20let linkTable := (swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
         \x20\x20let spec := evalStoreWorldProg {prog_ident} linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecStoreWorldLinked swLinkedImageChunks.flatten (swLinkedCallees ymmInit zmmHiInit kInit) havoc steps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ swStepBound {prog_ident} linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
         \x20\x20have hstack' : swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
         \x20\x20have hsafe := {hsafe_discharge}\n\
         \x20\x20have hres := validateStoreWorldLinked_sound {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks\n\
         \x20\x20\x20\x20(sw_validate_linked ymmInit zmmHiInit kInit) (sw_callees_frame_preserving ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only at hres\n\
         \x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
         \x20\x20exact hres\n\n"
    ));

    // 5B. Callee resource-soundness discharge + companion inclusive resource-soundness theorem
    //     (`validateStoreWorldLinked_inclusive_sound`, bounding `totalSteps ≤ swInclusiveStepBound`,
    //     with concrete non-vacuous `lc.peakStackFn`, unit: modeled x86_64 machine instructions!)
    out.push_str(
        "theorem sw_callees_resource_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ swLinkedCallees ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n",
    );
    if resource_proofs.is_empty() {
        out.push_str("  intro lc hlc\n  cases hlc\n\n");
    } else if resource_proofs.len() == 1 {
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [swLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  subst hlc\n  exact {}\n\n",
            resource_proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; resource_proofs.len()].join(" | ");
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [swLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  rcases hlc with {disj}\n"
        ));
        for rp in &resource_proofs {
            out.push_str(&format!("  · exact {rp}\n"));
        }
        out.push('\n');
    }

    out.push_str(&format!(
        "theorem sw_inclusive_resource_sound\n\
         \x20\x20(ymmInit : YmmReg → Ymm)\n\
         \x20\x20(zmmHiInit : YmmReg → BitVec 256)\n\
         \x20\x20(kInit : KReg → BitVec 64)\n\
         \x20\x20(init : MemAbiInitState)\n\
         \x20\x20(writable : List MemRange)\n\
         \x20\x20(stackLimit : Nat)\n\
         \x20\x20(stackMem0 : Mem)\n\
         \x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20(hstack : {static_stack} ≤ stackLimit)\n\
         \x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20(hpre : SWEntryPreSat {entry_pre_ident} init writable) :\n\
         \x20\x20let linkTable := (swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
         \x20\x20let spec := evalStoreWorldProg {prog_ident} linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes swLinkedImageChunks.flatten (swLinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ swStepBound {prog_ident} linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20totalSteps ≤ swInclusiveStepBound {prog_ident} linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
         \x20\x20have hstack' : swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
         \x20\x20have hsafe := {hsafe_discharge}\n\
         \x20\x20have hres := validateStoreWorldLinked_inclusive_sound {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks\n\
         \x20\x20\x20\x20(sw_validate_linked ymmInit zmmHiInit kInit) (sw_callees_frame_preserving ymmInit zmmHiInit kInit) (sw_callees_resource_sound ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only at hres\n\
         \x20\x20rw [sw_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
         \x20\x20exact hres\n\n"
    ));

    // 6. Constructive non-vacuity witness (`checkSWEntryPreSat_sound_full`):
    //    proves `SWEntryPreSat` + stack alignment/disjointness is inhabited!
    out.push_str(&format!(
        "theorem sw_entry_pre_nonvacuous :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n\
         \x20\x20\x20\x20SWEntryPreSat {entry_pre_ident} init writable :=\n\
         \x20\x20checkSWEntryPreSat_sound_full {entry_pre_ident} {static_stack} (by decide) rfl\n\n"
    ));

    // 7. Optional NSSA-2C lifted `StoreWorldCallee` contract + frame + resource theorems
    //    for `--register-store` (strictly using `&CanonicalStoreWorldCalleeIds`!).
    if let Some((canon_ids, raw_linked_hash, arity)) = export_lifted {
        let ns = canon_ids.lean_module();
        out.push_str(&format!("end {ns}\n\n"));
        let (prog_ref, entry_pre_ref) = if parsed_defs.is_some() {
            (format!("{ns}.{prog_ident}"), format!("{ns}.{entry_pre_ident}"))
        } else {
            (prog_ident.to_string(), entry_pre_ident.to_string())
        };
        let fn_ident = canon_ids.lean_callee_fn();
        let contract_thm = canon_ids.lean_contract_theorem();
        let frame_thm = canon_ids.lean_frame_theorem();
        let res_thm = canon_ids.lean_resource_theorem();
        out.push_str(&format!(
            "noncomputable def {fn_ident}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20StoreWorldCallee :=\n\
             \x20\x20store_world_to_callee_contract\n\
             \x20\x20\x20\x20\"{raw_linked_hash}\"\n\
             \x20\x20\x20\x20{arity}\n\
             \x20\x20\x20\x20targetOff\n\
             \x20\x20\x20\x20{prog_ref}\n\
             \x20\x20\x20\x20({ns}.swLinkedCallees ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20{ns}.swCallerChunks\n\
             \x20\x20\x20\x20{ns}.swLinkedImageChunks\n\
             \x20\x20\x20\x20{entry_pre_ref}\n\
             \x20\x20\x20\x20{ns}.swPreMap\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20({ns}.sw_validate_linked ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_check_safe ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_frame_preserving ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_resource_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20(by rw [{ns}.sw_static_stack_bound ymmInit zmmHiInit kInit]; decide)\n\n"
        ));
        out.push_str(&format!(
            "theorem {frame_thm}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20CalleeFramePreserving ({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.contract :=\n\
             \x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).frame_sound\n\n"
        ));
        out.push_str(&format!(
            "theorem {res_thm}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20CalleeResourceSound\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.execFn\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.peakStackFn\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.calleeBytes\n\
             \x20\x20\x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.contract :=\n\
             \x20\x20({fn_ident} targetOff ymmInit zmmHiInit kInit).res_sound\n\n"
        ));
        out.push_str(&format!(
            "theorem {contract_thm}\n\
             \x20\x20(targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20let swc := {fn_ident} targetOff ymmInit zmmHiInit kInit\n\
             \x20\x20CalleeResourceSound swc.linked.execFn swc.linked.peakStackFn swc.linked.calleeBytes swc.linked.contract ∧\n\
             \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem),\n\
             \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 →\n\
             \x20\x20\x20\x20StackMemDisjoint init.rsp0 swc.linked.contract.calleeStackBytes init.readable writable →\n\
             \x20\x20\x20\x20swc.linked.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →\n\
             \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20ExecStoreWorldLinkedWithRes swc.linked.calleeBytes ({ns}.swLinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable swc.linked.contract.calleeStackBytes stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20steps ≤ swStepBound {prog_ref} (({ns}.swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) init ∧\n\
             \x20\x20\x20\x20\x20\x20totalSteps ≤ swc.linked.contract.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20post.rax = swc.linked.contract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = swc.linked.contract.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧\n\
             \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ swc.linked.contract.calleeStackBytes) :=\n\
             \x20\x20store_world_to_callee_resource_sound\n\
             \x20\x20\x20\x20\"{raw_linked_hash}\"\n\
             \x20\x20\x20\x20{arity}\n\
             \x20\x20\x20\x20targetOff\n\
             \x20\x20\x20\x20{prog_ref}\n\
             \x20\x20\x20\x20({ns}.swLinkedCallees ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20{ns}.swCallerChunks\n\
             \x20\x20\x20\x20{ns}.swLinkedImageChunks\n\
             \x20\x20\x20\x20{entry_pre_ref}\n\
             \x20\x20\x20\x20{ns}.swPreMap\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20({ns}.sw_validate_linked ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_check_safe ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_pre_map_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_frame_preserving ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20({ns}.sw_callees_resource_sound ymmInit zmmHiInit kInit)\n\
             \x20\x20\x20\x20rfl\n\
             \x20\x20\x20\x20(by rw [{ns}.sw_static_stack_bound ymmInit zmmHiInit kInit]; decide)\n\n"
        ));
        out.push_str(&format!("#print axioms {ns}.sw_store_world_pcc_sound\n"));
        out.push_str(&format!("#print axioms {ns}.sw_inclusive_resource_sound\n"));
        out.push_str(&format!("#print axioms {ns}.sw_entry_pre_nonvacuous\n"));
        for bthm in &binding_theorems {
            out.push_str(&format!("#print axioms {ns}.{bthm}\n"));
        }
        out.push_str(&format!("#print axioms {frame_thm}\n"));
        out.push_str(&format!("#print axioms {res_thm}\n"));
        out.push_str(&format!("#print axioms {contract_thm}\n"));
    } else {
        out.push_str("#print axioms sw_store_world_pcc_sound\n");
        out.push_str("#print axioms sw_inclusive_resource_sound\n");
        out.push_str("#print axioms sw_entry_pre_nonvacuous\n");
        for bthm in &binding_theorems {
            out.push_str(&format!("#print axioms {bthm}\n"));
        }
    }
    let qualified_binding_theorems: Vec<String> = binding_theorems
        .into_iter()
        .map(|bthm| {
            if let Some(ns) = internal_ns {
                format!("{ns}.{bthm}")
            } else {
                bthm
            }
        })
        .collect();
    Ok((out, qualified_binding_theorems))
}

/// Generate the consumer-owned Lean 4.35 verification module binding
/// `X86_64StoreWorldSem.validateStoreWorldLinked_sound` AND
/// `X86_64StoreWorldSem.checkStoreWorldSafe_sound` directly to the **ACTUAL extracted
/// loader-view ELF bytes** for a canonical built-in `StoreWorldProgram`.
pub fn render_store_world_pcc_lean_module(
    program: StoreWorldProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    let empty_bindings = BTreeMap::new();
    render_store_world_pcc_lean_module_inner(RenderStoreWorldLeanInnerParams {
        parsed_defs: None,
        prog_ident: program.lean_prog_ident(),
        entry_pre_ident: program.lean_entry_pre_ident(),
        static_stack: program.expected_static_stack_bound_bytes(),
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings: &empty_bindings,
        sw_store: None,
        export_lifted: None,
    })
    .map(|(src, _)| src)
}

/// Generate the consumer-owned Lean 4.35 verification module directly from an independently
/// consumer-parsed `StoreWorldSsaProgram` (`--ssa` mode), supporting admitted mutable `StoreWorld`
/// callees (`sw_callee_bindings`) with consumer-owned child constructor/AST/bytes/execFn binding
/// theorems (`sw_callee_binding_*`) and optional `--register-store` lifted callee exports.
pub fn render_store_world_ssa_pcc_lean_module_with_callees(
    parsed: &StoreWorldSsaProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
    sw_callee_bindings: &BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&StoreWorldCalleeStore>,
    export_lifted: Option<(&CanonicalStoreWorldCalleeIds, &Blake3Hex)>,
) -> Result<(String, Vec<String>), PccElfError> {
    let lifted_arg = export_lifted.map(|(ids, raw_h)| (ids, raw_h, parsed.arity()));
    render_store_world_pcc_lean_module_inner(RenderStoreWorldLeanInnerParams {
        parsed_defs: Some(parsed),
        prog_ident: "swParsedProg",
        entry_pre_ident: "swParsedEntryPre",
        static_stack: parsed.static_stack_bound_bytes(),
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings,
        sw_store,
        export_lifted: lifted_arg,
    })
}

/// Render the consumer-owned Lean verification module for an `ssa:*` `StoreWorld` program AND
/// compute the canonical `stmt_blake3` strictly over the base proposition (`export_lifted = None`,
/// `R34 P2-5`) so an ordinary `verify-store-world-pcc` receipt and a `--register-store`
/// `StoreWorldCalleeRecord` for the exact same source and bytes ALWAYS share the exact same
/// `stmt_blake3`.
pub(crate) fn render_store_world_ssa_pcc_lean_and_canonical_stmt(
    parsed: &StoreWorldSsaProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
    sw_callee_bindings: &BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&StoreWorldCalleeStore>,
    export_lifted: Option<(&CanonicalStoreWorldCalleeIds, &Blake3Hex)>,
) -> Result<(String, String, Vec<String>), PccElfError> {
    let (base_lean_src, base_binding_theorems) = render_store_world_ssa_pcc_lean_module_with_callees(
        parsed,
        caller_bytes,
        linked_image_bytes,
        callees,
        sw_callee_bindings,
        sw_store,
        None,
    )?;
    let stmt_blake3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, base_lean_src.as_bytes());
    let (lean_src, binding_theorems) = if let Some(lifted) = export_lifted {
        render_store_world_ssa_pcc_lean_module_with_callees(
            parsed,
            caller_bytes,
            linked_image_bytes,
            callees,
            sw_callee_bindings,
            sw_store,
            Some(lifted),
        )?
    } else {
        (base_lean_src, base_binding_theorems)
    };
    Ok((lean_src, stmt_blake3, binding_theorems))
}

/// Backwards-compatible wrapper for builtin-only `--ssa` Lean module rendering.
pub fn render_store_world_ssa_pcc_lean_module(
    parsed: &StoreWorldSsaProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    render_store_world_ssa_pcc_lean_module_with_callees(
        parsed,
        caller_bytes,
        linked_image_bytes,
        callees,
        &BTreeMap::new(),
        None,
        None,
    )
    .map(|(src, _)| src)
}

// ============================================================================
// Subprocess Sandbox, Olean Cache, Pure Axiom Audit, `nanoda_bin` 8 MB &
// `leanchecker-paranoid --fresh` Runner
// ============================================================================

#[cfg(unix)]
fn set_mode_checked(path: &Path, mode: u32) -> Result<(), PccElfError> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed setting permissions 0o{mode:o} on `{}`: {e}", path.display()),
        )
    })
}

#[cfg(not(unix))]
fn set_mode_checked(_path: &Path, _mode: u32) -> Result<(), PccElfError> {
    Ok(())
}

struct StoreWorldSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
    src: PathBuf,
    src_snapshot: PathBuf,
    out_olean: PathBuf,
    staged_base: PathBuf,
    staged_callees: PathBuf,
    build_stage: PathBuf,
}

impl StoreWorldSandbox {
    fn create(tag: &str) -> Result<Self, PccElfError> {
        let pid = std::process::id();
        let seq = STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("noble_pcc_sw_{tag}_{pid}_{seq}"));
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        let src = root.join("src");
        let src_snapshot = root.join("src_snapshot");
        let out_olean = root.join("olean");
        let staged_base = root.join("staged_base");
        let staged_callees = root.join("staged_callees");
        let build_stage = root.join("build_stage");
        for dir in [
            &root,
            &cwd,
            &home,
            &tmp,
            &src,
            &src_snapshot,
            &out_olean,
            &staged_base,
            &staged_callees,
            &build_stage,
        ] {
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            builder.create(dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating sandbox dir {}: {e}", dir.display()),
                )
            })?;
            set_mode_checked(dir, 0o700)?;
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
            src,
            src_snapshot,
            out_olean,
            staged_base,
            staged_callees,
            build_stage,
        })
    }
}

impl Drop for StoreWorldSandbox {
    fn drop(&mut self) {
        for dir in [
            &self.cwd,
            &self.home,
            &self.tmp,
            &self.src,
            &self.src_snapshot,
            &self.out_olean,
            &self.staged_base,
            &self.staged_callees,
            &self.build_stage,
            &self.root,
        ] {
            let _ = set_mode_checked(dir, 0o700);
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

/// Canonicalize `proof_dir` before switching `cwd` into the isolated sandbox so relative
/// paths (such as default `verification/gpu-lower/proofs`) work cleanly on cold caches.
pub fn canonicalize_store_world_proof_dir(proof_dir: &Path) -> Result<PathBuf, PccElfError> {
    fs::canonicalize(proof_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!(
                "failed canonicalizing proof_dir `{}`: {e}",
                proof_dir.display()
            ),
        )
    })
}

/// Build the strict `LEAN_PATH` search order for `StoreWorld` verification:
/// 1. Freshly compiled consumer module output directory (`out_olean`) strictly FIRST,
/// 2. Private read-only admitted base staging directory (`staged_base`),
/// 3. Private read-only admitted certified callee staging directory (`staged_callees`).
///
/// Raw `--olean-dir` and raw `--callee-store` directories NEVER enter `LEAN_PATH`.
pub fn build_store_world_lean_paths<'a>(
    out_olean: &'a Path,
    staged_base: &'a Path,
    staged_callees: &'a Path,
) -> [&'a Path; 3] {
    [out_olean, staged_base, staged_callees]
}

/// Stage ONLY already-authenticated in-memory `AdmittedStoreWorldCalleeOlean`s into private
/// read-only `staged_callees_dir` (`0o400` files inside `0o500` dir). Never places raw
/// `--callee-store` directories on `LEAN_PATH`.
pub fn stage_admitted_sw_callee_oleans(
    admitted: &[AdmittedStoreWorldCalleeOlean],
    staged_callees_dir: &Path,
) -> Result<(), PccElfError> {
    set_mode_checked(staged_callees_dir, 0o700)?;
    let mut staged: BTreeMap<&str, &str> = BTreeMap::new();
    for item in admitted {
        let mod_name = item.lean_module();
        if let Some(&prev_b3) = staged.get(mod_name) {
            if prev_b3 != item.olean().blake3() {
                return Err(PccElfError::new(
                    "E_PCC_SW_OLEAN_HASH_MISMATCH",
                    format!("conflicting staged .olean digest for StoreWorld callee `{mod_name}`"),
                ));
            }
            continue;
        }
        let dst = staged_callees_dir.join(format!("{mod_name}.olean"));
        fs::write(&dst, item.olean().as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging StoreWorld callee `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&dst, 0o400)?;
        staged.insert(mod_name, item.olean().blake3());
    }
    set_mode_checked(staged_callees_dir, 0o500)?;
    Ok(())
}

/// Write the pinned in-memory `STORE_WORLD_LEAN_MODULES` source snapshot into a private read-only
/// sandbox `src_snapshot/` directory (`0o400` files inside `0o500` dir) for zero-TOCTOU cold builds.
pub fn materialize_readonly_store_world_source_snapshot(
    source_snapshot: &BTreeMap<String, Vec<u8>>,
    snapshot_dir: &Path,
) -> Result<(), PccElfError> {
    set_mode_checked(snapshot_dir, 0o700)?;
    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let bytes = source_snapshot.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("pinned in-memory StoreWorld source snapshot missing `{mod_name}.lean`"),
            )
        })?;
        let dst = snapshot_dir.join(format!("{mod_name}.lean"));
        fs::write(&dst, bytes).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing source snapshot `{}`: {e}", dst.display()),
            )
        })?;
        set_mode_checked(&dst, 0o400)?;
    }
    set_mode_checked(snapshot_dir, 0o500)?;
    Ok(())
}

struct CmdOut {
    exit_code: Option<i32>,
    success: bool,
    stdout: String,
    stderr: String,
    elapsed_ms: u64,
}

fn run_cmd_timeout(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
) -> Result<CmdOut, PccElfError> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let start = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        PccElfError::new(
            "E_PCC_LEAN_UNAVAILABLE",
            format!("failed spawning `{label}`: {e}"),
        )
    })?;
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();
    let t_out = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stdout_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let t_err = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut p) = stderr_pipe {
            let _ = p.read_to_end(&mut buf);
        }
        buf
    });
    let deadline = Duration::from_millis(timeout_ms);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                if start.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = t_out.join();
                let _ = t_err.join();
                return Err(PccElfError::new(
                    "E_PCC_LEAN_UNAVAILABLE",
                    format!("failed waiting on `{label}`: {e}"),
                ));
            }
        }
    };
    let elapsed_ms = start.elapsed().as_millis() as u64;
    let stdout = String::from_utf8_lossy(&t_out.join().unwrap_or_default()).to_string();
    let stderr = String::from_utf8_lossy(&t_err.join().unwrap_or_default()).to_string();
    let Some(st) = status else {
        return Err(PccElfError::new(
            "E_PCC_LEAN_TIMEOUT",
            format!("`{label}` exceeded hard timeout of {timeout_ms} ms"),
        )
        .with_lean_details(elapsed_ms, Vec::new(), Some(format!("{stdout}{stderr}"))));
    };
    Ok(CmdOut {
        exit_code: st.code(),
        success: st.success(),
        stdout,
        stderr,
        elapsed_ms,
    })
}

/// Cryptographic sidecar manifest (`base-oleans-manifest.json`) authenticating every base
/// `STORE_WORLD_LEAN_MODULES` `.olean` in a cache directory against `semantics_blake3` and
/// `lean_binary_sha256`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldBaseOleansManifest {
    pub schema: String,
    pub semantics_blake3: String,
    pub lean_binary_sha256: String,
    pub modules: BTreeMap<String, String>,
    pub manifest_blake3: String,
}

/// Compute canonical domain-separated BLAKE3 over `StoreWorldBaseOleansManifest` fields.
pub fn compute_store_world_base_oleans_manifest_blake3(
    semantics_blake3: &str,
    lean_binary_sha256: &str,
    modules: &BTreeMap<String, String>,
) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA.as_bytes());
    buf.push(0);
    buf.extend_from_slice(semantics_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(lean_binary_sha256.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(modules.len() as u64).to_le_bytes());
    for (k, v) in modules {
        buf.extend_from_slice(k.as_bytes());
        buf.push(0);
        buf.extend_from_slice(v.as_bytes());
        buf.push(0);
    }
    blake3_domain(STORE_WORLD_BASE_OLEANS_MANIFEST_DOMAIN, &buf)
}

/// Verify compiled-in `PINNED_STORE_WORLD_SEMANTICS_BLAKE3` (and optional `--expected-source-closure`).
///
/// Rejects any `--proof-dir` whose semantics closure hash disagrees fail-closed with
/// `E_PCC_SEMANTICS_PIN_MISMATCH` unless `trust.allow_unpinned_semantics == true`.
/// Returns `Ok(true)` when `semantics_blake3 == PINNED_STORE_WORLD_SEMANTICS_BLAKE3`, or
/// `Ok(false)` when explicitly opted into `--allow-unpinned-semantics` on a non-pinned closure.
pub fn verify_store_world_semantics_pin(
    semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<bool, PccElfError> {
    if let Some(ref explicit) = trust.expected_source_closure {
        let norm = explicit.trim().to_ascii_lowercase();
        if norm.len() != 64 || !norm.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!("invalid --expected-source-closure digest `{explicit}` (expected 64 hex chars)"),
            ));
        }
        if semantics_blake3 != norm {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "proof-dir semantics_blake3 ({semantics_blake3}) disagrees with --expected-source-closure ({norm})"
                ),
            ));
        }
    }

    let matches_pin = semantics_blake3 == PINNED_STORE_WORLD_SEMANTICS_BLAKE3;
    if !matches_pin && !trust.allow_unpinned_semantics {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "proof-dir semantics_blake3 ({semantics_blake3}) disagrees with compiled-in PINNED_STORE_WORLD_SEMANTICS_BLAKE3 ({PINNED_STORE_WORLD_SEMANTICS_BLAKE3}); pass --allow-unpinned-semantics only for unpinned-dev runs"
            ),
        ));
    }
    Ok(matches_pin)
}

fn is_pinned_release_lean_trust(
    trust: &LeanTrustOptions,
    resolved_lean_binary_sha256: &str,
) -> bool {
    if trust.allow_unpinned_lean {
        return false;
    }
    if let Some(ref explicit) = trust.expected_lean_sha256 {
        if !explicit
            .trim()
            .eq_ignore_ascii_case(PINNED_LEAN_435_BINARY_SHA256)
        {
            return false;
        }
    }
    if let Some(ref explicit_lib) = trust.expected_libleanshared_sha256 {
        if !explicit_lib
            .trim()
            .eq_ignore_ascii_case(PINNED_LIBLEANSHARED_435_SHA256)
        {
            return false;
        }
    }
    resolved_lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256
}

/// Closed enum describing which independent-kernel check mode ran for `verify-store-world-pcc`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreWorldIndependentKernelMode {
    /// Lean 4.35 only (`--independent-kernel` omitted).
    None,
    /// Full independent replay (`leanexport` -> `nanoda_bin` 8 MiB + `leanchecker-paranoid --fresh`).
    FullParanoid,
    /// Incremental certified-base replay (`leanexport` -> `nanoda_bin` 8 MiB on new kernel atop
    /// authenticated hash-pinned `leanchecker-paranoid --fresh`-certified `X86_64StoreWorldSem` base).
    PinnedParanoidBase,
}

/// Compute honest `trust_model` label for `VerifyStoreWorldPccReceipt` for a closed
/// `StoreWorldIndependentKernelMode`, enforcing strict pinned release Lean 4.35, pinned semantics,
/// authenticated base `.olean`s, and pinned external `--callee-store` (if used).
pub fn compute_store_world_trust_model_for_mode(
    mode: StoreWorldIndependentKernelMode,
    semantics_pinned: bool,
    base_oleans_authenticated: bool,
    callee_store_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    let label = match mode {
        StoreWorldIndependentKernelMode::FullParanoid => RELEASE_TRUST_MODEL,
        StoreWorldIndependentKernelMode::PinnedParanoidBase => TRUST_MODEL_PINNED_PARANOID_BASE,
        StoreWorldIndependentKernelMode::None => "lean4.35-only",
    };
    classify_trust_model_with_label(
        label,
        semantics_pinned,
        base_oleans_authenticated,
        callee_store_pinned,
        trust,
        lean_binary_sha256,
    )
}

/// Compute honest `trust_model` label for `VerifyStoreWorldPccReceipt`, incorporating BOTH
/// external `--callee-store` pinning (R9 P0) AND base `.olean` cache authentication (R9 P1 #4).
///
/// Requires strict pinned release Lean 4.35 (`lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256`),
/// pinned semantics, authenticated base `.olean`s (cold build or explicit `--require-pinned-oleans`
/// with `--expected-olean-blake3`), AND pinned external `--callee-store` (if used) to claim
/// `"lean4.35+nanoda-8MB+leanchecker-paranoid"`.
pub fn compute_store_world_trust_model_with_pins(
    independent_kernel: bool,
    semantics_pinned: bool,
    base_oleans_authenticated: bool,
    callee_store_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    let mode = if independent_kernel {
        StoreWorldIndependentKernelMode::FullParanoid
    } else {
        StoreWorldIndependentKernelMode::None
    };
    compute_store_world_trust_model_for_mode(
        mode,
        semantics_pinned,
        base_oleans_authenticated,
        callee_store_pinned,
        trust,
        lean_binary_sha256,
    )
}

/// Mint release-consumable `authenticated_base_olean_pins` ONLY when ALL FOUR hold (R11 P1 #2 + R12 #1):
/// 1. `base_oleans_authenticated == true` (cold build or externally pinned warm cache),
/// 2. `semantics_pinned && !trust.allow_unpinned_semantics`,
/// 3. `callee_store_pinned == true` (`!allow_unpinned_callee_store` and pinned/absent external store), AND
/// 4. strict pinned release Lean 4.35 (`!allow_unpinned_lean`, no non-release `--expected-lean-sha256`
///    / `--expected-libleanshared-sha256`, and `lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256`).
pub fn compute_authenticated_base_olean_pins(
    base_olean_pins: &BTreeMap<String, String>,
    base_oleans_authenticated: bool,
    semantics_pinned: bool,
    callee_store_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> Option<BTreeMap<String, String>> {
    if is_release_pinned_trust(
        semantics_pinned,
        base_oleans_authenticated,
        callee_store_pinned,
        trust,
        lean_binary_sha256,
    ) {
        Some(base_olean_pins.clone())
    } else {
        None
    }
}

/// Compute honest `trust_model` label for `VerifyStoreWorldPccReceipt` assuming authenticated base
/// `.olean`s and pinned (or absent) external callee store.
pub fn compute_store_world_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    compute_store_world_trust_model_with_pins(
        independent_kernel,
        semantics_pinned,
        true,
        true,
        trust,
        lean_binary_sha256,
    )
}

fn check_store_world_pinned_olean_expectations(
    mod_name: &str,
    actual_hash: &str,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    let has_pins = !trust.expected_olean_blake3.is_empty();
    if trust.require_pinned_oleans && !has_pins {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required (--require-pinned-oleans), but no --expected-olean-blake3 pins were supplied",
        ));
    }
    if has_pins {
        let Some(expected_hash) = trust.expected_olean_blake3.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                format!("expected_olean_blake3 pin table missing module `{mod_name}`"),
            ));
        };
        if actual_hash != expected_hash {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
                format!(
                    "module `{mod_name}.olean` BLAKE3 ({actual_hash}) disagrees with pinned expected BLAKE3 ({expected_hash})"
                ),
            ));
        }
    }
    Ok(())
}

fn verify_and_read_store_world_base_oleans_manifest(
    olean_dir: &Path,
    expected_semantics_blake3: &str,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
) -> Result<(StoreWorldBaseOleansManifest, BTreeMap<String, VerifiedOleanBytes>), PccElfError> {
    let manifest_path = olean_dir.join(STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME);
    let manifest_meta = fs::symlink_metadata(&manifest_path).map_err(|_| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "missing cryptographic base `.olean` manifest {} (refusing bare/unmanifested `.olean` files)",
                manifest_path.display()
            ),
        )
    })?;
    if manifest_meta.file_type().is_symlink() || !manifest_meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "base `.olean` manifest {} must be a regular non-symlink file",
                manifest_path.display()
            ),
        ));
    }

    let raw = fs::read_to_string(&manifest_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("failed reading base `.olean` manifest {}: {e}", manifest_path.display()),
        )
    })?;
    let manifest: StoreWorldBaseOleansManifest = serde_json::from_str(&raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("malformed base `.olean` manifest {}: {e}", manifest_path.display()),
        )
    })?;

    let expected_manifest_hash = compute_store_world_base_oleans_manifest_blake3(
        &manifest.semantics_blake3,
        &manifest.lean_binary_sha256,
        &manifest.modules,
    );
    if manifest.schema != STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA
        || manifest.semantics_blake3 != expected_semantics_blake3
        || manifest.lean_binary_sha256 != expected_lean_binary_sha256
        || manifest.manifest_blake3 != expected_manifest_hash
        || manifest.modules.len() != STORE_WORLD_LEAN_MODULES.len()
    {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!(
                "base `.olean` manifest at {} failed semantics_blake3/lean_binary_sha256/integrity check (expected semantics={}, manifest semantics={})",
                manifest_path.display(),
                expected_semantics_blake3,
                manifest.semantics_blake3
            ),
        ));
    }

    let mut verified_map: BTreeMap<String, VerifiedOleanBytes> = BTreeMap::new();
    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let Some(recorded_hash) = manifest.modules.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("base `.olean` manifest missing module `{mod_name}`"),
            ));
        };
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        let meta = fs::symlink_metadata(&olean_path).map_err(|_| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("base `.olean` cache missing `{mod_name}.olean` listed in manifest"),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!(
                    "base `.olean` {} must be a regular non-symlink file",
                    olean_path.display()
                ),
            ));
        }
        let bytes = fs::read(&olean_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("failed reading `{}`: {e}", olean_path.display()),
            )
        })?;
        let verified = VerifiedOleanBytes::from_authenticated_bytes(
            bytes,
            recorded_hash,
            "E_PCC_OLEAN_CACHE_TAMPERED",
            &format!("tampered base `.olean` `{mod_name}.olean`"),
        )?;
        check_store_world_pinned_olean_expectations(mod_name, verified.blake3(), trust)?;
        verified_map.insert(mod_name.to_string(), verified);
    }

    Ok((manifest, verified_map))
}

/// Verify `base-oleans-manifest.json` and EVERY base `.olean` file in `olean_dir` fail-closed.
///
/// Rejects bare `.olean`s, symlinked `.olean`/manifest files, corrupt JSON, mismatched
/// `semantics_blake3` / `lean_binary_sha256` / `manifest_blake3`, or any byte mismatch with
/// `E_PCC_OLEAN_CACHE_TAMPERED` (and enforces `trust.expected_olean_blake3` /
/// `trust.require_pinned_oleans` with `E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED`).
pub fn verify_store_world_base_oleans_manifest(
    olean_dir: &Path,
    expected_semantics_blake3: &str,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
) -> Result<StoreWorldBaseOleansManifest, PccElfError> {
    verify_and_read_store_world_base_oleans_manifest(
        olean_dir,
        expected_semantics_blake3,
        expected_lean_binary_sha256,
        trust,
    )
    .map(|(manifest, _)| manifest)
}

/// Stage ONLY already-verified in-memory `VerifiedOleanBytes` for `STORE_WORLD_LEAN_MODULES`
/// into private read-only `staged_base_dir` (`0o400` files inside `0o500` dir). Never touches or
/// re-reads any external cache directory!
pub fn stage_admitted_store_world_base_oleans_from_verified(
    base_oleans: &BTreeMap<String, VerifiedOleanBytes>,
    staged_base_dir: &Path,
) -> Result<(), PccElfError> {
    set_mode_checked(staged_base_dir, 0o700)?;

    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let verified = base_oleans.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_OLEAN_CACHE_TAMPERED",
                format!("verified base `.olean` map missing module `{mod_name}`"),
            )
        })?;
        let staged_path = staged_base_dir.join(format!("{mod_name}.olean"));
        fs::write(&staged_path, verified.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&staged_path, 0o400)?;
    }

    set_mode_checked(staged_base_dir, 0o500)?;
    Ok(())
}

/// Authenticate and stage ONLY the explicitly admitted `STORE_WORLD_LEAN_MODULES` `.olean`s
/// from `olean_dir` (verified against `base-oleans-manifest.json` + optional
/// `--expected-olean-blake3` pins) into private read-only `staged_base_dir` (`0o400` files inside
/// `0o500` dir). Any extra/rogue `.olean` (such as `StoreWorldPccVerify.olean`) sitting in
/// `--olean-dir` is NEVER staged and NEVER placed on `LEAN_PATH`.
pub fn stage_admitted_store_world_base_oleans(
    olean_dir: &Path,
    expected_semantics_blake3: &str,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
    staged_base_dir: &Path,
) -> Result<(), PccElfError> {
    let (_manifest, verified_base) = verify_and_read_store_world_base_oleans_manifest(
        olean_dir,
        expected_semantics_blake3,
        expected_lean_binary_sha256,
        trust,
    )?;
    stage_admitted_store_world_base_oleans_from_verified(&verified_base, staged_base_dir)
}

struct EnsureStoreWorldOleansParams<'a> {
    source_snapshot: &'a BTreeMap<String, Vec<u8>>,
    lean_bin: &'a Path,
    lean_binary_sha256: &'a str,
    semantics_blake3: &'a str,
    explicit_olean_dir: Option<&'a Path>,
    is_registering: bool,
    sandbox: &'a StoreWorldSandbox,
    trust: &'a LeanTrustOptions,
}

fn ensure_store_world_oleans(
    params: EnsureStoreWorldOleansParams<'_>,
) -> Result<(BTreeMap<String, VerifiedOleanBytes>, bool), PccElfError> {
    let EnsureStoreWorldOleansParams {
        source_snapshot,
        lean_bin,
        lean_binary_sha256,
        semantics_blake3,
        explicit_olean_dir,
        is_registering,
        sandbox,
        trust,
    } = params;
    let olean_dir = match explicit_olean_dir {
        Some(p) => {
            fs::create_dir_all(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating olean dir {}: {e}", p.display()),
                )
            })?;
            fs::canonicalize(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed canonicalizing olean dir {}: {e}", p.display()),
                )
            })?
        }
        None => {
            let root = resolve_private_olean_cache_root()?;
            let lean_tag = &lean_binary_sha256[..lean_binary_sha256.len().min(12)];
            let dir = root.join(format!("storeworld_v2_{}_{lean_tag}", &semantics_blake3[..16]));
            fs::create_dir_all(&dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating private olean cache dir {}: {e}", dir.display()),
                )
            })?;
            set_mode_checked(&dir, 0o700)?;
            fs::canonicalize(&dir).unwrap_or(dir)
        }
    };

    let manifest_path = olean_dir.join(STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME);
    let has_any_existing_olean = STORE_WORLD_LEAN_MODULES
        .iter()
        .any(|m| fs::symlink_metadata(olean_dir.join(format!("{m}.olean"))).is_ok());
    let has_warm_cache = fs::symlink_metadata(&manifest_path).is_ok() || has_any_existing_olean;
    let has_external_base_pins =
        trust.require_pinned_oleans && !trust.expected_olean_blake3.is_empty();

    if trust.require_pinned_oleans && trust.expected_olean_blake3.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED",
            "pinned .olean verification required (--require-pinned-oleans), but no --expected-olean-blake3 pins were supplied",
        ));
    }

    if has_warm_cache {
        if has_external_base_pins {
            // Externally pinned warm cache: authenticate manifest + every module against
            // explicit `--expected-olean-blake3` pins BEFORE staging or elaboration!
            let (_manifest, verified_map) = verify_and_read_store_world_base_oleans_manifest(
                &olean_dir,
                semantics_blake3,
                lean_binary_sha256,
                trust,
            )?;
            return Ok((verified_map, true));
        }
        if is_registering {
            if explicit_olean_dir.is_some() {
                return Err(PccElfError::new(
                    "E_PCC_REGISTER_UNPINNED_BASE_CACHE",
                    format!(
                        "--register-store refuses unpinned warm --olean-dir `{}`; pass an empty --olean-dir for a clean cold build or supply --require-pinned-oleans with explicit --expected-olean-blake3 pins",
                        olean_dir.display()
                    ),
                ));
            }
            // Default private cache during `--register-store` without external per-module pins:
            // fall through to force a clean cold build from `sandbox.src_snapshot`!
        } else if explicit_olean_dir.is_some() {
            if !trust.allow_unpinned_base_cache {
                return Err(PccElfError::new(
                    "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN",
                    format!(
                        "refusing unpinned warm --olean-dir `{}` pre-elaboration; pass an empty --olean-dir for a clean cold build, supply --require-pinned-oleans --expected-olean-blake3 <MOD=HEX,...>, or pass --allow-unpinned-base-cache for downgraded unpinned-dev diagnostics",
                        olean_dir.display()
                    ),
                ));
            }
            // Explicit `--allow-unpinned-base-cache` diagnostic opt-in: still verify manifest &
            // bytes, but report `base_oleans_authenticated = false` (`trust_model = "unpinned-dev"`).
            let (_manifest, verified_map) = verify_and_read_store_world_base_oleans_manifest(
                &olean_dir,
                semantics_blake3,
                lean_binary_sha256,
                trust,
            )?;
            return Ok((verified_map, false));
        } else if trust.allow_unpinned_base_cache {
            let (_manifest, verified_map) = verify_and_read_store_world_base_oleans_manifest(
                &olean_dir,
                semantics_blake3,
                lean_binary_sha256,
                trust,
            )?;
            return Ok((verified_map, false));
        }
        // Default private cache without `--allow-unpinned-base-cache` or external pins:
        // fall through to force a clean cold build from pinned `sandbox.src_snapshot`!
    }

    // Fresh empty cache: materialize the exact pinned in-memory source snapshot into a private
    // read-only sandbox `src_snapshot/` dir (`0o400` files in `0o500` dir) for zero-TOCTOU builds.
    // Compile EVERY `.olean` inside private `sandbox.build_stage`, read & hash from private
    // `sandbox.build_stage` BEFORE atomically publishing to `olean_dir`, and return those
    // `VerifiedOleanBytes` directly (ZERO re-read from `olean_dir`!).
    materialize_readonly_store_world_source_snapshot(source_snapshot, &sandbox.src_snapshot)?;

    let mut modules: BTreeMap<String, String> = BTreeMap::new();
    let mut verified_map: BTreeMap<String, VerifiedOleanBytes> = BTreeMap::new();
    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let src_path = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        let build_stage_olean = sandbox.build_stage.join(format!("{mod_name}.olean"));
        let private_tmp_olean = sandbox.build_stage.join(format!(
            ".{mod_name}.olean.compile.{}.{}",
            std::process::id(),
            STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut cmd = Command::new(lean_bin);
        cmd.arg("-R")
            .arg(&sandbox.src_snapshot)
            .arg("-o")
            .arg(&private_tmp_olean)
            .arg(&src_path);
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &[sandbox.build_stage.as_path()],
        );
        let out = run_cmd_timeout(
            cmd,
            STORE_WORLD_OLEAN_BUILD_TIMEOUT_MS,
            &format!("lean -o {mod_name}.olean"),
        )?;
        if !out.success || out.exit_code != Some(0) {
            let _ = fs::remove_file(&private_tmp_olean);
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_BUILD_FAILED",
                format!(
                    "failed compiling `{mod_name}.lean` into private sandbox build_stage (exit {:?})",
                    out.exit_code
                ),
            )
            .with_lean_details(
                out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", out.stdout, out.stderr)),
            ));
        }
        let verified = VerifiedOleanBytes::from_private_sandbox_build(&private_tmp_olean)?;
        if let Some(expected_hash) = trust
            .expected_olean_blake3
            .get(mod_name)
            .or_else(|| trust.expected_olean_blake3.get(&format!("{mod_name}.olean")))
        {
            if !verified.blake3().eq_ignore_ascii_case(expected_hash.trim()) {
                let _ = fs::remove_file(&private_tmp_olean);
                return Err(PccElfError::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "cold-built module `{mod_name}.olean` BLAKE3 ({}) disagrees with pinned expected BLAKE3 ({})",
                        verified.blake3(),
                        expected_hash.trim()
                    ),
                ));
            }
        }
        if let Err(err) =
            check_store_world_pinned_olean_expectations(mod_name, verified.blake3(), trust)
        {
            let _ = fs::remove_file(&private_tmp_olean);
            return Err(err);
        }
        fs::rename(&private_tmp_olean, &build_stage_olean).map_err(|e| {
            let _ = fs::remove_file(&private_tmp_olean);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging compiled dependency `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&build_stage_olean, 0o400)?;

        // Atomically publish the already-verified private bytes to external `olean_dir` using
        // exclusive `create_new(true)` temp files + `sync_all()` + `rename` (R10 P1-4).
        let pub_tmp = write_unique_exclusive_tmp(
            &olean_dir,
            &format!("{mod_name}.olean"),
            verified.as_bytes(),
        )?;
        fs::rename(&pub_tmp, &olean_path).map_err(|e| {
            let _ = fs::remove_file(&pub_tmp);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed moving `{mod_name}.olean` into cache: {e}"),
            )
        })?;
        modules.insert(mod_name.to_string(), verified.blake3().to_string());
        verified_map.insert(mod_name.to_string(), verified);
    }

    let manifest_blake3 = compute_store_world_base_oleans_manifest_blake3(
        semantics_blake3,
        lean_binary_sha256,
        &modules,
    );
    let manifest = StoreWorldBaseOleansManifest {
        schema: STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA.to_string(),
        semantics_blake3: semantics_blake3.to_string(),
        lean_binary_sha256: lean_binary_sha256.to_string(),
        modules,
        manifest_blake3,
    };
    let manifest_json = serde_json::to_string_pretty(&manifest).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing base olean manifest: {e}"),
        )
    })?;
    let manifest_payload = format!("{manifest_json}\n");
    let tmp_manifest = write_unique_exclusive_tmp(
        &olean_dir,
        STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME,
        manifest_payload.as_bytes(),
    )?;
    fs::rename(&tmp_manifest, &manifest_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_manifest);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed renaming base olean manifest into place: {e}"),
        )
    })?;

    Ok((verified_map, true))
}

fn is_pure_kernel_axiom(ax: &str) -> bool {
    matches!(ax, "propext" | "Classical.choice" | "Quot.sound")
}

fn parse_and_validate_pure_kernel_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let prefix_dep = format!("'{theorem_name}' depends on axioms: [");
    let prefix_none = format!("'{theorem_name}' does not depend on any axioms");
    for line in stdout.lines() {
        let t = line.trim();
        if t == prefix_none {
            return Ok(Vec::new());
        }
        if let Some(rest) = t.strip_prefix(&prefix_dep) {
            let Some(inner) = rest.strip_suffix(']') else {
                return Err(PccElfError::new(
                    "E_PCC_AXIOM_AUDIT_FAILED",
                    format!("malformed `#print axioms` line: `{t}`"),
                ));
            };
            let axioms: Vec<String> = inner
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            let forbidden: Vec<String> = axioms
                .iter()
                .filter(|a| !is_pure_kernel_axiom(a))
                .cloned()
                .collect();
            if !forbidden.is_empty() {
                return Err(PccElfError::new(
                    "E_PCC_FORBIDDEN_AXIOM",
                    format!(
                        "theorem `{theorem_name}` depends on forbidden axiom(s): [{}]",
                        forbidden.join(", ")
                    ),
                ));
            }
            return Ok(axioms);
        }
    }
    Err(PccElfError::new(
        "E_PCC_AXIOM_AUDIT_FAILED",
        format!("missing `#print axioms` output for `{theorem_name}`"),
    ))
}

fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

fn inspect_export_closure(
    export_path: &Path,
    required_theorems: &[&str],
) -> Result<(String, usize, String, Vec<String>), PccElfError> {
    let raw_bytes = fs::read(export_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("failed reading leanexport output: {e}"),
        )
    })?;
    if raw_bytes.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport produced an empty file",
        ));
    }
    let exported_bytes = raw_bytes.len();
    let export_blake3 = blake3::hash(&raw_bytes).to_hex().to_string();
    let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
    let mut found_theorems: BTreeSet<String> = BTreeSet::new();
    let mut axioms: BTreeSet<String> = BTreeSet::new();
    let mut format_version: Option<String> = None;

    for (line_idx, line_res) in BufReader::new(raw_bytes.as_slice()).lines().enumerate() {
        let line = line_res.map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("NDJSON read error line {}: {e}", line_idx + 1),
            )
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
            PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("malformed NDJSON line {}: {e}", line_idx + 1),
            )
        })?;
        if let Some(ver) = item
            .get("meta")
            .and_then(|m| m.get("format"))
            .and_then(|f| f.get("version"))
            .and_then(|v| v.as_str())
        {
            format_version = Some(ver.to_string());
        }
        if let Some(index) = item.get("in").and_then(|v| v.as_u64()) {
            if let Some(part) = item.get("str").or_else(|| item.get("num")) {
                if let Some(pre_id) = part.get("pre").and_then(|v| v.as_u64()) {
                    if let Some(prefix) = names.get(&pre_id) {
                        if let Some(tail) = part
                            .get("str")
                            .and_then(|v| v.as_str())
                            .map(ToString::to_string)
                            .or_else(|| {
                                part.get("i").and_then(|v| v.as_u64()).map(|n| n.to_string())
                            })
                        {
                            let full = if prefix.is_empty() {
                                tail
                            } else {
                                format!("{prefix}.{tail}")
                            };
                            names.insert(index, full);
                        }
                    }
                }
            }
        }
        for kind in ["axiom", "thm"] {
            if let Some(id) = item
                .get(kind)
                .and_then(|o| o.get("name"))
                .and_then(|v| v.as_u64())
            {
                if let Some(name) = names.get(&id) {
                    if kind == "axiom" {
                        axioms.insert(name.clone());
                    } else {
                        found_theorems.insert(name.clone());
                    }
                }
            }
        }
    }

    let format_version = format_version.ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "leanexport NDJSON missing meta.format.version",
        )
    })?;
    for req in required_theorems {
        if !found_theorems.contains(*req) {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("export closure omits required theorem `{req}`"),
            ));
        }
    }
    let forbidden: Vec<String> = axioms
        .iter()
        .filter(|a| !is_pure_kernel_axiom(a))
        .cloned()
        .collect();
    if !forbidden.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_FORBIDDEN_AXIOM",
            format!(
                "export closure declares forbidden axiom(s): [{}]",
                forbidden.join(", ")
            ),
        ));
    }
    let ordered: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect();
    Ok((format_version, exported_bytes, export_blake3, ordered))
}

// ============================================================================
// Incremental Hash-Pinned Certified `X86_64StoreWorldSem` Base PCC Cache
// (`certify-sw-base` + `verify-store-world-pcc --certified-base-cache <DIR>`)
// ============================================================================

/// Strictly parsed on-disk certificate (`<DIR>/sw-base-cert.json`) attesting that the complete
/// 10-module `X86_64StoreWorldSem` `.olean` closure inside `<DIR>/oleans/` was freshly compiled
/// from pinned sources and independently checked by BOTH `leanchecker-paranoid --fresh` AND
/// `nanoda_bin` (strict 8 MiB stack, pure-kernel axioms ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldBaseCert {
    pub schema: String,
    pub semantics_blake3: String,
    pub olean_blake3: BTreeMap<String, String>,
    pub lean_sha256: String,
    pub libleanshared_sha256: String,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_sha256: String,
    pub paranoid_verified: bool,
    pub nanoda_8mb_verified: bool,
    pub nanoda_stack_size_bytes: u64,
    pub nanoda_decl_count: usize,
    pub paranoid_elapsed_ms: u64,
    pub nanoda_elapsed_ms: u64,
    pub leanexport_elapsed_ms: u64,
    pub export_blake3: String,
    pub axioms: Vec<String>,
    pub cert_blake3: String,
}

/// Compute canonical domain-separated BLAKE3 over EVERY field of `StoreWorldBaseCert`
/// (excluding only `cert_blake3` itself; ZERO `..` struct wildcards!).
pub fn compute_sw_base_cert_blake3(cert: &StoreWorldBaseCert) -> String {
    let StoreWorldBaseCert {
        schema,
        semantics_blake3,
        olean_blake3,
        lean_sha256,
        libleanshared_sha256,
        leanexport_sha256,
        nanoda_sha256,
        leanchecker_paranoid_sha256,
        paranoid_verified,
        nanoda_8mb_verified,
        nanoda_stack_size_bytes,
        nanoda_decl_count,
        paranoid_elapsed_ms,
        nanoda_elapsed_ms,
        leanexport_elapsed_ms,
        export_blake3,
        axioms,
        cert_blake3: _self_digest,
    } = cert;

    let mut buf = Vec::new();
    for field in [
        schema.as_str(),
        semantics_blake3.as_str(),
        lean_sha256.as_str(),
        libleanshared_sha256.as_str(),
        leanexport_sha256.as_str(),
        nanoda_sha256.as_str(),
        leanchecker_paranoid_sha256.as_str(),
        export_blake3.as_str(),
    ] {
        buf.extend_from_slice(&(field.len() as u64).to_le_bytes());
        buf.extend_from_slice(field.as_bytes());
        buf.push(0);
    }
    buf.push(u8::from(*paranoid_verified));
    buf.push(u8::from(*nanoda_8mb_verified));
    buf.extend_from_slice(&nanoda_stack_size_bytes.to_le_bytes());
    buf.extend_from_slice(&(*nanoda_decl_count as u64).to_le_bytes());
    buf.extend_from_slice(&paranoid_elapsed_ms.to_le_bytes());
    buf.extend_from_slice(&nanoda_elapsed_ms.to_le_bytes());
    buf.extend_from_slice(&leanexport_elapsed_ms.to_le_bytes());
    buf.extend_from_slice(&(olean_blake3.len() as u64).to_le_bytes());
    for (mod_name, digest) in olean_blake3 {
        buf.extend_from_slice(&(mod_name.len() as u64).to_le_bytes());
        buf.extend_from_slice(mod_name.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&(digest.len() as u64).to_le_bytes());
        buf.extend_from_slice(digest.as_bytes());
        buf.push(0);
    }
    buf.extend_from_slice(&(axioms.len() as u64).to_le_bytes());
    for ax in axioms {
        buf.extend_from_slice(&(ax.len() as u64).to_le_bytes());
        buf.extend_from_slice(ax.as_bytes());
        buf.push(0);
    }
    blake3_domain(SW_BASE_CERT_DOMAIN, &buf)
}

/// Private-constructor authenticated in-memory `X86_64StoreWorldSem` base PCC cache.
///
/// Make Invalid States Unrepresentable (`AGENTS.md §3`): all fields are private so ONLY
/// `authenticate_store_world_base_cache` can mint this handle after validating `sw-base-cert.json`,
/// `cert_blake3`, `semantics_blake3`, all 5 pinned tool SHA-256 digests, `paranoid_verified`,
/// `nanoda_8mb_verified` (strict 8 MiB stack), pure-kernel axioms, and loading EVERY `.olean`
/// file into `VerifiedOleanBytes` once in memory (zero TOCTOU, never mutating `<DIR>/oleans/`).
#[derive(Clone, Debug)]
pub struct AuthenticatedStoreWorldBaseCache {
    cert: StoreWorldBaseCert,
    verified_oleans: BTreeMap<String, VerifiedOleanBytes>,
}

impl AuthenticatedStoreWorldBaseCache {
    pub fn cert(&self) -> &StoreWorldBaseCert {
        &self.cert
    }

    pub fn cert_blake3(&self) -> &str {
        &self.cert.cert_blake3
    }

    pub fn verified_oleans(&self) -> &BTreeMap<String, VerifiedOleanBytes> {
        &self.verified_oleans
    }
}

/// CLI / library request for `noble-pcc certify-sw-base --cache-dir <DIR>`.
#[derive(Clone, Debug)]
pub struct CertifySwBaseArgs {
    pub cache_dir: PathBuf,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Parameters for `authenticate_store_world_base_cache`.
pub struct AuthenticateBaseCacheParams<'a> {
    pub cache_dir: &'a Path,
    pub expected_semantics_blake3: &'a str,
    pub toolchain: &'a VerifiedLeanToolchain,
    pub ind_tools: &'a VerifiedIndependentKernelTools,
    pub trust: &'a LeanTrustOptions,
}

fn validate_hex_64_for_base_cert(label: &str, value: &str) -> Result<(), PccElfError> {
    Blake3Hex::parse(value).map(|_| ()).map_err(|_| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!("sw-base-cert.json field `{label}` is not a valid 64-hex lowercase digest"),
        )
    })
}

/// Strictly authenticate a certified `X86_64StoreWorldSem` base cache directory fail-closed:
/// - `E_PCC_BASE_CACHE_MISSING`: cache dir, `sw-base-cert.json`, or `oleans/` dir missing
/// - `E_PCC_BASE_CACHE_TAMPERED`: symlinked cert, invalid/duplicate JSON, unknown field, wrong
///   schema, `cert_blake3` mismatch (ANY 1-bit tamper in `sw-base-cert.json`), missing paranoid or
///   8 MiB `nanoda_bin` attestation, forbidden axiom, or incomplete module set
/// - `E_PCC_BASE_CACHE_SEMANTICS_DRIFT`: `semantics_blake3` disagrees with live `.lean` closure
/// - `E_PCC_BASE_CACHE_TOOL_DRIFT`: any binary SHA-256 (`lean`, `libleanshared.so`, `leanexport`,
///   `nanoda_bin`, `leanchecker-paranoid`) disagrees with the verified live toolchain
/// - `E_PCC_BASE_CACHE_OLEAN_MISMATCH`: any `.olean` missing, symlinked, or disagrees by even 1 bit
pub fn authenticate_store_world_base_cache(
    params: &AuthenticateBaseCacheParams<'_>,
) -> Result<AuthenticatedStoreWorldBaseCache, PccElfError> {
    let AuthenticateBaseCacheParams {
        cache_dir,
        expected_semantics_blake3,
        toolchain,
        ind_tools,
        trust,
    } = *params;

    let cache_meta = fs::metadata(cache_dir).map_err(|_| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_MISSING",
            format!(
                "certified base cache directory `{}` does not exist",
                cache_dir.display()
            ),
        )
    })?;
    if !cache_meta.is_dir() {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_MISSING",
            format!(
                "certified base cache path `{}` is not a directory",
                cache_dir.display()
            ),
        ));
    }
    let canon_cache_dir = fs::canonicalize(cache_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_MISSING",
            format!(
                "failed canonicalizing certified base cache `{}`: {e}",
                cache_dir.display()
            ),
        )
    })?;

    let cert_path = canon_cache_dir.join(SW_BASE_CERT_FILENAME);
    let oleans_dir = canon_cache_dir.join(SW_BASE_CERT_OLEANS_SUBDIR);
    let cert_meta = fs::symlink_metadata(&cert_path).map_err(|_| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_MISSING",
            format!(
                "certified base cache missing `{}`",
                cert_path.display()
            ),
        )
    })?;
    if cert_meta.file_type().is_symlink() || !cert_meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!(
                "certified base cert `{}` must be a regular non-symlink file",
                cert_path.display()
            ),
        ));
    }
    let oleans_meta = fs::symlink_metadata(&oleans_dir).map_err(|_| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_MISSING",
            format!(
                "certified base cache missing `{}` directory",
                oleans_dir.display()
            ),
        )
    })?;
    if oleans_meta.file_type().is_symlink() || !oleans_meta.is_dir() {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!(
                "certified base cache `{}` must be a real non-symlink directory",
                oleans_dir.display()
            ),
        ));
    }

    let raw_cert = fs::read_to_string(&cert_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!("failed reading `{}`: {e}", cert_path.display()),
        )
    })?;
    let parsed_obj = parse_strict_json_object(&raw_cert).map_err(|e| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!("malformed or duplicate-key JSON in `{}`: {e}", cert_path.display()),
        )
    })?;
    let cert: StoreWorldBaseCert = serde_json::from_value(parsed_obj).map_err(|e| {
        PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!("invalid StoreWorldBaseCert schema in `{}`: {e}", cert_path.display()),
        )
    })?;

    // Destructure exhaustively (ZERO `..` wildcards!) before validating every field.
    let StoreWorldBaseCert {
        ref schema,
        ref semantics_blake3,
        ref olean_blake3,
        ref lean_sha256,
        ref libleanshared_sha256,
        ref leanexport_sha256,
        ref nanoda_sha256,
        ref leanchecker_paranoid_sha256,
        paranoid_verified,
        nanoda_8mb_verified,
        nanoda_stack_size_bytes,
        nanoda_decl_count,
        paranoid_elapsed_ms: _paranoid_ms,
        nanoda_elapsed_ms: _nanoda_ms,
        leanexport_elapsed_ms: _leanexport_ms,
        ref export_blake3,
        ref axioms,
        ref cert_blake3,
    } = cert;

    if schema != SW_BASE_CERT_SCHEMA {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!(
                "sw-base-cert.json schema `{schema}` disagrees with expected `{SW_BASE_CERT_SCHEMA}`"
            ),
        ));
    }

    // Check canonical `cert_blake3` FIRST so ANY 1-bit tamper in ANY field fails closed with
    // `E_PCC_BASE_CACHE_TAMPERED` rather than being misclassified as drift.
    let recomputed_cert_blake3 = compute_sw_base_cert_blake3(&cert);
    if cert_blake3 != &recomputed_cert_blake3 {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!(
                "sw-base-cert.json cert_blake3 ({cert_blake3}) disagrees with recomputed canonical digest ({recomputed_cert_blake3})"
            ),
        ));
    }

    for (label, digest) in [
        ("semantics_blake3", semantics_blake3.as_str()),
        ("lean_sha256", lean_sha256.as_str()),
        ("libleanshared_sha256", libleanshared_sha256.as_str()),
        ("leanexport_sha256", leanexport_sha256.as_str()),
        ("nanoda_sha256", nanoda_sha256.as_str()),
        ("leanchecker_paranoid_sha256", leanchecker_paranoid_sha256.as_str()),
        ("export_blake3", export_blake3.as_str()),
        ("cert_blake3", cert_blake3.as_str()),
    ] {
        validate_hex_64_for_base_cert(label, digest)?;
    }

    if !paranoid_verified
        || !nanoda_8mb_verified
        || nanoda_stack_size_bytes != STORE_WORLD_NANODA_STACK_BYTES
        || nanoda_decl_count == 0
    {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!(
                "sw-base-cert.json lacks complete dual-kernel certification (paranoid_verified={paranoid_verified}, nanoda_8mb_verified={nanoda_8mb_verified}, stack={nanoda_stack_size_bytes}, decls={nanoda_decl_count})"
            ),
        ));
    }
    for ax in axioms {
        if !is_pure_kernel_axiom(ax) {
            return Err(PccElfError::new(
                "E_PCC_BASE_CACHE_TAMPERED",
                format!("sw-base-cert.json records forbidden axiom `{ax}`"),
            ));
        }
    }
    if olean_blake3.len() != STORE_WORLD_LEAN_MODULES.len() {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_TAMPERED",
            format!(
                "sw-base-cert.json olean_blake3 count ({}) disagrees with expected module closure ({})",
                olean_blake3.len(),
                STORE_WORLD_LEAN_MODULES.len()
            ),
        ));
    }
    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let Some(digest) = olean_blake3.get(mod_name) else {
            return Err(PccElfError::new(
                "E_PCC_BASE_CACHE_TAMPERED",
                format!("sw-base-cert.json missing olean_blake3 entry for `{mod_name}`"),
            ));
        };
        validate_hex_64_for_base_cert(mod_name, digest)?;
    }

    // Semantics closure drift check against live `.lean` source snapshot.
    if semantics_blake3 != expected_semantics_blake3 {
        return Err(PccElfError::new(
            "E_PCC_BASE_CACHE_SEMANTICS_DRIFT",
            format!(
                "certified base cache semantics_blake3 ({semantics_blake3}) disagrees with current proof-dir closure ({expected_semantics_blake3}); re-run `noble-pcc certify-sw-base`"
            ),
        ));
    }

    // Toolchain binary SHA-256 drift check across ALL 5 pinned binaries.
    for (tool_name, cert_hash, live_hash) in [
        ("lean", lean_sha256.as_str(), toolchain.lean_binary_sha256.as_str()),
        (
            "libleanshared.so",
            libleanshared_sha256.as_str(),
            toolchain.libleanshared_sha256.as_str(),
        ),
        (
            "leanexport",
            leanexport_sha256.as_str(),
            ind_tools.leanexport_sha256.as_str(),
        ),
        (
            "nanoda_bin",
            nanoda_sha256.as_str(),
            ind_tools.nanoda_sha256.as_str(),
        ),
        (
            "leanchecker-paranoid",
            leanchecker_paranoid_sha256.as_str(),
            ind_tools.leanchecker_paranoid_sha256.as_str(),
        ),
    ] {
        if cert_hash != live_hash {
            return Err(PccElfError::new(
                "E_PCC_BASE_CACHE_TOOL_DRIFT",
                format!(
                    "certified base cache `{tool_name}` SHA-256 ({cert_hash}) disagrees with live verified binary ({live_hash}); re-run `noble-pcc certify-sw-base`"
                ),
            ));
        }
    }

    // Read EVERY `.olean` once into memory, reject symlinks, verify exact BLAKE3 against
    // `cert.olean_blake3` (AND any explicit `--expected-olean-blake3` CLI pins).
    let mut verified_oleans: BTreeMap<String, VerifiedOleanBytes> = BTreeMap::new();
    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let recorded_hash = olean_blake3.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_BASE_CACHE_TAMPERED",
                format!("sw-base-cert.json missing module `{mod_name}`"),
            )
        })?;
        let olean_path = oleans_dir.join(format!("{mod_name}.olean"));
        let meta = fs::symlink_metadata(&olean_path).map_err(|_| {
            PccElfError::new(
                "E_PCC_BASE_CACHE_OLEAN_MISMATCH",
                format!(
                    "certified base cache missing `{mod_name}.olean` at `{}`",
                    olean_path.display()
                ),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(PccElfError::new(
                "E_PCC_BASE_CACHE_OLEAN_MISMATCH",
                format!(
                    "certified base cache `{}` must be a regular non-symlink file",
                    olean_path.display()
                ),
            ));
        }
        let bytes = fs::read(&olean_path).map_err(|e| {
            PccElfError::new(
                "E_PCC_BASE_CACHE_OLEAN_MISMATCH",
                format!("failed reading `{}`: {e}", olean_path.display()),
            )
        })?;
        let verified = VerifiedOleanBytes::from_authenticated_bytes(
            bytes,
            recorded_hash,
            "E_PCC_BASE_CACHE_OLEAN_MISMATCH",
            &format!("certified base cache `.olean` mismatch for `{mod_name}.olean`"),
        )?;
        check_store_world_pinned_olean_expectations(mod_name, verified.blake3(), trust)?;
        verified_oleans.insert(mod_name.to_string(), verified);
    }

    Ok(AuthenticatedStoreWorldBaseCache {
        cert,
        verified_oleans,
    })
}

/// Closed enum controlling whether `run_independent_dual_kernel_recheck` runs full
/// `leanchecker-paranoid --fresh` OR relies on an already-authenticated, hash-pinned
/// `AuthenticatedStoreWorldBaseCache`.
enum ParanoidCheckMode<'a> {
    FullFresh,
    CertifiedBaseCache(&'a AuthenticatedStoreWorldBaseCache),
}

struct IndependentKernelRecheckParams<'a> {
    lean_bin: &'a Path,
    olean_paths: &'a [&'a Path],
    mod_name: &'a str,
    required_theorems: &'a [&'a str],
    sandbox: &'a StoreWorldSandbox,
    timeout_ms: u64,
    trust: &'a LeanTrustOptions,
    paranoid_mode: ParanoidCheckMode<'a>,
}

/// Run independent kernel replay:
/// - Always runs:
///   1. `leanexport` + `inspect_export_closure` (pure-kernel axioms ONLY, all roots present), AND
///   2. `nanoda_bin` (strict 8 MiB stack, `unpermitted_axiom_hard_error: true`).
/// - Under `ParanoidCheckMode::FullFresh`:
///   3. ALSO runs `leanchecker-paranoid --fresh --verbose <mod_name>`.
/// - Under `ParanoidCheckMode::CertifiedBaseCache`:
///   Skips redundant `leanchecker-paranoid --fresh` on the already-certified base closure and
///   honestly records `leanchecker_paranoid_passed: false`, `leanchecker_paranoid_ms: 0`.
fn run_independent_dual_kernel_recheck(
    params: &IndependentKernelRecheckParams<'_>,
) -> Result<StoreWorldIndependentKernelReport, PccElfError> {
    let IndependentKernelRecheckParams {
        lean_bin,
        olean_paths,
        mod_name,
        required_theorems,
        sandbox,
        timeout_ms,
        trust,
        ref paranoid_mode,
    } = *params;
    let ind_tools = resolve_and_verify_independent_kernel_tools(lean_bin, trust)?;
    let export_path = sandbox.root.join(format!("{mod_name}.export.ndjson"));

    // Step 1: `leanexport`
    let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
    exp_cmd.arg(mod_name).arg("--");
    for req in required_theorems {
        exp_cmd.arg(req);
    }
    apply_scrubbed_lean_env_with_paths(
        &mut exp_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        olean_paths,
    );
    let exp_out = run_cmd_timeout(exp_cmd, timeout_ms, "leanexport")?;
    if !exp_out.success || exp_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("leanexport failed (exit {:?})", exp_out.exit_code),
        )
        .with_lean_details(
            exp_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", exp_out.stdout, exp_out.stderr)),
        ));
    }
    fs::write(&export_path, exp_out.stdout.as_bytes()).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing export file: {e}"),
        )
    })?;

    let (format_version, exported_bytes, export_blake3, axioms) =
        inspect_export_closure(&export_path, required_theorems)?;

    // Step 2: `nanoda_bin` (strict 8 MB stack)
    let cfg_path = sandbox.root.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": STORE_WORLD_NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(
        &cfg_path,
        serde_json::to_vec_pretty(&cfg).unwrap_or_default(),
    )
    .map_err(|e| PccElfError::new("E_PCC_TEMP_IO", format!("failed writing nanoda cfg: {e}")))?;

    let mut nan_cmd = Command::new(&ind_tools.nanoda_bin);
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &[],
    );
    let nan_out = run_cmd_timeout(nan_cmd, timeout_ms, "nanoda_bin (8 MB stack)")?;
    if !nan_out.success || nan_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "nanoda_bin (8 MB stack) rejected export (exit {:?})",
                nan_out.exit_code
            ),
        )
        .with_lean_details(
            nan_out.elapsed_ms,
            Vec::new(),
            Some(format!("{}\n{}", nan_out.stdout, nan_out.stderr)),
        ));
    }
    let Some(checked) = parse_nanoda_checked_count(&nan_out.stdout) else {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            "nanoda_bin exited 0 without `Checked N declarations with no errors` sentinel",
        ));
    };

    // Step 3: `leanchecker-paranoid --fresh --verbose <mod_name>` (only under FullFresh!)
    let (leanchecker_paranoid_passed, leanchecker_paranoid_ms) = match paranoid_mode {
        ParanoidCheckMode::FullFresh => {
            let paranoid_timeout_ms =
                timeout_ms.max(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
            let mut lc_cmd = Command::new(&ind_tools.leanchecker_paranoid_bin);
            lc_cmd.args(["--fresh", "--verbose", mod_name]);
            apply_scrubbed_lean_env_with_paths(
                &mut lc_cmd,
                lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                olean_paths,
            );
            let lc_out =
                run_cmd_timeout(lc_cmd, paranoid_timeout_ms, "leanchecker-paranoid --fresh")?;
            if !lc_out.success || lc_out.exit_code != Some(0) {
                return Err(PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!(
                        "leanchecker-paranoid --fresh rejected `{mod_name}` (exit {:?})",
                        lc_out.exit_code
                    ),
                )
                .with_lean_details(
                    lc_out.elapsed_ms,
                    Vec::new(),
                    Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
                ));
            }
            if let Err(reason) =
                validate_leanchecker_paranoid_output(mod_name, &lc_out.stdout, &lc_out.stderr)
            {
                return Err(PccElfError::new(
                    "E_PCC_INDEPENDENT_KERNEL_FAILED",
                    format!(
                        "leanchecker-paranoid --fresh sentinel/diagnostic check failed for `{mod_name}`: {reason}"
                    ),
                )
                .with_lean_details(
                    lc_out.elapsed_ms,
                    Vec::new(),
                    Some(format!("{}\n{}", lc_out.stdout, lc_out.stderr)),
                ));
            }
            (true, lc_out.elapsed_ms)
        }
        ParanoidCheckMode::CertifiedBaseCache(auth_base) => {
            // Double-check invariant on the authenticated handle (guaranteed true by constructor).
            if !auth_base.cert().paranoid_verified || !auth_base.cert().nanoda_8mb_verified {
                return Err(PccElfError::new(
                    "E_PCC_BASE_CACHE_TAMPERED",
                    "authenticated base cache missing paranoid/nanoda certification invariant",
                ));
            }
            (false, 0)
        }
    };

    Ok(StoreWorldIndependentKernelReport {
        nanoda_passed: true,
        nanoda_ms: nan_out.elapsed_ms,
        nanoda_declarations_checked: checked,
        nanoda_stack_size_bytes: STORE_WORLD_NANODA_STACK_BYTES,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes,
        export_blake3,
        export_format_version: format_version,
        axioms,
        leanexport_sha256: ind_tools.leanexport_sha256,
        nanoda_sha256: ind_tools.nanoda_sha256,
        leanchecker_paranoid_passed,
        leanchecker_paranoid_ms,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
        exported_theorem_roots: required_theorems.iter().map(|s| (*s).to_string()).collect(),
    })
}

/// Build the complete `X86_64StoreWorldSem` `.olean` closure freshly from a zero-TOCTOU in-memory
/// source snapshot, certify it ONCE with BOTH `leanchecker-paranoid --fresh X86_64StoreWorldSem`
/// AND `nanoda_bin` (strict 8 MiB stack, pure-kernel axioms ONLY), and atomically publish
/// `<cache_dir>/oleans/*.olean` + `<cache_dir>/sw-base-cert.json`.
///
/// NEVER writes `.olean` files into `proof_dir`!
pub fn run_certify_sw_base(args: &CertifySwBaseArgs) -> Result<StoreWorldBaseCert, PccElfError> {
    let canonical_proof_dir = canonicalize_store_world_proof_dir(&args.proof_dir)?;
    let (semantics_blake3, source_snapshot) =
        read_and_hash_store_world_semantics_snapshot(&canonical_proof_dir)?;
    let _semantics_pinned = verify_store_world_semantics_pin(&semantics_blake3, &args.trust)?;

    let verified_toolchain = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;
    let ind_tools =
        resolve_and_verify_independent_kernel_tools(&verified_toolchain.lean_bin, &args.trust)?;

    let sandbox = StoreWorldSandbox::create("certify_sw_base")?;
    materialize_readonly_store_world_source_snapshot(&source_snapshot, &sandbox.src_snapshot)?;

    let mut olean_blake3: BTreeMap<String, String> = BTreeMap::new();
    let mut verified_map: BTreeMap<String, VerifiedOleanBytes> = BTreeMap::new();
    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let src_path = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
        let build_stage_olean = sandbox.build_stage.join(format!("{mod_name}.olean"));
        let private_tmp_olean = sandbox.build_stage.join(format!(
            ".{mod_name}.olean.certify.{}.{}",
            std::process::id(),
            STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut cmd = Command::new(&verified_toolchain.lean_bin);
        cmd.arg("-R")
            .arg(&sandbox.src_snapshot)
            .arg("-o")
            .arg(&private_tmp_olean)
            .arg(&src_path);
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            &verified_toolchain.lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &[sandbox.build_stage.as_path()],
        );
        let out = run_cmd_timeout(
            cmd,
            STORE_WORLD_OLEAN_BUILD_TIMEOUT_MS,
            &format!("lean -o {mod_name}.olean (certify-sw-base)"),
        )?;
        if !out.success || out.exit_code != Some(0) {
            let _ = fs::remove_file(&private_tmp_olean);
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_BUILD_FAILED",
                format!(
                    "certify-sw-base failed compiling `{mod_name}.lean` (exit {:?})",
                    out.exit_code
                ),
            )
            .with_lean_details(
                out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", out.stdout, out.stderr)),
            ));
        }
        let verified = VerifiedOleanBytes::from_private_sandbox_build(&private_tmp_olean)?;
        if let Err(err) =
            check_store_world_pinned_olean_expectations(mod_name, verified.blake3(), &args.trust)
        {
            let _ = fs::remove_file(&private_tmp_olean);
            return Err(err);
        }
        fs::rename(&private_tmp_olean, &build_stage_olean).map_err(|e| {
            let _ = fs::remove_file(&private_tmp_olean);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging certified dependency `{mod_name}.olean`: {e}"),
            )
        })?;
        set_mode_checked(&build_stage_olean, 0o400)?;
        olean_blake3.insert(mod_name.to_string(), verified.blake3().to_string());
        verified_map.insert(mod_name.to_string(), verified);
    }

    stage_admitted_store_world_base_oleans_from_verified(&verified_map, &sandbox.staged_base)?;
    let staged_paths = [sandbox.staged_base.as_path()];

    // Run BOTH `leanexport` -> `nanoda_bin` (strict 8 MiB stack) AND
    // `leanchecker-paranoid --fresh --verbose X86_64StoreWorldSem` ONCE!
    let ind_report = run_independent_dual_kernel_recheck(&IndependentKernelRecheckParams {
        lean_bin: &verified_toolchain.lean_bin,
        olean_paths: &staged_paths,
        mod_name: "X86_64StoreWorldSem",
        required_theorems: SW_BASE_CERT_NANODA_ROOTS,
        sandbox: &sandbox,
        timeout_ms: args.timeout_ms,
        trust: &args.trust,
        paranoid_mode: ParanoidCheckMode::FullFresh,
    })?;

    // Publish `<cache_dir>/oleans/*.olean` and `<cache_dir>/sw-base-cert.json` atomically
    // from private in-memory `VerifiedOleanBytes` ONLY AFTER dual-kernel certification succeeded!
    fs::create_dir_all(&args.cache_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed creating certified base cache dir `{}`: {e}",
                args.cache_dir.display()
            ),
        )
    })?;
    let canon_cache_dir = fs::canonicalize(&args.cache_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed canonicalizing certified base cache dir `{}`: {e}",
                args.cache_dir.display()
            ),
        )
    })?;
    let oleans_dir = canon_cache_dir.join(SW_BASE_CERT_OLEANS_SUBDIR);
    if let Ok(meta) = fs::symlink_metadata(&oleans_dir) {
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(PccElfError::new(
                "E_PCC_BASE_CACHE_TAMPERED",
                format!(
                    "refusing non-directory or symlink `{}` when publishing certified base cache",
                    oleans_dir.display()
                ),
            ));
        }
    } else {
        fs::create_dir_all(&oleans_dir).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!(
                    "failed creating `{}`: {e}",
                    oleans_dir.display()
                ),
            )
        })?;
    }

    for &mod_name in STORE_WORLD_LEAN_MODULES {
        let verified = verified_map.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("internal error: missing verified `{mod_name}.olean`"),
            )
        })?;
        let dst_path = oleans_dir.join(format!("{mod_name}.olean"));
        let tmp_path = write_unique_exclusive_tmp(
            &oleans_dir,
            &format!("{mod_name}.olean"),
            verified.as_bytes(),
        )?;
        fs::rename(&tmp_path, &dst_path).map_err(|e| {
            let _ = fs::remove_file(&tmp_path);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed publishing certified `{mod_name}.olean`: {e}"),
            )
        })?;
    }

    let mut cert = StoreWorldBaseCert {
        schema: SW_BASE_CERT_SCHEMA.to_string(),
        semantics_blake3,
        olean_blake3,
        lean_sha256: verified_toolchain.lean_binary_sha256,
        libleanshared_sha256: verified_toolchain.libleanshared_sha256,
        leanexport_sha256: ind_tools.leanexport_sha256,
        nanoda_sha256: ind_tools.nanoda_sha256,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
        paranoid_verified: ind_report.leanchecker_paranoid_passed,
        nanoda_8mb_verified: ind_report.nanoda_passed,
        nanoda_stack_size_bytes: ind_report.nanoda_stack_size_bytes,
        nanoda_decl_count: ind_report.nanoda_declarations_checked,
        paranoid_elapsed_ms: ind_report.leanchecker_paranoid_ms,
        nanoda_elapsed_ms: ind_report.nanoda_ms,
        leanexport_elapsed_ms: ind_report.leanexport_ms,
        export_blake3: ind_report.export_blake3,
        axioms: ind_report.axioms,
        cert_blake3: String::new(),
    };
    cert.cert_blake3 = compute_sw_base_cert_blake3(&cert);

    let cert_json = serde_json::to_string_pretty(&cert).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing sw-base-cert.json: {e}"),
        )
    })?;
    let cert_payload = format!("{cert_json}\n");
    let cert_path = canon_cache_dir.join(SW_BASE_CERT_FILENAME);
    let tmp_cert =
        write_unique_exclusive_tmp(&canon_cache_dir, SW_BASE_CERT_FILENAME, cert_payload.as_bytes())?;
    fs::rename(&tmp_cert, &cert_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_cert);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed publishing `{}`: {e}", cert_path.display()),
        )
    })?;

    Ok(cert)
}

/// Split combined Lean stdout/stderr into individual diagnostic blocks on `file:line:col: error:`
/// / `error:` / `warning:` / `info:` header boundaries (R8 P3).
fn split_lean_diagnostic_blocks(combined: &str) -> Vec<String> {
    let is_diag_header = |line: &str| -> bool {
        let trimmed = line.trim_start();
        let lower = trimmed.to_ascii_lowercase();
        if lower.starts_with("error:")
            || lower.starts_with("warning:")
            || lower.starts_with("info:")
        {
            return true;
        }
        // Match `<path>:<line>:<col>: error:` / `: warning:` / `: info:`
        if let Some(pos) = lower
            .find(": error:")
            .or_else(|| lower.find(": warning:"))
            .or_else(|| lower.find(": info:"))
        {
            let prefix = &trimmed[..pos];
            // Require at least one `:` in the prefix (`file:line` or `file:line:col`)
            return prefix.contains(':');
        }
        false
    };

    let mut blocks: Vec<String> = Vec::new();
    let mut cur = String::new();
    for line in combined.lines() {
        if is_diag_header(line) && !cur.trim().is_empty() {
            blocks.push(std::mem::take(&mut cur));
        }
        if !cur.is_empty() {
            cur.push('\n');
        }
        cur.push_str(line);
    }
    if !cur.trim().is_empty() {
        blocks.push(cur);
    }
    blocks
}

/// Classify a Lean 4.35 `StoreWorldPccVerify` rejection into a deterministic machine-readable
/// error code distinguishing machine-byte mismatch, safety failure, non-vacuity failure, and
/// child callee binding failure.
///
/// Mirrors `pcc_leaf.rs::classify_leaf_lean_failure` and enforces R8 P3 block scoping:
/// - NEVER classifies recursion-depth, missing module/identifier, corrupt `.olean`, or timeout
///   errors as byte/safety/non-vacuity mismatches.
/// - Splits Lean output into individual diagnostic blocks and requires BOTH the mismatch marker
///   (`type mismatch` / `rfl` / `decide` / `definitionally equal`) AND the target theorem name to
///   appear within the **same** diagnostic block (zero cross-block false classification!).
pub fn classify_store_world_lean_failure(combined: &str) -> &'static str {
    let lower_all = combined.to_ascii_lowercase();
    let is_non_mismatch_err = lower_all.contains("unknown module")
        || lower_all.contains("unknown constant")
        || lower_all.contains("unknown identifier")
        || lower_all.contains("object file")
        || lower_all.contains("corrupt")
        || lower_all.contains("maximum recursion depth")
        || lower_all.contains("deterministic timeout")
        || lower_all.contains("heartbeat");
    if is_non_mismatch_err {
        return "E_PCC_STORE_WORLD_VERIFICATION_FAILED";
    }

    let blocks = split_lean_diagnostic_blocks(combined);
    let mut matched_code: Option<&'static str> = None;
    for block in &blocks {
        let lower = block.to_ascii_lowercase();
        let has_mismatch_diag = lower.contains("type mismatch")
            || lower.contains("definitionally equal")
            || lower.contains("tactic `rfl` failed")
            || lower.contains("tactic 'rfl' failed")
            || lower.contains("rfl failed")
            || lower.contains("tactic `decide` failed")
            || lower.contains("decide failed");
        if !has_mismatch_diag {
            continue;
        }
        if block.contains("sw_callee_binding_") {
            return "E_PCC_SW_CALLEE_BINDING_MISMATCH";
        }
        if block.contains("sw_validate_linked_closed")
            || block.contains("validateStoreWorldLinked")
        {
            matched_code = Some("E_PCC_SW_BYTES_MISMATCH");
            break;
        }
        if block.contains("sw_check_safe")
            || block.contains("checkStoreWorldSafe")
            || block.contains("checkStoreWorldSafeWithCallees")
        {
            matched_code.get_or_insert("E_PCC_SW_SAFETY_FAILED");
        } else if block.contains("sw_entry_pre_nonvacuous")
            || block.contains("checkSWEntryPreSat")
        {
            matched_code.get_or_insert("E_PCC_SW_NONVACUITY_FAILED");
        }
    }
    matched_code.unwrap_or("E_PCC_STORE_WORLD_VERIFICATION_FAILED")
}

// ============================================================================
// End-to-End `verify-store-world-pcc` Consumer Entry Point
// ============================================================================

/// Execute the full trusted consumer `verify-store-world-pcc` pipeline:
/// 1. Pre-flight check `--register-store` strict dual-kernel + pinned-trust gate
/// 2. Parse strictly data-only witness (`#[serde(deny_unknown_fields)]`)
/// 3. Extract loader-view executable `PT_LOAD` bytes from `--elf`
/// 4. Authenticate semantics pin, Lean 4.35 toolchain, and any `--callee-store` SW callees
/// 5. Generate consumer-owned hash-pinned Lean 4.35 verification module over ACTUAL ELF bytes
/// 6. Run SHA-256-pinned Lean 4.35 + pure-kernel axiom audit (including lifted theorems on `--register-store`)
/// 7. When `--independent-kernel`, run BOTH `nanoda_bin` (8 MB stack) AND `leanchecker-paranoid --fresh`
/// 8. When `--register-store`, hash private `sandbox.out_olean` via `VerifiedOleanBytes` BEFORE atomic publish!
pub fn run_verify_store_world_pcc(
    args: &VerifyStoreWorldPccArgs,
) -> Result<VerifyStoreWorldPccReceipt, PccElfError> {
    run_verify_store_world_pcc_with_registration(args).map(|(receipt, _)| receipt)
}

/// Full trusted consumer `verify-store-world-pcc` returning both the canonical receipt and
/// optional `--register-store` publication receipt.
pub fn run_verify_store_world_pcc_with_registration(
    args: &VerifyStoreWorldPccArgs,
) -> Result<
    (
        VerifyStoreWorldPccReceipt,
        Option<RegisteredStoreWorldCalleeReceipt>,
    ),
    PccElfError,
> {
    let expected_builtin_manifest_pin = validate_builtin_sw_manifest_write_gate(
        args.write_builtin_manifest.as_deref(),
        args.expected_builtin_sw_manifest_blake3.as_deref(),
    )?;
    if let Some(manifest_path) = args.write_builtin_manifest.as_deref() {
        let _ = reject_aliased_builtin_manifest_args(manifest_path, args)?;
    }
    if matches!(args.spec, StoreWorldVerifySpec::Builtin(_)) && args.register_store.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_SSA",
            "--register-store accepts ONLY genuine `ssa:<fn_name>` StoreWorld programs; built-in programs (`wire_echo_be` / `kv_wire_tx`) must use --write-builtin-manifest <PATH> --expected-builtin-sw-manifest-blake3 <HEX|absent>",
        ));
    }
    if matches!(args.spec, StoreWorldVerifySpec::SsaFile(_)) && args.write_builtin_manifest.is_some()
    {
        return Err(PccElfError::new(
            "E_PCC_BUILTIN_MANIFEST_REQUIRES_BUILTIN",
            "--write-builtin-manifest accepts ONLY built-in StoreWorld programs (`--program wire_echo_be|kv_wire_tx`); SSA programs use --register-store",
        ));
    }
    if args.certified_base_cache.is_some() && args.olean_dir.is_some() {
        return Err(PccElfError::new(
            "E_USAGE",
            "verify-store-world-pcc: --certified-base-cache and --olean-dir are mutually exclusive",
        ));
    }
    if args.certified_base_cache.is_some() && args.register_store.is_some() {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
            "--register-store requires full leanchecker-paranoid --fresh verification and cannot be combined with --certified-base-cache",
        ));
    }
    let expected_dest_pin = validate_sw_register_store_gate(
        args.register_store.as_deref(),
        args.independent_kernel,
        args.allow_unpinned_callee_store,
        args.expected_dest_store_blake3.as_deref(),
        &args.trust,
    )?;

    let witness_raw = fs::read_to_string(&args.witness_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading witness `{}`: {e}", args.witness_path.display()),
        )
    })?;
    let witness = parse_store_world_witness_data_only(&witness_raw)?;

    let elf_bytes = fs::read(&args.elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_IO",
            format!("failed reading ELF `{}`: {e}", args.elf_path.display()),
        )
    })?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    let canonical_proof_dir = canonicalize_store_world_proof_dir(&args.proof_dir)?;
    let (semantics_blake3, source_snapshot) =
        read_and_hash_store_world_semantics_snapshot(&canonical_proof_dir)?;
    let semantics_pinned = verify_store_world_semantics_pin(&semantics_blake3, &args.trust)?;

    let (sw_store, sw_store_blake3) = match args.callee_store {
        Some(ref p) => {
            let (store, b3) = StoreWorldCalleeStore::load_from_path_with_blake3(p)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            (Some(store), Some(b3))
        }
        None => (None, None),
    };
    validate_callee_store_pin(
        sw_store_blake3.as_deref(),
        args.expected_callee_store_blake3.as_deref(),
        args.require_pinned_store || args.register_store.is_some(),
        args.allow_unpinned_callee_store,
    )?;
    let callee_store_pinned = !args.allow_unpinned_callee_store
        && (sw_store_blake3.is_none() || args.expected_callee_store_blake3.is_some());

    // R10 P1-1 + R11 P1 #1: resolve ONE immutable `StoreWorldPriorPin` at preflight (before
    // rendering or invoking Lean), retain it, and enforce that EXACT pin under `StoreWorldStoreLock`
    // during publication without re-resolving!
    let same_path_callee_pin: Option<String> = match (
        args.register_store.as_deref(),
        args.callee_store.as_deref(),
        args.expected_callee_store_blake3.as_deref(),
    ) {
        (Some(rs_path), Some(cs_path), Some(exp_pin)) if same_store_json_path(cs_path, rs_path) => {
            Some(exp_pin.trim().to_ascii_lowercase())
        }
        _ => None,
    };
    let required_dest_prior_pin: Option<StoreWorldPriorPin> =
        if let Some(ref reg_store_path) = args.register_store {
            let (dest_json, _) = StoreWorldCalleeStore::resolve_store_paths(reg_store_path);
            let dest_current_b3 = StoreWorldCalleeStore::read_index_blake3_if_exists(&dest_json)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            Some(resolve_dest_store_prior_pin(
                dest_current_b3.as_deref(),
                expected_dest_pin.as_ref(),
                same_path_callee_pin.as_deref(),
            )?)
        } else {
            None
        };

    let extract_store_world_bytes = |symbol: &str| -> Result<VerifiedStoreWorldSlice, PccElfError> {
        if let Some(vaddr_start) = args.vaddr {
            if witness.linked_text_len == 0 || witness.linked_text_len > MAX_PCC_LINKED_TEXT_BYTES {
                return Err(PccElfError::new(
                    "E_PCC_WITNESS_MISMATCH",
                    format!(
                        "StoreWorld witness linked_text_len ({}) outside [1, {MAX_PCC_LINKED_TEXT_BYTES}] for --vaddr",
                        witness.linked_text_len
                    ),
                ));
            }
            let (_vaddr_end, bytes) =
                extract_static_pvh_vaddr_bytes(&elf_bytes, vaddr_start, witness.linked_text_len)?;
            Ok(VerifiedStoreWorldSlice {
                vaddr_start,
                bytes,
                elf_blake3: elf_blake3.clone(),
                extraction_mode: StoreWorldExtractionMode::StaticPvhVaddr,
            })
        } else {
            let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
                &elf_bytes,
                symbol,
                MAX_PCC_LINKED_TEXT_BYTES,
            )?;
            Ok(VerifiedStoreWorldSlice {
                vaddr_start: extracted.vaddr,
                bytes: extracted.bytes,
                elf_blake3: elf_blake3.clone(),
                extraction_mode: StoreWorldExtractionMode::DynamicSymbol,
            })
        }
    };

    let (
        program_label,
        default_symbol,
        ssa_blake3,
        sandbox_tag,
        verified_slice,
        verified_callees,
        parsed_opt,
        direct_sw_bindings,
        admitted_sw_oleans,
        register_canon_ids,
        builtin_program_opt,
    ) = match &args.spec {
        StoreWorldVerifySpec::Builtin(program) => {
            let symbol = args
                .elf_symbol
                .as_deref()
                .unwrap_or_else(|| program.canonical_name());
            let slice = extract_store_world_bytes(symbol)?;
            let verified_callees =
                validate_store_world_witness(*program, &witness, slice.bytes.len())?;
            (
                program.canonical_name().to_string(),
                symbol.to_string(),
                None,
                program.canonical_name().to_string(),
                slice,
                verified_callees,
                None,
                BTreeMap::new(),
                Vec::new(),
                None,
                Some(*program),
            )
        }
        StoreWorldVerifySpec::SsaFile(ssa_path) => {
            let ssa_raw = fs::read_to_string(ssa_path).map_err(|e| {
                PccElfError::new(
                    "E_PCC_IO",
                    format!("failed reading StoreWorld SSA `{}`: {e}", ssa_path.display()),
                )
            })?;
            let reg = CalleeRegistry::with_builtin_proved_kernels();
            let parsed = parse_store_world_ssa_with_sw_store(&ssa_raw, &reg, sw_store.as_ref())
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            let symbol = args
                .elf_symbol
                .as_deref()
                .unwrap_or_else(|| parsed.fn_name())
                .to_string();
            let slice = extract_store_world_bytes(&symbol)?;
            let verified_callees = validate_store_world_ssa_witness_with_sw_store(
                &parsed,
                &witness,
                slice.bytes.len(),
                sw_store.as_ref(),
            )?;
            let (direct_sw_bindings, admitted_sw_oleans) = authenticate_transitive_sw_callees(
                &parsed,
                sw_store.as_ref(),
                &semantics_blake3,
                &args.trust,
            )?;
            let raw_linked_hash = blake3::hash(&slice.bytes).to_hex().to_string();
            let linked_text_b3 = hash_pcc_text_bytes(&slice.bytes);
            let register_canon_ids = if args.register_store.is_some() {
                let core_digest = compute_store_world_contract_core_digest(
                    &parsed,
                    &raw_linked_hash,
                    &linked_text_b3,
                );
                Some(CanonicalStoreWorldCalleeIds::from_identity_hashes(
                    &core_digest,
                    &linked_text_b3,
                    &semantics_blake3,
                )?)
            } else {
                None
            };
            let tag: String = parsed
                .fn_name()
                .chars()
                .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
                .take(32)
                .collect();
            let label = format!("ssa:{}", parsed.fn_name());
            let ssa_b3 = parsed.ssa_blake3().to_string();
            (
                label,
                symbol,
                Some(ssa_b3),
                if tag.is_empty() {
                    "ssa".to_string()
                } else {
                    tag
                },
                slice,
                verified_callees,
                Some(parsed),
                direct_sw_bindings,
                admitted_sw_oleans,
                register_canon_ids,
                None,
            )
        }
    };
    let vaddr_start = verified_slice.vaddr_start;
    let linked_image_bytes = &verified_slice.bytes[..];
    let verified_toolchain = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;

    // Execute verification FIRST (ZERO `--register-store` or `--write-builtin-manifest` side
    // effects until AFTER `ReleaseChecker::certify` succeeds!).
    let (
        trust_model,
        stmt_blake3,
        lean_ms,
        axioms,
        base_olean_pins,
        authenticated_base_olean_pins,
        independent_kernel_recheck,
        base_cert_blake3,
        release_receipt_blake3,
        release_receipt,
        compiled_release_olean,
        release_certified,
    ) = if args.independent_kernel
        && semantics_pinned
        && callee_store_pinned
        && args.certified_base_cache.is_none()
    {
        if let CustodyMode::PinnedRelease(pinned_tc) =
            PinnedToolchain::classify(&verified_toolchain.lean_bin, &args.trust)?
        {
            if !args.trust.expected_olean_blake3.is_empty() {
                let compiled_pin =
                    ReleaseBasePin::for_approved_closure(ApprovedSourceClosure::StoreWorld)
                        .ok_or_else(|| {
                            PccElfError::new(
                                "E_RELEASE_BASE_UNAUTHENTICATED",
                                "missing compiled-in ReleaseBasePin for StoreWorld closure",
                            )
                        })?;
                compiled_pin.reject_conflicting_cli_pins(&args.trust.expected_olean_blake3)?;
            }

            let obligation = match (builtin_program_opt, parsed_opt.as_ref()) {
                (Some(program), None) => {
                    BoundObligation::for_store_world_builtin(StoreWorldBuiltinObligationInput {
                        program,
                        fn_name: &default_symbol,
                        caller_len: witness.caller_len,
                        linked_image_bytes,
                        verified_callees: &verified_callees,
                        static_stack_bound_bytes: witness.static_stack_bound_bytes,
                        proof_dir: &canonical_proof_dir,
                    })?
                }
                (None, Some(parsed)) => {
                    BoundObligation::for_store_world_ssa(StoreWorldSsaObligationInput {
                        parsed,
                        fn_name: &default_symbol,
                        caller_len: witness.caller_len,
                        linked_image_bytes,
                        verified_callees: &verified_callees,
                        direct_sw_bindings: &direct_sw_bindings,
                        sw_store: sw_store.as_ref(),
                        admitted_sw_oleans: &admitted_sw_oleans,
                        export_lifted: args.register_store.is_some(),
                        static_stack_bound_bytes: witness.static_stack_bound_bytes,
                        proof_dir: &canonical_proof_dir,
                    })?
                }
                _ => {
                    return Err(PccElfError::new(
                        "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                        "inconsistent StoreWorldVerifySpec state",
                    ));
                }
            };

            let checker =
                ReleaseChecker::new(pinned_tc, args.timeout_ms, args.olean_dir.clone());
            let evidence = checker.certify(obligation)?;
            let release_receipt = ReleaseReceipt::from_evidence(&evidence);

            let pins = evidence.base_olean_pins().clone();
            let ind_report = StoreWorldIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: evidence.nanoda_ms(),
                nanoda_declarations_checked: evidence.nanoda_declarations_checked(),
                nanoda_stack_size_bytes: evidence.nanoda_stack_size_bytes(),
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: evidence.leanchecker_paranoid_ms(),
                leanchecker_paranoid_sha256: evidence.leanchecker_paranoid_sha256().to_string(),
                leanexport_ms: evidence.leanexport_ms(),
                exported_bytes: evidence.exported_bytes(),
                export_blake3: evidence.export_blake3_hex(),
                export_format_version: evidence.export_format_version().to_string(),
                axioms: evidence.axioms().to_vec(),
                leanexport_sha256: evidence.leanexport_sha256().to_string(),
                nanoda_sha256: evidence.nanoda_sha256().to_string(),
                exported_theorem_roots: evidence.verified_theorems().to_vec(),
            };
            let compiled_olean = evidence.compiled_module_olean().clone();
            let release_trust_model = release_receipt.trust_model().to_string();
            let release_receipt_b3 = release_receipt.receipt_blake3().to_string();
            (
                release_trust_model,
                evidence.stmt_blake3().to_string(),
                evidence.lean_ms(),
                evidence.axioms().to_vec(),
                pins.clone(),
                Some(pins),
                Some(ind_report),
                None,
                Some(release_receipt_b3),
                Some(release_receipt),
                Some(compiled_olean),
                true,
            )
        } else {
            // Non-release custody (dev / unpinned flags) -> DevDiagnostic ONLY!
            let (lean_src, stmt_blake3, binding_theorems) =
                match (builtin_program_opt, parsed_opt.as_ref()) {
                    (Some(program), None) => {
                        let caller_bytes = &linked_image_bytes[..witness.caller_len];
                        let src = render_store_world_pcc_lean_module(
                            program,
                            caller_bytes,
                            linked_image_bytes,
                            &verified_callees,
                        )?;
                        let sb3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, src.as_bytes());
                        (src, sb3, Vec::new())
                    }
                    (None, Some(parsed)) => {
                        let raw_linked_hash =
                            blake3::hash(linked_image_bytes).to_hex().to_string();
                        let raw_linked_hash_hex = Blake3Hex::parse(&raw_linked_hash)
                            .map_err(|e| PccElfError::new(e.code, e.message))?;
                        let caller_bytes = &linked_image_bytes[..witness.caller_len];
                        render_store_world_ssa_pcc_lean_and_canonical_stmt(
                            parsed,
                            caller_bytes,
                            linked_image_bytes,
                            &verified_callees,
                            &direct_sw_bindings,
                            sw_store.as_ref(),
                            register_canon_ids
                                .as_ref()
                                .map(|ids| (ids, &raw_linked_hash_hex)),
                        )?
                    }
                    _ => {
                        return Err(PccElfError::new(
                            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                            "inconsistent StoreWorldVerifySpec state",
                        ));
                    }
                };
            let sandbox = StoreWorldSandbox::create(&sandbox_tag)?;
            let (verified_base_oleans, base_oleans_authenticated) =
                ensure_store_world_oleans(EnsureStoreWorldOleansParams {
                    source_snapshot: &source_snapshot,
                    lean_bin: &verified_toolchain.lean_bin,
                    lean_binary_sha256: &verified_toolchain.lean_binary_sha256,
                    semantics_blake3: &semantics_blake3,
                    explicit_olean_dir: args.olean_dir.as_deref(),
                    is_registering: args.register_store.is_some(),
                    sandbox: &sandbox,
                    trust: &args.trust,
                })?;
            let base_olean_pins: BTreeMap<String, String> = verified_base_oleans
                .iter()
                .map(|(m, v)| (m.clone(), v.blake3().to_string()))
                .collect();
            let authenticated_base_olean_pins = compute_authenticated_base_olean_pins(
                &base_olean_pins,
                base_oleans_authenticated,
                semantics_pinned,
                callee_store_pinned,
                &args.trust,
                &verified_toolchain.lean_binary_sha256,
            );
            stage_admitted_store_world_base_oleans_from_verified(
                &verified_base_oleans,
                &sandbox.staged_base,
            )?;
            stage_admitted_sw_callee_oleans(&admitted_sw_oleans, &sandbox.staged_callees)?;

            let mod_name: String = register_canon_ids
                .as_ref()
                .map(|ids| ids.lean_module().to_string())
                .unwrap_or_else(|| "StoreWorldPccVerify".to_string());
            let lean_path = sandbox.src.join(format!("{mod_name}.lean"));
            let mod_olean_path = sandbox.out_olean.join(format!("{mod_name}.olean"));
            fs::write(&lean_path, &lean_src).map_err(|e| {
                PccElfError::new("E_PCC_TEMP_IO", format!("failed writing {mod_name}.lean: {e}"))
            })?;
            set_mode_checked(&lean_path, 0o400)?;

            let olean_paths = build_store_world_lean_paths(
                &sandbox.out_olean,
                &sandbox.staged_base,
                &sandbox.staged_callees,
            );
            let mut lean_cmd = Command::new(&verified_toolchain.lean_bin);
            lean_cmd
                .arg("-R")
                .arg(&sandbox.src)
                .arg("-o")
                .arg(&mod_olean_path)
                .arg(&lean_path);
            apply_scrubbed_lean_env_with_paths(
                &mut lean_cmd,
                &verified_toolchain.lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                &olean_paths,
            );
            let lean_out = run_cmd_timeout(lean_cmd, args.timeout_ms, "lean StoreWorldPccVerify")?;
            set_mode_checked(&lean_path, 0o600)?;

            let combined = if lean_out.stderr.is_empty() {
                lean_out.stdout.clone()
            } else if lean_out.stdout.is_empty() {
                lean_out.stderr.clone()
            } else {
                format!("{}\n{}", lean_out.stdout, lean_out.stderr)
            };
            if !lean_out.success || lean_out.exit_code != Some(0) {
                let err_code = classify_store_world_lean_failure(&combined);
                return Err(PccElfError::new(
                    err_code,
                    format!(
                        "Lean 4.35 rejected consumer-owned StoreWorld proof for `{program_label}` (exit {:?})",
                        lean_out.exit_code
                    ),
                )
                .with_lean_details(lean_out.elapsed_ms, Vec::new(), Some(combined)));
            }

            let mut required_theorems_owned: Vec<String> =
                if let Some(ref canon_ids) = register_canon_ids {
                    let ns = canon_ids.lean_module();
                    vec![
                        format!("{ns}.sw_store_world_pcc_sound"),
                        format!("{ns}.sw_inclusive_resource_sound"),
                        format!("{ns}.sw_entry_pre_nonvacuous"),
                        canon_ids.lean_frame_theorem().to_string(),
                        canon_ids.lean_resource_theorem().to_string(),
                        canon_ids.lean_contract_theorem().to_string(),
                    ]
                } else {
                    vec![
                        "sw_store_world_pcc_sound".to_string(),
                        "sw_inclusive_resource_sound".to_string(),
                        "sw_entry_pre_nonvacuous".to_string(),
                    ]
                };
            required_theorems_owned.extend(binding_theorems);
            let required_theorems: Vec<&str> =
                required_theorems_owned.iter().map(String::as_str).collect();

            let mut axiom_set: BTreeSet<String> = BTreeSet::new();
            for thm in &required_theorems {
                for ax in parse_and_validate_pure_kernel_axioms(&lean_out.stdout, thm)? {
                    axiom_set.insert(ax);
                }
            }
            let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
                .iter()
                .filter(|a| axiom_set.contains(**a))
                .map(|a| (*a).to_string())
                .collect();

            let ind_report =
                run_independent_dual_kernel_recheck(&IndependentKernelRecheckParams {
                    lean_bin: &verified_toolchain.lean_bin,
                    olean_paths: &olean_paths,
                    mod_name: &mod_name,
                    required_theorems: &required_theorems,
                    sandbox: &sandbox,
                    timeout_ms: args.timeout_ms,
                    trust: &args.trust,
                    paranoid_mode: ParanoidCheckMode::FullFresh,
                })?;
            let raw_trust = compute_store_world_trust_model_for_mode(
                StoreWorldIndependentKernelMode::FullParanoid,
                semantics_pinned,
                base_oleans_authenticated,
                callee_store_pinned,
                &args.trust,
                &verified_toolchain.lean_binary_sha256,
            );
            let honest_trust = if raw_trust == RELEASE_TRUST_MODEL {
                "unpinned-dev".to_string()
            } else {
                raw_trust
            };
            let diag = DevDiagnostic::new(
                honest_trust,
                "non-release custody run",
                "store_world",
                verified_toolchain.lean_binary_sha256.clone(),
            );
            (
                diag.trust_model,
                stmt_blake3,
                lean_out.elapsed_ms,
                axioms,
                base_olean_pins,
                authenticated_base_olean_pins,
                Some(ind_report),
                None,
                None,
                None,
                None,
                false,
            )
        }
    } else {
        // Non-release diagnostic / single-kernel / `--certified-base-cache` path:
        let (lean_src, stmt_blake3, binding_theorems) =
            match (builtin_program_opt, parsed_opt.as_ref()) {
                (Some(program), None) => {
                    let caller_bytes = &linked_image_bytes[..witness.caller_len];
                    let src = render_store_world_pcc_lean_module(
                        program,
                        caller_bytes,
                        linked_image_bytes,
                        &verified_callees,
                    )?;
                    let sb3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, src.as_bytes());
                    (src, sb3, Vec::new())
                }
                (None, Some(parsed)) => {
                    let raw_linked_hash = blake3::hash(linked_image_bytes).to_hex().to_string();
                    let raw_linked_hash_hex = Blake3Hex::parse(&raw_linked_hash)
                        .map_err(|e| PccElfError::new(e.code, e.message))?;
                    let caller_bytes = &linked_image_bytes[..witness.caller_len];
                    render_store_world_ssa_pcc_lean_and_canonical_stmt(
                        parsed,
                        caller_bytes,
                        linked_image_bytes,
                        &verified_callees,
                        &direct_sw_bindings,
                        sw_store.as_ref(),
                        register_canon_ids
                            .as_ref()
                            .map(|ids| (ids, &raw_linked_hash_hex)),
                    )?
                }
                _ => {
                    return Err(PccElfError::new(
                        "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                        "inconsistent StoreWorldVerifySpec state",
                    ));
                }
            };

        let auth_base_cache: Option<AuthenticatedStoreWorldBaseCache> =
            if let Some(ref cache_dir) = args.certified_base_cache {
                let ind_tools = resolve_and_verify_independent_kernel_tools(
                    &verified_toolchain.lean_bin,
                    &args.trust,
                )?;
                Some(authenticate_store_world_base_cache(
                    &AuthenticateBaseCacheParams {
                        cache_dir,
                        expected_semantics_blake3: &semantics_blake3,
                        toolchain: &verified_toolchain,
                        ind_tools: &ind_tools,
                        trust: &args.trust,
                    },
                )?)
            } else {
                None
            };
        let sandbox = StoreWorldSandbox::create(&sandbox_tag)?;
        let (verified_base_oleans, base_oleans_authenticated) = match auth_base_cache.as_ref() {
            Some(auth) => (auth.verified_oleans().clone(), true),
            None => ensure_store_world_oleans(EnsureStoreWorldOleansParams {
                source_snapshot: &source_snapshot,
                lean_bin: &verified_toolchain.lean_bin,
                lean_binary_sha256: &verified_toolchain.lean_binary_sha256,
                semantics_blake3: &semantics_blake3,
                explicit_olean_dir: args.olean_dir.as_deref(),
                is_registering: args.register_store.is_some(),
                sandbox: &sandbox,
                trust: &args.trust,
            })?,
        };
        let base_olean_pins: BTreeMap<String, String> = verified_base_oleans
            .iter()
            .map(|(m, v)| (m.clone(), v.blake3().to_string()))
            .collect();
        let authenticated_base_olean_pins = compute_authenticated_base_olean_pins(
            &base_olean_pins,
            base_oleans_authenticated,
            semantics_pinned,
            callee_store_pinned,
            &args.trust,
            &verified_toolchain.lean_binary_sha256,
        );
        stage_admitted_store_world_base_oleans_from_verified(
            &verified_base_oleans,
            &sandbox.staged_base,
        )?;
        stage_admitted_sw_callee_oleans(&admitted_sw_oleans, &sandbox.staged_callees)?;

        let mod_name: String = register_canon_ids
            .as_ref()
            .map(|ids| ids.lean_module().to_string())
            .unwrap_or_else(|| "StoreWorldPccVerify".to_string());
        let lean_path = sandbox.src.join(format!("{mod_name}.lean"));
        let mod_olean_path = sandbox.out_olean.join(format!("{mod_name}.olean"));
        fs::write(&lean_path, &lean_src).map_err(|e| {
            PccElfError::new("E_PCC_TEMP_IO", format!("failed writing {mod_name}.lean: {e}"))
        })?;
        set_mode_checked(&lean_path, 0o400)?;

        let olean_paths = build_store_world_lean_paths(
            &sandbox.out_olean,
            &sandbox.staged_base,
            &sandbox.staged_callees,
        );
        let mut lean_cmd = Command::new(&verified_toolchain.lean_bin);
        lean_cmd
            .arg("-R")
            .arg(&sandbox.src)
            .arg("-o")
            .arg(&mod_olean_path)
            .arg(&lean_path);
        apply_scrubbed_lean_env_with_paths(
            &mut lean_cmd,
            &verified_toolchain.lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &olean_paths,
        );
        let lean_out = run_cmd_timeout(lean_cmd, args.timeout_ms, "lean StoreWorldPccVerify")?;
        set_mode_checked(&lean_path, 0o600)?;

        let combined = if lean_out.stderr.is_empty() {
            lean_out.stdout.clone()
        } else if lean_out.stdout.is_empty() {
            lean_out.stderr.clone()
        } else {
            format!("{}\n{}", lean_out.stdout, lean_out.stderr)
        };
        if !lean_out.success || lean_out.exit_code != Some(0) {
            let err_code = classify_store_world_lean_failure(&combined);
            return Err(PccElfError::new(
                err_code,
                format!(
                    "Lean 4.35 rejected consumer-owned StoreWorld proof for `{program_label}` (exit {:?})",
                    lean_out.exit_code
                ),
            )
            .with_lean_details(lean_out.elapsed_ms, Vec::new(), Some(combined)));
        }

        let mut required_theorems_owned: Vec<String> =
            if let Some(ref canon_ids) = register_canon_ids {
                let ns = canon_ids.lean_module();
                vec![
                    format!("{ns}.sw_store_world_pcc_sound"),
                    format!("{ns}.sw_inclusive_resource_sound"),
                    format!("{ns}.sw_entry_pre_nonvacuous"),
                    canon_ids.lean_frame_theorem().to_string(),
                    canon_ids.lean_resource_theorem().to_string(),
                    canon_ids.lean_contract_theorem().to_string(),
                ]
            } else {
                vec![
                    "sw_store_world_pcc_sound".to_string(),
                    "sw_inclusive_resource_sound".to_string(),
                    "sw_entry_pre_nonvacuous".to_string(),
                ]
            };
        required_theorems_owned.extend(binding_theorems);
        let required_theorems: Vec<&str> =
            required_theorems_owned.iter().map(String::as_str).collect();

        let mut axiom_set: BTreeSet<String> = BTreeSet::new();
        for thm in &required_theorems {
            for ax in parse_and_validate_pure_kernel_axioms(&lean_out.stdout, thm)? {
                axiom_set.insert(ax);
            }
        }
        let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
            .iter()
            .filter(|a| axiom_set.contains(**a))
            .map(|a| (*a).to_string())
            .collect();

        let independent_kernel_recheck = if args.independent_kernel {
            let paranoid_mode = match auth_base_cache.as_ref() {
                Some(auth) => ParanoidCheckMode::CertifiedBaseCache(auth),
                None => ParanoidCheckMode::FullFresh,
            };
            Some(run_independent_dual_kernel_recheck(
                &IndependentKernelRecheckParams {
                    lean_bin: &verified_toolchain.lean_bin,
                    olean_paths: &olean_paths,
                    mod_name: &mod_name,
                    required_theorems: &required_theorems,
                    sandbox: &sandbox,
                    timeout_ms: args.timeout_ms,
                    trust: &args.trust,
                    paranoid_mode,
                },
            )?)
        } else {
            None
        };
        let ind_mode = if independent_kernel_recheck.is_none() {
            StoreWorldIndependentKernelMode::None
        } else if auth_base_cache.is_some() {
            StoreWorldIndependentKernelMode::PinnedParanoidBase
        } else {
            StoreWorldIndependentKernelMode::FullParanoid
        };
        let raw_trust = compute_store_world_trust_model_for_mode(
            ind_mode,
            semantics_pinned,
            base_oleans_authenticated,
            callee_store_pinned,
            &args.trust,
            &verified_toolchain.lean_binary_sha256,
        );
        let honest_trust = if raw_trust == RELEASE_TRUST_MODEL {
            "unpinned-dev".to_string()
        } else {
            raw_trust
        };
        let diag = DevDiagnostic::new(
            honest_trust,
            "non-release custody, single-kernel, or certified-base-cache run",
            "store_world",
            verified_toolchain.lean_binary_sha256.clone(),
        );
        let base_cert_b3 = auth_base_cache
            .as_ref()
            .map(|a| a.cert_blake3().to_string());
        (
            diag.trust_model,
            stmt_blake3,
            lean_out.elapsed_ms,
            axioms,
            base_olean_pins,
            authenticated_base_olean_pins,
            independent_kernel_recheck,
            base_cert_b3,
            None,
            None,
            None,
            false,
        )
    };

    // ALL release-eligible disk publications (`--register-store` AND `--write-builtin-manifest`)
    // execute STRICTLY AFTER `ReleaseChecker::certify` has succeeded and minted `ReleaseEvidence`!
    let registered_receipt = if let Some(ref reg_store_path) = args.register_store {
        if !release_certified
            || release_receipt_blake3.is_none()
            || release_receipt.is_none()
            || trust_model != RELEASE_TRUST_MODEL
            || verified_toolchain.lean_binary_sha256 != PINNED_LEAN_435_BINARY_SHA256
            || semantics_blake3 != PINNED_STORE_WORLD_SEMANTICS_BLAKE3
        {
            return Err(PccElfError::new(
                "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
                format!(
                    "--register-store requires live ReleaseChecker::certify evidence (got trust_model=`{trust_model}`)"
                ),
            ));
        }
        let Some(ref ind) = independent_kernel_recheck else {
            return Err(PccElfError::new(
                "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
                "--register-store requires independent dual-kernel recheck report",
            ));
        };
        let verified_olean = compiled_release_olean.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
                "--register-store requires compiled VerifiedOleanBytes minted by ReleaseChecker::certify",
            )
        })?;
        let canon_ids = register_canon_ids.as_ref().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_SW_CALLEE_BINDING_MISMATCH",
                "missing consumer-derived CanonicalStoreWorldCalleeIds for --register-store",
            )
        })?;
        let parsed = parsed_opt.as_ref().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGISTER_REQUIRES_SSA",
                "missing parsed StoreWorldSsaProgram for --register-store",
            )
        })?;
        let olean_b3 = verified_olean.blake3().to_string();
        let callee_target_offsets: Vec<(usize, usize)> = verified_callees
            .iter()
            .map(|c| (c.callee_idx, c.target_offset))
            .collect();
        let body_subranges = compute_store_world_body_subranges(
            witness.caller_len,
            linked_image_bytes.len(),
            &verified_callees,
        )?;
        let prior_pin = required_dest_prior_pin.as_ref().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_DEST_STORE_PIN_REQUIRED",
                "missing preflight StoreWorldPriorPin for --register-store",
            )
        })?;
        let (rec, contract_digest, store_index_blake3) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: reg_store_path,
                program: &program_label,
                canon_ids,
                verified_olean: &verified_olean,
                parsed,
                linked_image_bytes,
                callee_target_offsets,
                body_subranges,
                stmt_blake3: &stmt_blake3,
                semantics_blake3: &semantics_blake3,
                trust_model: &trust_model,
                export_blake3: &ind.export_blake3,
                prior_pin,
            })?;
        Some(RegisteredStoreWorldCalleeReceipt {
            lean_module: canon_ids.lean_module().to_string(),
            olean_blake3: olean_b3,
            contract_digest,
            ssa_blake3: rec.ssa_blake3.as_str().to_string(),
            raw_text_blake3: rec.raw_text_blake3.as_str().to_string(),
            store_index_blake3,
        })
    } else {
        None
    };

    let linked_text_blake3 = hash_pcc_text_bytes(linked_image_bytes);
    let raw_linked_text_blake3 = blake3::hash(linked_image_bytes).to_hex().to_string();

    let builtin_manifest_blake3 = if let (Some(ref manifest_path), Some(ref expected_pin)) = (
        &args.write_builtin_manifest,
        &expected_builtin_manifest_pin,
    ) {
        let resolved_manifest_path = reject_aliased_builtin_manifest_args(manifest_path, args)?;
        let body_subranges = compute_store_world_body_subranges(
            witness.caller_len,
            linked_image_bytes.len(),
            &verified_callees,
        )?;
        let strict_ind_ok = release_certified
            && release_receipt_blake3.is_some()
            && release_receipt.is_some()
            && trust_model == RELEASE_TRUST_MODEL;
        let export_blake3 = if strict_ind_ok {
            independent_kernel_recheck
                .as_ref()
                .map(|ind| ind.export_blake3.clone())
        } else {
            None
        };
        let committed_b3 = publish_builtin_store_world_manifest(
            &resolved_manifest_path,
            expected_pin,
            PinnedBuiltinStoreWorldEntry {
                program: program_label.clone(),
                fn_name: default_symbol.clone(),
                code_blake3: linked_text_blake3.clone(),
                raw_text_blake3: raw_linked_text_blake3.clone(),
                body_subranges,
                static_stack_bound_bytes: witness.static_stack_bound_bytes,
                stmt_blake3: stmt_blake3.clone(),
                semantics_blake3: semantics_blake3.clone(),
                independent_kernel_verified: strict_ind_ok,
                export_blake3,
            },
        )?;
        Some(committed_b3)
    } else {
        None
    };
    let transitive_isa_required = compute_store_world_transitive_isa_required(
        &verified_callees,
        parsed_opt.as_ref(),
        sw_store.as_ref(),
    );

    let verified_call_sites = match &args.spec {
        StoreWorldVerifySpec::Builtin(program) => {
            collect_verified_store_world_builtin_call_sites(*program, &verified_callees)?
        }
        StoreWorldVerifySpec::SsaFile(_) => {
            let parsed = parsed_opt.as_ref().ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                    "missing parsed StoreWorldSsaProgram for call_sites emission",
                )
            })?;
            collect_verified_store_world_ssa_call_sites(parsed.body(), &verified_callees)?
        }
    };

    Ok((
        VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model,
            program: program_label,
            fn_name: default_symbol,
            ssa_blake3,
            stmt_blake3,
            semantics_blake3,
            elf_blake3: verified_slice.elf_blake3,
            extraction_mode: Some(verified_slice.extraction_mode),
            caller_len: witness.caller_len,
            linked_text_len: linked_image_bytes.len(),
            frame_bytes: witness.frame_bytes,
            static_stack_bound_bytes: witness.static_stack_bound_bytes,
            linked_text_blake3,
            raw_linked_text_blake3,
            verified_linked_text_hex: bytes_to_hex(linked_image_bytes),
            vaddr_start,
            vaddr_end: vaddr_start.saturating_add(linked_image_bytes.len() as u64),
            callees: verified_callees,
            call_sites: verified_call_sites,
            transitive_isa_required,
            lean_binary_sha256: verified_toolchain.lean_binary_sha256,
            lean_ms,
            axioms,
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins,
            authenticated_base_olean_pins,
            independent_kernel_recheck,
            builtin_manifest_blake3,
            base_cert_blake3,
            release_receipt_blake3,
            release_receipt,
        },
        registered_receipt,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn witness_rejects_smuggled_lean_tactic_fail_closed() {
        let evil = serde_json::json!({
            "schema": STORE_WORLD_WITNESS_SCHEMA,
            "program": "wire_echo_be",
            "fn_name": "wire_echo_be",
            "caller_len": 366,
            "linked_text_len": 366,
            "frame_bytes": 96,
            "static_stack_bound_bytes": 104,
            "callees": [],
            "lean_proof_tactic": "sorry"
        })
        .to_string();
        let err = parse_store_world_witness_data_only(&evil)
            .expect_err("smuggled tactic MUST be rejected fail-closed");
        assert_eq!(err.code, "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN");
    }

    #[test]
    fn witness_rejects_forged_frame_bytes_fail_closed() {
        let forged = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "kv_wire_tx".to_string(),
            fn_name: "kv_wire_tx".to_string(),
            caller_len: 2846,
            linked_text_len: 3030,
            frame_bytes: 336, // forged! must be 352
            static_stack_bound_bytes: 368,
            callees: Vec::new(),
            ssa_blake3: None,
        };
        let err = validate_store_world_witness(StoreWorldProgram::KvWireTx, &forged, 3030)
            .expect_err("forged frame_bytes MUST be rejected");
        assert_eq!(err.code, "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH");
    }

    #[test]
    fn rendered_lean_module_binds_validate_and_check_safe_sound() {
        let src = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &[0x53, 0xc3],
            &[0x53, 0xc3],
            &[],
        )
        .expect("render");
        assert!(src.contains("validateStoreWorldLinked_sound"));
        assert!(src.contains("checkStoreWorldSafe_sound"));
        assert!(src.contains("theorem sw_store_world_pcc_sound\n  (ymmInit : YmmReg → Ymm)"));
        assert!(src.contains("∀ (havoc : Nat → CallerSavedHavoc)"));
        assert!(src.contains("ExecStoreWorldLinked swLinkedImageChunks.flatten (swLinkedCallees ymmInit zmmHiInit kInit) havoc steps"));
        assert!(src.contains("#print axioms sw_store_world_pcc_sound"));
        assert!(src.contains("0x53, 0xc3"));

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg.find_by_name("fnv1a_hash_u8").expect("fnv");
        let beq = reg.find_by_name("bytes_eq_avx512").expect("beq");
        let kv_callees = vec![
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: fnv.canonical_name.clone(),
                builtin_kind: Some(BuiltinCalleeKind::Fnv1aHashU8),
                ssa_blake3: fnv.ssa_blake3.clone(),
                raw_text_blake3: fnv.raw_text_blake3.clone(),
                text_blake3: fnv.text_blake3.clone(),
                target_offset: 2848,
                byte_len: fnv.text_bytes.len(),
                arity: fnv.arity,
                static_stack_bytes: fnv.static_stack_bytes,
                isa_required: vec![],
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: fnv.text_bytes.len() as u64,
                }],
            },
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 1,
                name: beq.canonical_name.clone(),
                builtin_kind: Some(BuiltinCalleeKind::BytesEqAvx512),
                ssa_blake3: beq.ssa_blake3.clone(),
                raw_text_blake3: beq.raw_text_blake3.clone(),
                text_blake3: beq.text_blake3.clone(),
                target_offset: 2896,
                byte_len: beq.text_bytes.len(),
                arity: beq.arity,
                static_stack_bytes: beq.static_stack_bytes,
                isa_required: vec!["avx512bw".to_string(), "avx512f".to_string()],
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: beq.text_bytes.len() as u64,
                }],
            },
        ];
        let kv_src = render_store_world_pcc_lean_module(
            StoreWorldProgram::KvWireTx,
            &[0x53, 0xc3],
            &[0x53, 0xc3],
            &kv_callees,
        )
        .expect("render kv_wire_tx");
        assert!(kv_src.contains("execBytesEqCalleeWithVec ymmInit zmmHiInit kInit"));
        assert!(kv_src.contains("bytes_eq_avx512_callee_sound_any_vec"));
        assert!(!kv_src.contains("execBytesEqCallee,"));
        assert!(!kv_src.contains("bytes_eq_avx512_callee_sound ("));
    }

    #[test]
    fn pinned_store_world_semantics_blake3_matches_head_and_rejects_mismatch_fail_closed() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let computed = compute_store_world_semantics_blake3(&proof_dir)
            .expect("compute store-world semantics closure");
        assert_eq!(
            computed, PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            "PINNED_STORE_WORLD_SEMANTICS_BLAKE3 must match HEAD verification/gpu-lower/proofs/"
        );

        let strict = LeanTrustOptions::default();
        assert!(verify_store_world_semantics_pin(&computed, &strict).expect("pinned passes"));

        let fake_sem = blake3::hash(b"tampered-store-world-lean-semantics")
            .to_hex()
            .to_string();
        let err = verify_store_world_semantics_pin(&fake_sem, &strict)
            .expect_err("must reject unpinned/mismatched semantics closure");
        assert_eq!(err.code, "E_PCC_SEMANTICS_PIN_MISMATCH");

        let dev_opt = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        let pinned = verify_store_world_semantics_pin(&fake_sem, &dev_opt)
            .expect("explicit --allow-unpinned-semantics opts into dev mode");
        assert!(!pinned);
        assert_eq!(
            compute_store_world_trust_model(true, pinned, &dev_opt, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
    }

    #[test]
    fn store_world_trust_model_is_honest_and_unified_with_linked() {
        let strict = LeanTrustOptions::default();
        let dev_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        let dev_lean = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_store_world_trust_model(false, true, &strict, PINNED_LEAN_435_BINARY_SHA256),
            "lean4.35-only"
        );
        assert!(
            !compute_store_world_trust_model(false, true, &strict, PINNED_LEAN_435_BINARY_SHA256)
                .contains("nanoda"),
            "lean4.35-only trust_model MUST NEVER claim nanoda!"
        );
        assert_eq!(
            compute_store_world_trust_model(true, true, &strict, PINNED_LEAN_435_BINARY_SHA256),
            RELEASE_TRUST_MODEL
        );
        assert_eq!(
            compute_store_world_trust_model(true, false, &dev_sem, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
        assert_eq!(
            compute_store_world_trust_model(true, true, &dev_sem, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
        assert_eq!(
            compute_store_world_trust_model(true, true, &dev_lean, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
    }

    #[test]
    fn store_world_custom_expected_lean_sha256_downgrades_trust_model_to_unpinned_dev() {
        let custom_sha = "cd".repeat(32);
        assert_ne!(custom_sha, PINNED_LEAN_435_BINARY_SHA256);

        let custom_trust = LeanTrustOptions {
            expected_lean_sha256: Some(custom_sha.clone()),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_store_world_trust_model(true, true, &custom_trust, &custom_sha),
            "unpinned-dev"
        );
        assert_eq!(
            compute_store_world_trust_model(false, true, &custom_trust, &custom_sha),
            "unpinned-dev"
        );
        assert_eq!(
            compute_store_world_trust_model(true, true, &LeanTrustOptions::default(), &custom_sha),
            "unpinned-dev"
        );

        let explicit_release = LeanTrustOptions {
            expected_lean_sha256: Some(PINNED_LEAN_435_BINARY_SHA256.to_string()),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_store_world_trust_model(
                true,
                true,
                &explicit_release,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert_eq!(
            compute_store_world_trust_model(
                true,
                true,
                &LeanTrustOptions::default(),
                PINNED_LEAN_435_BINARY_SHA256
            ),
            RELEASE_TRUST_MODEL
        );
    }

    #[test]
    fn store_world_base_olean_cache_rejects_bare_tampered_stale_symlink_and_unpinned_oleans() {
        let sandbox = StoreWorldSandbox::create("base_olean_manifest_test").expect("sandbox");
        let olean_dir = sandbox.cwd.join("oleans");
        fs::create_dir_all(&olean_dir).expect("mkdir oleans");
        let canon_olean_dir = fs::canonicalize(&olean_dir).expect("canonicalize oleans");
        let proof_dir = sandbox.cwd.join("proofs");
        fs::create_dir_all(&proof_dir).expect("mkdir proofs");

        for &m in STORE_WORLD_LEAN_MODULES {
            fs::write(proof_dir.join(format!("{m}.lean")), format!("-- {m} v1\n"))
                .expect("write lean src");
        }
        let (sem_v1, snap_v1) =
            read_and_hash_store_world_semantics_snapshot(&proof_dir).expect("sem v1");
        let lean_sha = blake3::hash(b"lean-4.35-binary-digest").to_hex().to_string();

        let diag_warm_trust = LeanTrustOptions {
            allow_unpinned_base_cache: true,
            ..LeanTrustOptions::default()
        };

        // 1a. Warm unpinned `--olean-dir` rejected PRE-ELABORATION by default (R11 P1 #3)!
        fs::write(olean_dir.join("NobleMemSem.olean"), b"BARE_FORGED_OLEAN")
            .expect("write bare olean");
        let err_unpinned_default = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &LeanTrustOptions::default(),
        })
        .expect_err("must reject unpinned warm --olean-dir pre-elaboration by default");
        assert_eq!(err_unpinned_default.code, "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN");

        // 1b. Bare `.olean` without `base-oleans-manifest.json` under diagnostic opt-in -> E_PCC_OLEAN_CACHE_TAMPERED!
        let err_bare = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &diag_warm_trust,
        })
        .expect_err("must reject bare unmanifested .olean");
        assert_eq!(err_bare.code, "E_PCC_OLEAN_CACHE_TAMPERED");

        // 2. Populate valid manifested `.olean` set:
        //    - Default strict mode still refuses unpinned warm --olean-dir pre-elaboration!
        //    - Explicit `--allow-unpinned-base-cache` allows diagnostic hit with `base_oleans_authenticated = false`.
        let mut modules = BTreeMap::new();
        for &m in STORE_WORLD_LEAN_MODULES {
            let payload = format!("VALID_SW_OLEAN_{m}_V1");
            let p = olean_dir.join(format!("{m}.olean"));
            fs::write(&p, payload.as_bytes()).expect("write olean");
            modules.insert(
                m.to_string(),
                blake3::hash(payload.as_bytes()).to_hex().to_string(),
            );
        }
        let manifest_blake3 =
            compute_store_world_base_oleans_manifest_blake3(&sem_v1, &lean_sha, &modules);
        let manifest = StoreWorldBaseOleansManifest {
            schema: STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA.to_string(),
            semantics_blake3: sem_v1.clone(),
            lean_binary_sha256: lean_sha.clone(),
            modules: modules.clone(),
            manifest_blake3,
        };
        fs::write(
            olean_dir.join(STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME),
            serde_json::to_string_pretty(&manifest).unwrap(),
        )
        .expect("write manifest");

        let err_warm_strict = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &LeanTrustOptions::default(),
        })
        .expect_err("unpinned warm --olean-dir MUST fail closed pre-elaboration without --allow-unpinned-base-cache");
        assert_eq!(err_warm_strict.code, "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN");

        let (hit_oleans, hit_authenticated) = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &diag_warm_trust,
        })
        .expect("authentic manifested olean cache hits under --allow-unpinned-base-cache");
        assert!(
            !hit_authenticated,
            "warm unpinned cache under --allow-unpinned-base-cache MUST report base_oleans_authenticated=false"
        );
        let _ = &canon_olean_dir;
        assert_eq!(hit_oleans.len(), STORE_WORLD_LEAN_MODULES.len());
        for &m in STORE_WORLD_LEAN_MODULES {
            assert_eq!(
                hit_oleans.get(m).expect("verified olean").blake3(),
                modules.get(m).expect("module hash")
            );
        }

        // 3. Mutate ONE `.lean` source file -> stale cache rejected fail-closed!
        fs::write(
            proof_dir.join("X86_64StoreWorldSem.lean"),
            "-- X86_64StoreWorldSem MUTATED v2\n",
        )
        .expect("mutate lean src");
        let (sem_v2, snap_v2) =
            read_and_hash_store_world_semantics_snapshot(&proof_dir).expect("sem v2");
        assert_ne!(sem_v1, sem_v2);
        let err_stale = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v2,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v2,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &diag_warm_trust,
        })
        .expect_err("must reject stale warm --olean-dir after .lean source mutation");
        assert_eq!(err_stale.code, "E_PCC_OLEAN_CACHE_TAMPERED");

        // 4. Enforce `require_pinned_oleans` and `expected_olean_blake3` fail-closed!
        let req_pins_trust = LeanTrustOptions {
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        let err_unauth = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &req_pins_trust,
        })
        .expect_err("require_pinned_oleans without table must reject");
        assert_eq!(err_unauth.code, "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED");

        let mut wrong_pins = modules.clone();
        wrong_pins.insert(
            "X86_64StoreWorldSem".to_string(),
            blake3::hash(b"wrong-sw-pin").to_hex().to_string(),
        );
        let wrong_pins_trust = LeanTrustOptions {
            expected_olean_blake3: wrong_pins,
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        let err_pin_mismatch = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &wrong_pins_trust,
        })
        .expect_err("mismatched expected_olean_blake3 must reject");
        assert_eq!(err_pin_mismatch.code, "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED");

        let exact_pins_trust = LeanTrustOptions {
            expected_olean_blake3: modules,
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        let (_pinned_hit, pinned_auth) = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &exact_pins_trust,
        })
        .expect("exact pinned oleans pass");
        assert!(pinned_auth, "externally pinned warm cache MUST report base_oleans_authenticated=true");

        // 5. Symlinked `.olean` rejected fail-closed!
        #[cfg(unix)]
        {
            let sw_olean = olean_dir.join("X86_64StoreWorldSem.olean");
            let alt_file = sandbox.cwd.join("alt_sw.olean");
            fs::copy(&sw_olean, &alt_file).expect("copy alt");
            fs::remove_file(&sw_olean).expect("rm orig");
            std::os::unix::fs::symlink(&alt_file, &sw_olean).expect("symlink");
            let err_sym = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
                source_snapshot: &snap_v1,
                lean_bin: Path::new("/nonexistent/lean"),
                lean_binary_sha256: &lean_sha,
                semantics_blake3: &sem_v1,
                explicit_olean_dir: Some(&olean_dir),
                is_registering: false,
                sandbox: &sandbox,
                trust: &diag_warm_trust,
            })
            .expect_err("symlinked olean must reject");
            assert_eq!(err_sym.code, "E_PCC_OLEAN_CACHE_TAMPERED");
            fs::remove_file(&sw_olean).expect("rm symlink");
            fs::copy(&alt_file, &sw_olean).expect("restore orig");
        }

        // 6. Tamper 1 byte of cached `.olean` -> E_PCC_OLEAN_CACHE_TAMPERED!
        fs::write(
            olean_dir.join("X86_64StoreWorldSem.olean"),
            b"TAMPERED_SW_OLEAN_BYTES",
        )
        .expect("tamper olean");
        let err_tamper = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &diag_warm_trust,
        })
        .expect_err("must reject tampered olean bytes");
        assert_eq!(err_tamper.code, "E_PCC_OLEAN_CACHE_TAMPERED");
    }

    #[test]
    fn store_world_staged_base_excludes_rogue_oleans_and_lean_path_is_fresh_first() {
        let sandbox = StoreWorldSandbox::create("staged_base_test").expect("sandbox");
        let olean_dir = sandbox.cwd.join("raw_sw_oleans");
        let proof_dir = sandbox.cwd.join("proofs");
        fs::create_dir_all(&olean_dir).expect("mkdir raw_sw_oleans");
        fs::create_dir_all(&proof_dir).expect("mkdir proofs");

        for &m in STORE_WORLD_LEAN_MODULES {
            fs::write(proof_dir.join(format!("{m}.lean")), format!("-- {m} v1\n"))
                .expect("write lean src");
        }
        let (sem_hash, snap) =
            read_and_hash_store_world_semantics_snapshot(&proof_dir).expect("snapshot");
        let lean_sha = PINNED_LEAN_435_BINARY_SHA256.to_string();

        let mut modules = BTreeMap::new();
        for &m in STORE_WORLD_LEAN_MODULES {
            let payload = format!("AUTH_SW_{m}");
            fs::write(olean_dir.join(format!("{m}.olean")), payload.as_bytes())
                .expect("write base olean");
            modules.insert(
                m.to_string(),
                blake3::hash(payload.as_bytes()).to_hex().to_string(),
            );
        }
        let manifest_blake3 =
            compute_store_world_base_oleans_manifest_blake3(&sem_hash, &lean_sha, &modules);
        let manifest = StoreWorldBaseOleansManifest {
            schema: STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA.to_string(),
            semantics_blake3: sem_hash.clone(),
            lean_binary_sha256: lean_sha.clone(),
            modules,
            manifest_blake3,
        };
        fs::write(
            olean_dir.join(STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME),
            serde_json::to_string_pretty(&manifest).unwrap(),
        )
        .expect("write manifest");

        // Plant a rogue `StoreWorldPccVerify.olean` in `--olean-dir`!
        fs::write(
            olean_dir.join("StoreWorldPccVerify.olean"),
            b"ROGUE_FORGED_STORE_WORLD_VERIFY_OLEAN",
        )
        .expect("plant rogue StoreWorldPccVerify.olean");

        stage_admitted_store_world_base_oleans(
            &olean_dir,
            &sem_hash,
            &lean_sha,
            &LeanTrustOptions::default(),
            &sandbox.staged_base,
        )
        .expect("stage admitted store-world base oleans");

        // (a) Only STORE_WORLD_LEAN_MODULES are staged; rogue `StoreWorldPccVerify.olean` is NEVER staged!
        for &m in STORE_WORLD_LEAN_MODULES {
            assert!(
                sandbox.staged_base.join(format!("{m}.olean")).is_file(),
                "admitted base module `{m}.olean` must be staged"
            );
        }
        assert!(
            !sandbox
                .staged_base
                .join("StoreWorldPccVerify.olean")
                .exists(),
            "rogue StoreWorldPccVerify.olean in --olean-dir MUST NEVER enter staged_base"
        );
        #[cfg(unix)]
        {
            let dir_mode = fs::metadata(&sandbox.staged_base)
                .expect("staged_base meta")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(dir_mode, 0o500);
            let file_mode = fs::metadata(sandbox.staged_base.join("X86_64StoreWorldSem.olean"))
                .expect("staged file meta")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(file_mode, 0o400);
        }

        // (b) `build_store_world_lean_paths` puts `out_olean` STRICTLY BEFORE `staged_base`
        //     and `staged_callees`, and NEVER includes raw `--olean-dir`.
        let paths = build_store_world_lean_paths(
            &sandbox.out_olean,
            &sandbox.staged_base,
            &sandbox.staged_callees,
        );
        assert_eq!(paths.len(), 3);
        assert_eq!(paths[0], sandbox.out_olean.as_path());
        assert_eq!(paths[1], sandbox.staged_base.as_path());
        assert_eq!(paths[2], sandbox.staged_callees.as_path());
        for p in paths {
            assert_ne!(p, olean_dir.as_path());
        }

        // (c) Zero-TOCTOU cold snapshot keeps pinned in-memory bytes as 0o400/0o500 even after disk mutation!
        fs::write(
            proof_dir.join("X86_64StoreWorldSem.lean"),
            "-- POST-HASH TOCTOU TAMPER\n",
        )
        .expect("mutate proof_dir");
        materialize_readonly_store_world_source_snapshot(&snap, &sandbox.src_snapshot)
            .expect("materialize snapshot");
        assert_eq!(
            fs::read_to_string(sandbox.src_snapshot.join("X86_64StoreWorldSem.lean"))
                .expect("read snap"),
            "-- X86_64StoreWorldSem v1\n"
        );
        #[cfg(unix)]
        {
            let snap_dir_mode = fs::metadata(&sandbox.src_snapshot)
                .expect("src_snapshot meta")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(snap_dir_mode, 0o500);
            let snap_file_mode =
                fs::metadata(sandbox.src_snapshot.join("X86_64StoreWorldSem.lean"))
                    .expect("src_snapshot file meta")
                    .permissions()
                    .mode()
                    & 0o777;
            assert_eq!(snap_file_mode, 0o400);
        }
    }

    #[test]
    fn ssa_mode_renders_consumer_owned_prog_and_rejects_forged_ssa_blake3() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_slice 0 1 256
@pre writable_const 2 16
fn tiny_be(buf.u8 %in_b, %len: i64, buf.u8 %out_b, %u: i64) -> i64 {
  %c0 = const 0
  %c4 = const 4
  %short = i64.ult %len, %c4
  let mut %res = 0
  if %short {
    %res = const 1
  } else {
    %v = buf.load_be.u32 %in_b, %c0
    buf.store_be.u32 %out_b, %c0, %v
    %res = copy %v
  }
  ret %res
}
"#;
        let parsed = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(src, &reg)
            .expect("parse tiny_be");
        let lean = render_store_world_ssa_pcc_lean_module(&parsed, &[0x53, 0xc3], &[0x53, 0xc3], &[])
            .expect("render ssa lean module");
        assert!(lean.contains("def swParsedProg : StoreWorldProg where"));
        assert!(lean.contains("def swParsedEntryPre : StoreWorldEntryPre where"));
        assert!(lean.contains("validateStoreWorldLinked swParsedProg"));
        assert!(lean.contains("checkStoreWorldSafe swParsedProg"));
        assert!(lean.contains("∀ (havoc : Nat → CallerSavedHavoc)"));
        assert!(lean.contains("#print axioms sw_store_world_pcc_sound"));

        let bad_witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "ssa:tiny_be".to_string(),
            fn_name: "tiny_be".to_string(),
            caller_len: 2,
            linked_text_len: 2,
            frame_bytes: parsed.frame_bytes(),
            static_stack_bound_bytes: parsed.static_stack_bound_bytes(),
            callees: Vec::new(),
            ssa_blake3: Some("00".repeat(32)),
        };
        let err = validate_store_world_ssa_witness(&parsed, &bad_witness, 2)
            .expect_err("forged ssa_blake3 in witness must be rejected");
        assert_eq!(err.code, "E_PCC_STORE_WORLD_WITNESS_MISMATCH");

        // Mismatched witness fn_name must reject fail-closed:
        let bad_fn_witness = StoreWorldWitness {
            fn_name: "spoofed_fn".to_string(),
            ssa_blake3: Some(parsed.ssa_blake3().to_string()),
            ..bad_witness.clone()
        };
        let err_fn = validate_store_world_ssa_witness(&parsed, &bad_fn_witness, 2)
            .expect_err("mismatched fn_name in witness must be rejected");
        assert_eq!(err_fn.code, "E_PCC_STORE_WORLD_WITNESS_MISMATCH");

        // Arbitrary trailing pad beyond caller_len when callees is empty must reject fail-closed:
        let padded_witness = StoreWorldWitness {
            linked_text_len: 10,
            ssa_blake3: Some(parsed.ssa_blake3().to_string()),
            ..bad_witness
        };
        let err_pad = validate_store_world_ssa_witness(&parsed, &padded_witness, 10)
            .expect_err("trailing pad beyond caller_len must be rejected");
        assert_eq!(err_pad.code, "E_PCC_STORE_WORLD_WITNESS_MISMATCH");
    }

    #[test]
    fn classify_store_world_lean_failure_distinguishes_all_modes() {
        assert_eq!(
            classify_store_world_lean_failure(
                "StoreWorldPccVerify.lean:42:0: error: type mismatch in sw_validate_linked_closed"
            ),
            "E_PCC_SW_BYTES_MISMATCH"
        );
        assert_eq!(
            classify_store_world_lean_failure(
                "StoreWorldPccVerify.lean:55:0: error: rfl failed in sw_check_safe"
            ),
            "E_PCC_SW_SAFETY_FAILED"
        );
        assert_eq!(
            classify_store_world_lean_failure(
                "StoreWorldPccVerify.lean:77:0: error: decide failed in sw_entry_pre_nonvacuous"
            ),
            "E_PCC_SW_NONVACUITY_FAILED"
        );
        // Astra R7 fix: recursion-depth or missing-module errors MUST NOT misclassify as byte mismatch!
        assert_eq!(
            classify_store_world_lean_failure(
                "StoreWorldPccVerify.lean:42:0: error: maximum recursion depth reached in sw_validate_linked_closed"
            ),
            "E_PCC_STORE_WORLD_VERIFICATION_FAILED"
        );
        assert_eq!(
            classify_store_world_lean_failure(
                "error: unknown module `NoblePccSW_deadbeef` while checking sw_validate_linked_closed"
            ),
            "E_PCC_STORE_WORLD_VERIFICATION_FAILED"
        );
        assert_eq!(
            classify_store_world_lean_failure("unknown lean error"),
            "E_PCC_STORE_WORLD_VERIFICATION_FAILED"
        );
        // R8 P3: mismatch in block 1 + theorem name in block 2 MUST NOT falsely cross-classify!
        assert_eq!(
            classify_store_world_lean_failure(
                "StoreWorldPccVerify.lean:10:0: error: type mismatch in unrelated_helper\n\
                 StoreWorldPccVerify.lean:42:0: error: tactic failed in sw_validate_linked_closed"
            ),
            "E_PCC_STORE_WORLD_VERIFICATION_FAILED"
        );
        assert_eq!(
            classify_store_world_lean_failure(
                "StoreWorldPccVerify.lean:18:0: error: type mismatch in sw_callee_binding_0"
            ),
            "E_PCC_SW_CALLEE_BINDING_MISMATCH"
        );
    }

    #[test]
    fn nssa2c_store_admission_coexistence_tamper_and_register_gates() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let strict = LeanTrustOptions::default();
        let store_path = Path::new("/tmp/dummy_sw_store");

        // 1. `--register-store` strict gate negative controls
        assert_eq!(
            validate_sw_register_store_gate(Some(store_path), false, false, None, &strict)
                .expect_err("register-store without --independent-kernel MUST reject")
                .code,
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL"
        );
        let unpinned_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            validate_sw_register_store_gate(Some(store_path), true, false, None, &unpinned_sem)
                .expect_err("register-store with --allow-unpinned-semantics MUST reject")
                .code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );
        let unpinned_lean = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            validate_sw_register_store_gate(Some(store_path), true, false, None, &unpinned_lean)
                .expect_err("register-store with --allow-unpinned-lean MUST reject")
                .code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );
        let custom_lean = LeanTrustOptions {
            expected_lean_sha256: Some("ef".repeat(32)),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            validate_sw_register_store_gate(Some(store_path), true, false, None, &custom_lean)
                .expect_err("register-store with custom lean sha256 MUST reject")
                .code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );
        validate_sw_register_store_gate(Some(store_path), true, false, Some("absent"), &strict)
            .expect("strict pinned dual-kernel register-store passes gate");

        // 2. Coexistence test (Astra R7 P1 #2): two distinct contracts for IDENTICAL machine bytes
        //    MUST receive distinct module names and coexist cleanly in the same store!
        let src_contract_a = r#"
@pre writable_const 0 16
fn bump_a(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let src_contract_b = r#"
@pre writable_const 0 32
fn bump_b(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let prog_a = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(src_contract_a, &reg)
            .expect("parse A");
        let prog_b = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(src_contract_b, &reg)
            .expect("parse B");
        let shared_bytes = vec![0x53u8, 0x90, 0x90, 0x5b, 0xc3];
        let raw_b3 = blake3::hash(&shared_bytes).to_hex().to_string();
        let text_b3 = hash_pcc_text_bytes(&shared_bytes);
        let sem_b3 = PINNED_STORE_WORLD_SEMANTICS_BLAKE3;

        let core_a = compute_store_world_contract_core_digest(&prog_a, &raw_b3, &text_b3);
        let core_b = compute_store_world_contract_core_digest(&prog_b, &raw_b3, &text_b3);
        assert_ne!(core_a, core_b, "distinct contracts must have distinct core digests");

        let ids_a =
            CanonicalStoreWorldCalleeIds::from_identity_hashes(&core_a, &text_b3, sem_b3)
                .expect("ids A");
        let ids_b =
            CanonicalStoreWorldCalleeIds::from_identity_hashes(&core_b, &text_b3, sem_b3)
                .expect("ids B");
        assert_ne!(
            ids_a.lean_module(),
            ids_b.lean_module(),
            "two distinct contracts for identical machine bytes MUST get distinct Lean module names!"
        );

        let sandbox = StoreWorldSandbox::create("coexist_test").expect("sandbox");
        let reg_dir = sandbox.cwd.join("sw_store");
        let olean_a_src = sandbox.out_olean.join("a.olean");
        let olean_b_src = sandbox.out_olean.join("b.olean");
        fs::write(&olean_a_src, b"FAKE_OLEAN_A").unwrap();
        fs::write(&olean_b_src, b"FAKE_OLEAN_B").unwrap();
        let vo_a = VerifiedOleanBytes::from_private_sandbox_build(&olean_a_src).unwrap();
        let vo_b = VerifiedOleanBytes::from_private_sandbox_build(&olean_b_src).unwrap();

        let shared_subranges = vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: shared_bytes.len() as u64,
        }];
        let stmt_a_b3 = blake3::hash(b"test:sw:stmt:a").to_hex().to_string();
        let stmt_b_b3 = blake3::hash(b"test:sw:stmt:b").to_hex().to_string();
        let (rec_a, _cd_a, store_b3_a) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &reg_dir,
                program: &format!("ssa:{}", prog_a.fn_name()),
                canon_ids: &ids_a,
                verified_olean: &vo_a,
                parsed: &prog_a,
                linked_image_bytes: &shared_bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: shared_subranges.clone(),
                stmt_blake3: &stmt_a_b3,
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &StoreWorldPriorPin::Absent,
            })
            .expect("publish A into absent destination");
        assert_eq!(store_b3_a.len(), 64);

        // R10 P1-1: preflight resolver rejects nonempty destination without a pin (`E_PCC_DEST_STORE_PIN_REQUIRED`)
        // and rejects `absent` pin on a nonempty destination (`E_PCC_DEST_STORE_PIN_MISMATCH`)!
        let err_dest_req = resolve_dest_store_prior_pin(Some(&store_b3_a), None, None)
            .expect_err("nonempty destination without pin MUST fail with E_PCC_DEST_STORE_PIN_REQUIRED");
        assert_eq!(err_dest_req.code, "E_PCC_DEST_STORE_PIN_REQUIRED");
        let err_dest_absent = resolve_dest_store_prior_pin(
            Some(&store_b3_a),
            Some(&ExpectedDestStorePin::Absent),
            None,
        )
        .expect_err("absent pin on nonempty destination MUST fail with E_PCC_DEST_STORE_PIN_MISMATCH");
        assert_eq!(err_dest_absent.code, "E_PCC_DEST_STORE_PIN_MISMATCH");
        // Under lock, publishing with `StoreWorldPriorPin::Absent` against nonempty destination ALSO fails closed!
        let err_dest_absent_lock = publish_store_world_record(PublishStoreWorldRecordParams {
            register_store_path: &reg_dir,
            program: &format!("ssa:{}", prog_b.fn_name()),
            canon_ids: &ids_b,
            verified_olean: &vo_b,
            parsed: &prog_b,
            linked_image_bytes: &shared_bytes,
            callee_target_offsets: Vec::new(),
            body_subranges: shared_subranges.clone(),
            stmt_blake3: &stmt_b_b3,
            semantics_blake3: sem_b3,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
            export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
            prior_pin: &StoreWorldPriorPin::Absent,
        })
        .expect_err("absent pin on nonempty destination MUST fail with E_PCC_DEST_STORE_PIN_MISMATCH");
        assert_eq!(err_dest_absent_lock.code, "E_PCC_DEST_STORE_PIN_MISMATCH");

        // R10 P1-1 + R11 P1 #1: exact prior destination pin resolved once at preflight succeeds!
        let pin_a = resolve_dest_store_prior_pin(
            Some(&store_b3_a),
            Some(&ExpectedDestStorePin::Exact(Blake3Hex::parse(&store_b3_a).unwrap())),
            None,
        )
        .expect("resolve exact pin A");
        let (rec_b, _cd_b, store_b3_b) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &reg_dir,
                program: &format!("ssa:{}", prog_b.fn_name()),
                canon_ids: &ids_b,
                verified_olean: &vo_b,
                parsed: &prog_b,
                linked_image_bytes: &shared_bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: shared_subranges.clone(),
                stmt_blake3: &stmt_b_b3,
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &pin_a,
            })
            .expect("publish B with matching exact prior destination pin");
        assert_ne!(store_b3_a, store_b3_b);

        let (loaded_store, loaded_b3) =
            StoreWorldCalleeStore::load_from_path_with_blake3(&reg_dir).expect("reload store");
        assert_eq!(loaded_b3, store_b3_b);
        assert_eq!(
            loaded_store.all().len(),
            2,
            "both contracts for identical machine bytes MUST coexist in store!"
        );

        // R8 P0 + R10 P1-3 external store pin checks
        validate_callee_store_pin(Some(&loaded_b3), Some(&loaded_b3), false, false)
            .expect("matching store pin passes");
        assert_eq!(
            validate_callee_store_pin(Some(&loaded_b3), Some(&"00".repeat(32)), false, false)
                .expect_err("mismatched store pin MUST reject")
                .code,
            "E_PCC_CALLEE_STORE_PIN_MISMATCH"
        );
        // R10 P1-3: unpinned `--callee-store` fails closed BY DEFAULT (even without --require-pinned-store)!
        assert_eq!(
            validate_callee_store_pin(Some(&loaded_b3), None, false, false)
                .expect_err("unpinned --callee-store MUST reject by default")
                .code,
            "E_PCC_CALLEE_STORE_PIN_REQUIRED"
        );
        // Explicit `--allow-unpinned-callee-store` diagnostic opt-in allows non-registering use
        validate_callee_store_pin(Some(&loaded_b3), None, false, true)
            .expect("explicit --allow-unpinned-callee-store opt-in passes pre-flight");
        // `--require-pinned-store` overrides `--allow-unpinned-callee-store`
        assert_eq!(
            validate_callee_store_pin(Some(&loaded_b3), None, true, true)
                .expect_err("require_pinned_store MUST reject even with allow_unpinned_callee_store")
                .code,
            "E_PCC_CALLEE_STORE_PIN_REQUIRED"
        );
        // `--register-store` forbids `--allow-unpinned-callee-store`
        assert_eq!(
            validate_sw_register_store_gate(Some(&reg_dir), true, true, None, &strict)
                .expect_err("--register-store MUST forbid --allow-unpinned-callee-store")
                .code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );

        // R8 P1 #2 transactional safety: a failing conflicting registration MUST NOT damage or
        // overwrite any existing admitted `.olean`, binding sidecar, or store index!
        let olean_conflict_src = sandbox.out_olean.join("conflict.olean");
        fs::write(&olean_conflict_src, b"CONFLICTING_OLEAN_A").unwrap();
        let vo_conflict =
            VerifiedOleanBytes::from_private_sandbox_build(&olean_conflict_src).unwrap();
        let pin_b = StoreWorldPriorPin::Exact(Blake3Hex::parse(&store_b3_b).unwrap());
        let err_conflict = publish_store_world_record(PublishStoreWorldRecordParams {
            register_store_path: &reg_dir,
            program: &format!("ssa:{}", prog_a.fn_name()),
            canon_ids: &ids_a,
            verified_olean: &vo_conflict,
            parsed: &prog_a,
            linked_image_bytes: &shared_bytes,
            callee_target_offsets: Vec::new(),
            body_subranges: shared_subranges.clone(),
            stmt_blake3: &stmt_a_b3,
            semantics_blake3: sem_b3,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
            export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
            prior_pin: &pin_b,
        })
        .expect_err("conflicting registration for existing identity MUST fail");
        assert_eq!(err_conflict.code, "E_SW_STORE_HASH_MISMATCH");
        // Verify existing A is 100% undamaged and still authenticates cleanly!
        let adm_a = verify_and_read_sw_callee_olean_binding_with_trust(&rec_a, sem_b3, &strict)
            .expect("existing A MUST remain undamaged after failed conflicting registration");
        let adm_b = verify_and_read_sw_callee_olean_binding_with_trust(&rec_b, sem_b3, &strict)
            .expect("verify B");
        assert_eq!(adm_a.lean_module(), ids_a.lean_module());
        assert_eq!(adm_b.lean_module(), ids_b.lean_module());

        // R8 P1 #2 alpha-invariant idempotence: registering an alpha-renamed copy of A with the
        // same `.olean` MUST share the same immutable entry cleanly!
        let src_contract_a_renamed = r#"
@pre writable_const 0 16
fn bump_a_alpha_renamed(buf.u8 %st, %d: i64) -> i64 {
  %z = const 0
  %c = buf.load_be.u64 %st, %z
  %n = i64.add %c, %d
  buf.store_be.u64 %st, %z, %n
  ret %n
}
"#;
        let prog_a_ren =
            noble_ssa::nssa_store_world_ir::parse_store_world_ssa(src_contract_a_renamed, &reg)
                .expect("parse A renamed");
        assert_eq!(prog_a_ren.ssa_blake3(), prog_a.ssa_blake3());
        let (_rec_a_ren, _cd_a_ren, _sb3_ren) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &reg_dir,
                program: &format!("ssa:{}", prog_a_ren.fn_name()),
                canon_ids: &ids_a,
                verified_olean: &vo_a,
                parsed: &prog_a_ren,
                linked_image_bytes: &shared_bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: shared_subranges.clone(),
                stmt_blake3: &stmt_a_b3,
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &pin_b,
            })
            .expect("alpha-renamed re-registration MUST succeed idempotently");
        verify_and_read_sw_callee_olean_binding_with_trust(&rec_a, sem_b3, &strict)
            .expect("existing A MUST remain valid after alpha-renamed re-registration");

        // R8 P0: warm unpinned `--olean-dir` on `--register-store` MUST reject with
        // `E_PCC_REGISTER_UNPINNED_BASE_CACHE`!
        let warm_dir = sandbox.cwd.join("warm_unpinned_oleans");
        fs::create_dir_all(&warm_dir).unwrap();
        fs::write(warm_dir.join("NobleMemSem.olean"), b"WARM").unwrap();
        let empty_snap = BTreeMap::new();
        let err_warm = ensure_store_world_oleans(EnsureStoreWorldOleansParams {
            source_snapshot: &empty_snap,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256,
            semantics_blake3: sem_b3,
            explicit_olean_dir: Some(&warm_dir),
            is_registering: true,
            sandbox: &sandbox,
            trust: &strict,
        })
        .expect_err("warm unpinned --olean-dir on --register-store MUST reject");
        assert_eq!(err_warm.code, "E_PCC_REGISTER_UNPINNED_BASE_CACHE");

        // 3. Stage admitted callees into private 0o500/0o400 staged_callees dir
        stage_admitted_sw_callee_oleans(&[adm_a, adm_b], &sandbox.staged_callees)
            .expect("stage callees");
        assert!(sandbox
            .staged_callees
            .join(format!("{}.olean", ids_a.lean_module()))
            .is_file());
        assert!(sandbox
            .staged_callees
            .join(format!("{}.olean", ids_b.lean_module()))
            .is_file());

        // 4. Tamper sidecar olean digest -> E_PCC_SW_OLEAN_HASH_MISMATCH
        let olean_a_disk = reg_dir
            .join("oleans")
            .join(format!("{}.olean", ids_a.lean_module()));
        fs::write(&olean_a_disk, b"TAMPERED_OLEAN_A").unwrap();
        let err_tamper = verify_and_read_sw_callee_olean_binding_with_trust(&rec_a, sem_b3, &strict)
            .expect_err("tampered .olean MUST reject");
        assert_eq!(err_tamper.code, "E_PCC_SW_OLEAN_HASH_MISMATCH");

        // 5. Unpinned trust_model in record -> E_PCC_UNPINNED_CALLEE_STORE_ENTRY;
        //    historical dual-kernel (`LEGACY_DUAL_KERNEL_TRUST_MODEL`) and newly registered
        //    triple-kernel (`RELEASE_TRUST_MODEL`) records both pass strict loader preserving labels!
        assert_eq!(rec_b.trust_model, LEGACY_DUAL_KERNEL_TRUST_MODEL);
        let mut unpinned_rec = rec_b.clone();
        unpinned_rec.trust_model = "unpinned-dev".to_string();
        let err_unpinned =
            verify_and_read_sw_callee_olean_binding_with_trust(&unpinned_rec, sem_b3, &strict)
                .expect_err("unpinned-dev store entry MUST reject in strict mode");
        assert_eq!(err_unpinned.code, "E_PCC_UNPINNED_CALLEE_STORE_ENTRY");

        let triple_reg_dir = sandbox.cwd.join("sw_store_triple");
        let triple_prior_pin = StoreWorldPriorPin::Absent;
        let (rec_triple, _cd_triple, _sb3_triple) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &triple_reg_dir,
                program: &format!("ssa:{}", prog_b.fn_name()),
                canon_ids: &ids_b,
                verified_olean: &vo_b,
                parsed: &prog_b,
                linked_image_bytes: &shared_bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: shared_subranges.clone(),
                stmt_blake3: &stmt_b_b3,
                semantics_blake3: sem_b3,
                trust_model: RELEASE_TRUST_MODEL,
                export_blake3: "b4e1d3f5a7c90213b4e1d3f5a7c90213b4e1d3f5a7c90213b4e1d3f5a7c90213",
                prior_pin: &triple_prior_pin,
            })
            .expect("publish triple-kernel StoreWorld record");
        assert_eq!(rec_triple.trust_model, RELEASE_TRUST_MODEL);
        verify_and_read_sw_callee_olean_binding_with_trust(&rec_triple, sem_b3, &strict)
            .expect("triple-kernel RELEASE_TRUST_MODEL StoreWorld record must pass strict loader");

        // 6. Rendered Lean for 2-layer caller + `--register-store` binds all lifted theorems!
        let outer_src = format!(
            r#"
@pre writable_const 0 32
fn outer_chain(buf.u8 %buf, %d: i64) -> i64 {{
  %r = call_sw @bump_b#{}(%buf, %d)
  ret %r
}}
"#,
            prog_b.ssa_blake3()
        );
        let outer_prog = parse_store_world_ssa_with_sw_store(&outer_src, &reg, Some(&loaded_store))
            .expect("parse outer calling contract B by ssa_blake3");
        let mut sw_bindings_map = BTreeMap::new();
        sw_bindings_map.insert(
            0usize,
            AuthenticatedSwCalleeBinding {
                canon_ids: ids_b.clone(),
                record: rec_b.clone(),
            },
        );
        let verified_callees = vec![VerifiedStoreWorldCalleeInfo {
            callee_idx: 0,
            name: rec_b.canonical_name.clone(),
            builtin_kind: None,
            ssa_blake3: rec_b.ssa_blake3.as_str().to_string(),
            raw_text_blake3: rec_b.raw_text_blake3.as_str().to_string(),
            text_blake3: rec_b.text_blake3.as_str().to_string(),
            target_offset: 16,
            byte_len: rec_b.text_bytes.len(),
            arity: rec_b.arity,
            static_stack_bytes: rec_b.static_stack_bytes,
            isa_required: vec![],
            body_subranges: rec_b.body_subranges.clone(),
        }];
        let outer_core =
            compute_store_world_contract_core_digest(&outer_prog, &raw_b3, &text_b3);
        let outer_ids =
            CanonicalStoreWorldCalleeIds::from_identity_hashes(&outer_core, &text_b3, sem_b3)
                .expect("outer ids");
        let raw_b3_hex = Blake3Hex::parse(&raw_b3).expect("valid raw_b3 hex");
        let (rendered, binding_thms) = render_store_world_ssa_pcc_lean_module_with_callees(
            &outer_prog,
            &shared_bytes,
            &shared_bytes,
            &verified_callees,
            &sw_bindings_map,
            Some(&loaded_store),
            Some((&outer_ids, &raw_b3_hex)),
        )
        .expect("render 2-layer outer + lifted export");
        assert!(rendered.contains(&format!("import {}", ids_b.lean_module())));
        assert!(rendered.contains(".callSW "));
        assert!(rendered.contains("checkStoreWorldSafeWithCallees"));
        assert!(rendered.contains("SWPreMapSound.cons"));
        assert!(rendered.contains("store_world_to_callee_contract"));
        assert!(rendered.contains("store_world_to_callee_resource_sound"));
        // R8 P0 + R9 P1 #2: consumer-owned child binding AND universal child certificate obligation!
        assert!(rendered.contains("def swChildProg_0 : StoreWorldProg"));
        assert!(rendered.contains("def swChildEntryPre_0 : StoreWorldEntryPre"));
        assert!(rendered.contains("def swChildBytesChunks_0 : List (List UInt8)"));
        assert!(rendered.contains("theorem sw_callee_binding_0"));
        assert!(rendered.contains("theorem sw_callee_universal_res_0"));
        assert!(rendered.contains("∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem)"));
        assert!(rendered.contains("∀ (havoc : Nat → CallerSavedHavoc)"));
        assert!(rendered.contains("execSWLinkedCalleeInclusiveFn childCallees"));
        assert!(rendered.contains("peakStackSWLinkedCalleeInclusiveFn childCallees"));
        assert_eq!(
            binding_thms,
            vec![
                format!("{}.sw_callee_binding_0", outer_ids.lean_module()),
                format!("{}.sw_callee_universal_res_0", outer_ids.lean_module()),
            ]
        );
        assert!(rendered.contains(&format!(
            "#print axioms {}.sw_callee_binding_0",
            outer_ids.lean_module()
        )));
        assert!(rendered.contains(&format!(
            "#print axioms {}.sw_callee_universal_res_0",
            outer_ids.lean_module()
        )));
        assert!(rendered.contains(&format!("#print axioms {}", outer_ids.lean_frame_theorem())));
        assert!(rendered.contains(&format!("#print axioms {}", outer_ids.lean_resource_theorem())));
        assert!(rendered.contains(&format!("#print axioms {}", outer_ids.lean_contract_theorem())));

        // R10 P1-1: Prior-index mismatch MUST fail closed with E_PCC_DEST_STORE_PIN_MISMATCH!
        let stale_pin = StoreWorldPriorPin::Exact(Blake3Hex::parse(&"ff".repeat(32)).unwrap());
        let err_cas = publish_store_world_record(PublishStoreWorldRecordParams {
            register_store_path: &reg_dir,
            program: &format!("ssa:{}", prog_a.fn_name()),
            canon_ids: &ids_a,
            verified_olean: &vo_a,
            parsed: &prog_a,
            linked_image_bytes: &shared_bytes,
            callee_target_offsets: Vec::new(),
            body_subranges: shared_subranges.clone(),
            stmt_blake3: &stmt_a_b3,
            semantics_blake3: sem_b3,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
            export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
            prior_pin: &stale_pin,
        })
        .expect_err("stale prior-index pin MUST fail closed");
        assert_eq!(err_cas.code, "E_PCC_DEST_STORE_PIN_MISMATCH");

        // R11 P1 #1: Same-path destination index disappearing between preflight and locked commit
        // MUST fail closed with `E_PCC_DEST_STORE_PIN_MISMATCH` and NEVER weaken to `Absent`!
        let vanish_dir = sandbox.cwd.join("sw_store_vanish");
        let (_rec_v, _cd_v, store_b3_v) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &vanish_dir,
                program: &format!("ssa:{}", prog_a.fn_name()),
                canon_ids: &ids_a,
                verified_olean: &vo_a,
                parsed: &prog_a,
                linked_image_bytes: &shared_bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: shared_subranges.clone(),
                stmt_blake3: &stmt_a_b3,
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &StoreWorldPriorPin::Absent,
            })
            .expect("seed vanish store");
        let preflight_same_path_pin =
            resolve_dest_store_prior_pin(Some(&store_b3_v), None, Some(&store_b3_v))
                .expect("preflight same-path pin resolves to Exact");
        assert!(
            matches!(preflight_same_path_pin, StoreWorldPriorPin::Exact(ref h) if h.as_str() == store_b3_v),
            "same-path callee digest MUST resolve to StoreWorldPriorPin::Exact"
        );
        // Resolver itself must NEVER resolve a supplied same-path callee digest to Absent even if index is None!
        let err_same_path_absent = resolve_dest_store_prior_pin(None, None, Some(&store_b3_v))
            .expect_err("same-path callee digest on absent index MUST fail with E_PCC_DEST_STORE_PIN_MISMATCH");
        assert_eq!(err_same_path_absent.code, "E_PCC_DEST_STORE_PIN_MISMATCH");
        // Simulate destination index disappearing between preflight and commit:
        let (vanish_json, _) = StoreWorldCalleeStore::resolve_store_paths(&vanish_dir);
        fs::remove_file(&vanish_json).expect("remove destination index between preflight and commit");
        let err_vanished = publish_store_world_record(PublishStoreWorldRecordParams {
            register_store_path: &vanish_dir,
            program: &format!("ssa:{}", prog_b.fn_name()),
            canon_ids: &ids_b,
            verified_olean: &vo_b,
            parsed: &prog_b,
            linked_image_bytes: &shared_bytes,
            callee_target_offsets: Vec::new(),
            body_subranges: shared_subranges,
            stmt_blake3: &stmt_b_b3,
            semantics_blake3: sem_b3,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
            export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
            prior_pin: &preflight_same_path_pin,
        })
        .expect_err("disappeared same-path destination index MUST fail closed with E_PCC_DEST_STORE_PIN_MISMATCH");
        assert_eq!(err_vanished.code, "E_PCC_DEST_STORE_PIN_MISMATCH");
        assert!(
            !vanish_json.exists(),
            "failed publish MUST NOT recreate the disappeared destination index"
        );

        // R11 P1 #2: `authenticated_base_olean_pins` is minted ONLY on release-pinned inputs!
        let mut sample_pins = BTreeMap::new();
        sample_pins.insert("NobleMemSem".to_string(), "aa".repeat(32));
        assert!(
            compute_authenticated_base_olean_pins(
                &sample_pins,
                true,
                true,
                true,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_some(),
            "release-pinned cold/pinned-warm build MUST mint authenticated_base_olean_pins"
        );
        assert!(
            compute_authenticated_base_olean_pins(
                &sample_pins,
                false,
                true,
                true,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none(),
            "unauthenticated base cache MUST emit authenticated_base_olean_pins: None"
        );
        assert!(
            compute_authenticated_base_olean_pins(
                &sample_pins,
                true,
                true,
                false,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none(),
            "--allow-unpinned-callee-store diagnostic mode MUST emit authenticated_base_olean_pins: None"
        );
        let diag_unpinned_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        assert!(
            compute_authenticated_base_olean_pins(
                &sample_pins,
                true,
                true,
                true,
                &diag_unpinned_sem,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none(),
            "--allow-unpinned-semantics cold build MUST emit authenticated_base_olean_pins: None"
        );
        let diag_unpinned_lean = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        assert!(
            compute_authenticated_base_olean_pins(
                &sample_pins,
                true,
                true,
                true,
                &diag_unpinned_lean,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none(),
            "--allow-unpinned-lean cold build MUST emit authenticated_base_olean_pins: None"
        );
        let diag_custom_lean = LeanTrustOptions {
            expected_lean_sha256: Some("cc".repeat(32)),
            ..LeanTrustOptions::default()
        };
        assert!(
            compute_authenticated_base_olean_pins(
                &sample_pins,
                true,
                true,
                true,
                &diag_custom_lean,
                &"cc".repeat(32)
            )
            .is_none(),
            "custom --expected-lean-sha256 cold build MUST emit authenticated_base_olean_pins: None"
        );

        // R11 P1 #3: `--register-store` forbids `--allow-unpinned-base-cache`!
        let diag_base_cache = LeanTrustOptions {
            allow_unpinned_base_cache: true,
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            validate_sw_register_store_gate(Some(&reg_dir), true, false, None, &diag_base_cache)
                .expect_err("--register-store MUST forbid --allow-unpinned-base-cache")
                .code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );

        // R9 P1 #3 + R10 P2: Held exclusive `StoreWorldStoreLock` MUST fail closed with E_SW_STORE_LOCK_BUSY!
        let lock_dir = sandbox.cwd.join("locked_sw_store");
        fs::create_dir_all(&lock_dir).unwrap();
        let _held_lock = StoreWorldStoreLock::acquire(&lock_dir, 1, Duration::from_millis(1))
            .expect("acquire first lock");
        let err_busy = StoreWorldStoreLock::acquire(&lock_dir, 2, Duration::from_millis(1))
            .expect_err("second concurrent lock MUST fail closed");
        assert_eq!(err_busy.code, "E_SW_STORE_LOCK_BUSY");

        // R10 P1-3 + R11 P1 #3: Honest trust_model downgrades to `unpinned-dev` for unpinned callee store & unpinned base cache!
        assert_eq!(
            compute_store_world_trust_model_with_pins(
                true,
                true,
                true,
                false,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert_eq!(
            compute_store_world_trust_model_with_pins(
                true,
                true,
                false,
                true,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert_eq!(
            compute_store_world_trust_model_with_pins(
                true,
                true,
                true,
                true,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            RELEASE_TRUST_MODEL
        );
    }

    #[test]
    fn r14_verify_store_world_pcc_rejects_et_rel_for_dynamic_symbol() {
        let sandbox = StoreWorldSandbox::create("r14_et_rel").expect("sandbox");
        let et_rel_bytes = crate::pcc_elf::build_synthetic_elf64_obj_for_test(
            "sw_kv_store_v1",
            &[0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3],
        );
        let elf_path = sandbox.cwd.join("reloc.o");
        fs::write(&elf_path, &et_rel_bytes).expect("write ET_REL");
        let witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "kv_store_v1".to_string(),
            fn_name: "sw_kv_store_v1".to_string(),
            ssa_blake3: Some("0".repeat(64)),
            caller_len: 6,
            linked_text_len: 6,
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            callees: vec![],
        };
        let witness_path = sandbox.cwd.join("witness.json");
        fs::write(&witness_path, serde_json::to_vec(&witness).unwrap()).expect("write witness");

        let args = VerifyStoreWorldPccArgs {
            spec: StoreWorldVerifySpec::Builtin(StoreWorldProgram::KvWireTx),
            elf_path,
            witness_path,
            elf_symbol: Some("sw_kv_store_v1".to_string()),
            vaddr: None,
            proof_dir: PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../verification/gpu-lower/proofs"),
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            olean_dir: None,
            certified_base_cache: None,
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            allow_unpinned_callee_store: false,
            register_store: None,
            expected_dest_store_blake3: None,
            write_builtin_manifest: None,
            expected_builtin_sw_manifest_blake3: None,
            independent_kernel: false,
            timeout_ms: 10_000,
            trust: LeanTrustOptions::default(),
        };
        let err = run_verify_store_world_pcc(&args)
            .expect_err("verify-store-world-pcc MUST reject ET_REL for DynamicSymbol extraction");
        assert_eq!(err.code, "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW");
    }

    #[test]
    fn r19_p1_2_non_builtin_sw_child_isa_propagates_through_witness_validation_and_transitive_union()
    {
        let sandbox = StoreWorldSandbox::create("r19_p1_2_sw_isa").expect("sandbox");
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let beq = reg.find_by_name("bytes_eq_avx512").expect("bytes_eq_avx512");
        let k1 = reg.find_by_name("k1_avx2_lut").expect("k1_avx2_lut");

        // Child `ssa:...` StoreWorld function calling `bytes_eq_avx512` (AVX-512BW/F)
        let child_src = format!(
            r#"
@pre readable_slice 0 2 1024
@pre readable_slice 1 2 1024
fn sw_child_eq(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {{
  %eq = call @bytes_eq_avx512#{}(%a, %b, %n)
  ret %eq
}}
"#,
            beq.ssa_blake3
        );
        let child_prog =
            noble_ssa::nssa_store_world_ir::parse_store_world_ssa(&child_src, &reg)
                .expect("parse child sw_prog calling bytes_eq_avx512");
        assert_eq!(
            child_prog.derived_isa_required(),
            IsaRequirement::Avx512BwZmmXcr0
        );

        let child_bytes = vec![0x48u8, 0x89, 0xf8, 0xc3];
        let child_raw_b3 = blake3::hash(&child_bytes).to_hex().to_string();
        let child_text_b3 = hash_pcc_text_bytes(&child_bytes);
        let sem_b3 = PINNED_STORE_WORLD_SEMANTICS_BLAKE3;
        let child_core =
            compute_store_world_contract_core_digest(&child_prog, &child_raw_b3, &child_text_b3);
        let child_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(
            &child_core,
            &child_text_b3,
            sem_b3,
        )
        .expect("child ids");

        let olean_tmp = sandbox.out_olean.join("child.olean");
        fs::write(&olean_tmp, b"SYNTH_CHILD_OLEAN").expect("write synth olean");
        let vo_child = VerifiedOleanBytes::from_private_sandbox_build(&olean_tmp).expect("vo");
        let reg_dir = sandbox.cwd.join("sw_store_isa");
        let (child_rec, _cd, _sb3) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &reg_dir,
                program: &format!("ssa:{}", child_prog.fn_name()),
                canon_ids: &child_ids,
                verified_olean: &vo_child,
                parsed: &child_prog,
                linked_image_bytes: &child_bytes,
                callee_target_offsets: vec![(0, 16)],
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: child_bytes.len() as u64,
                }],
                stmt_blake3: blake3::hash(b"test:sw:child:stmt").to_hex().as_str(),
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &StoreWorldPriorPin::Absent,
            })
            .expect("publish child sw record");
        assert_eq!(child_rec.isa_required, IsaRequirement::Avx512BwZmmXcr0);

        let (loaded_store, _store_b3) =
            StoreWorldCalleeStore::load_from_path_with_blake3(&reg_dir).expect("load store");

        // Parent `ssa:...` StoreWorld function calling BOTH `k1_avx2_lut` (avx2+popcnt) AND the
        // non-builtin `sw_child_eq` (avx512bw+avx512f)!
        let parent_src = format!(
            r#"
@pre readable_slice 0 2 1024
@pre readable_slice 1 2 1024
@pre writable_const 3 16
fn sw_parent_mixed(buf.u8 %a, buf.u8 %b, %n: i64, buf.u8 %out) -> i64 {{
  %k = call @k1_avx2_lut#{}(%a, %out, %n)
  %eq = call_sw @sw_child_eq#{}(%a, %b, %n)
  %sum = i64.add %k, %eq
  ret %sum
}}
"#,
            k1.ssa_blake3,
            child_prog.ssa_blake3()
        );
        let parent_prog =
            parse_store_world_ssa_with_sw_store(&parent_src, &reg, Some(&loaded_store))
                .expect("parse parent sw_prog");
        let unified = parent_prog.unified_link_callees();
        assert_eq!(unified.len(), 2);

        let caller_len = 32usize;
        let mut cur_off = caller_len;
        let mut w_callees = Vec::new();
        for (idx, u) in unified.iter().enumerate() {
            let (name, ssa, raw, txt, arity, len, stack) = match u {
                UnifiedStoreWorldCallee::Builtin(c) => (
                    c.canonical_name.clone(),
                    c.ssa_blake3.clone(),
                    c.raw_text_blake3.clone(),
                    c.text_blake3.clone(),
                    c.arity,
                    c.text_bytes.len(),
                    c.static_stack_bytes,
                ),
                UnifiedStoreWorldCallee::StoreWorld(sw) => (
                    sw.canonical_name.clone(),
                    sw.ssa_blake3.as_str().to_string(),
                    sw.raw_text_blake3.as_str().to_string(),
                    sw.text_blake3.as_str().to_string(),
                    sw.arity,
                    sw.text_bytes.len(),
                    sw.static_stack_bytes,
                ),
            };
            w_callees.push(StoreWorldCalleeWitness {
                callee_idx: idx,
                name,
                ssa_blake3: ssa,
                raw_text_blake3: raw,
                text_blake3: txt,
                target_offset: cur_off,
                byte_len: len,
                arity,
                static_stack_bytes: stack,
            });
            cur_off += len;
        }
        let witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: format!("ssa:{}", parent_prog.fn_name()),
            fn_name: parent_prog.fn_name().to_string(),
            caller_len,
            linked_text_len: cur_off,
            frame_bytes: parent_prog.frame_bytes(),
            static_stack_bound_bytes: parent_prog.static_stack_bound_bytes(),
            callees: w_callees,
            ssa_blake3: Some(parent_prog.ssa_blake3().to_string()),
        };

        let verified_callees = validate_store_world_ssa_witness_with_sw_store(
            &parent_prog,
            &witness,
            cur_off,
            Some(&loaded_store),
        )
        .expect("witness validation must succeed");
        let sw_child_info = verified_callees
            .iter()
            .find(|c| c.name == "sw_child_eq")
            .expect("non-builtin sw_child_eq entry");
        assert_eq!(sw_child_info.builtin_kind, None);
        assert_eq!(
            sw_child_info.isa_required,
            vec![
                "avx512bw".to_string(),
                "avx512f".to_string(),
                "xcr0_opmask".to_string(),
                "xcr0_ymm".to_string(),
                "xcr0_zmm".to_string(),
            ],
            "non-builtin StoreWorld child MUST NOT drop its ISA or OS XCR0 requirements when builtin_kind=None"
        );

        let transitive = compute_store_world_transitive_isa_required(
            &verified_callees,
            Some(&parent_prog),
            Some(&loaded_store),
        );
        assert_eq!(
            transitive,
            vec![
                "avx2".to_string(),
                "avx512bw".to_string(),
                "avx512f".to_string(),
                "popcnt".to_string(),
                "xcr0_opmask".to_string(),
                "xcr0_ymm".to_string(),
                "xcr0_zmm".to_string(),
            ],
            "transitive StoreWorld ISA union must preserve orthogonal avx2+popcnt AND avx512bw+avx512f plus OS XCR0 state"
        );
    }

    #[test]
    fn r23_p1_1_store_world_call_sites_emit_canonical_source_order_for_builtin_and_ssa() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg.find_by_name("fnv1a_hash_u8").expect("fnv1a_hash_u8");
        let beq = reg
            .find_by_name("bytes_eq_avx512")
            .expect("bytes_eq_avx512");

        // 1. Built-in `kv_wire_tx` emits `site_0` -> fnv1a_hash_u8, `site_1` -> bytes_eq_avx512.
        let kv_callees = vec![
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 0,
                name: fnv.canonical_name.clone(),
                builtin_kind: Some(BuiltinCalleeKind::Fnv1aHashU8),
                ssa_blake3: fnv.ssa_blake3.clone(),
                raw_text_blake3: fnv.raw_text_blake3.clone(),
                text_blake3: fnv.text_blake3.clone(),
                target_offset: 2848,
                byte_len: fnv.text_bytes.len(),
                arity: fnv.arity,
                static_stack_bytes: fnv.static_stack_bytes,
                isa_required: vec![],
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: fnv.text_bytes.len() as u64,
                }],
            },
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 1,
                name: beq.canonical_name.clone(),
                builtin_kind: Some(BuiltinCalleeKind::BytesEqAvx512),
                ssa_blake3: beq.ssa_blake3.clone(),
                raw_text_blake3: beq.raw_text_blake3.clone(),
                text_blake3: beq.text_blake3.clone(),
                target_offset: 2896,
                byte_len: beq.text_bytes.len(),
                arity: beq.arity,
                static_stack_bytes: beq.static_stack_bytes,
                isa_required: vec!["avx512bw".to_string(), "avx512f".to_string()],
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: beq.text_bytes.len() as u64,
                }],
            },
        ];
        let kv_sites =
            collect_verified_store_world_builtin_call_sites(StoreWorldProgram::KvWireTx, &kv_callees)
                .expect("kv_wire_tx builtin call sites");
        assert_eq!(kv_sites.len(), 2);
        assert_eq!(kv_sites[0].site_id, "site_0");
        assert_eq!(kv_sites[0].callee_index, 0);
        assert_eq!(kv_sites[0].callee_fn, "fnv1a_hash_u8");
        assert_eq!(kv_sites[1].site_id, "site_1");
        assert_eq!(kv_sites[1].callee_index, 1);
        assert_eq!(kv_sites[1].callee_fn, "bytes_eq_avx512");

        // 2. StoreWorld SSA with two distinct call sites invoking the SAME callee emits `site_0` & `site_1`.
        let stmt = StoreWorldStmt::Pair(
            Box::new(StoreWorldStmt::Call {
                dst: 3,
                callee_idx: 0,
                callee_hash: Blake3Hex::parse(&fnv.ssa_blake3).expect("fnv hash"),
                args: vec![0, 1],
            }),
            Box::new(StoreWorldStmt::Call {
                dst: 4,
                callee_idx: 0,
                callee_hash: Blake3Hex::parse(&fnv.ssa_blake3).expect("fnv hash"),
                args: vec![0, 1],
            }),
        );
        let one_callee = vec![kv_callees[0].clone()];
        let ssa_sites = collect_verified_store_world_ssa_call_sites(&stmt, &one_callee)
            .expect("ssa dual-site call sites");
        assert_eq!(ssa_sites.len(), 2);
        assert_eq!(ssa_sites[0].site_id, "site_0");
        assert_eq!(ssa_sites[0].callee_index, 0);
        assert_eq!(ssa_sites[0].callee_code_blake3, fnv.raw_text_blake3);
        assert_eq!(ssa_sites[1].site_id, "site_1");
        assert_eq!(ssa_sites[1].callee_index, 0);
        assert_eq!(ssa_sites[1].callee_code_blake3, fnv.raw_text_blake3);
    }

    #[test]
    fn r27_p1_b_store_world_registration_persists_and_propagates_nested_body_subranges() {
        let sandbox = StoreWorldSandbox::create("r27_p1_b_nested").expect("sandbox");
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let sem_b3 = PINNED_STORE_WORLD_SEMANTICS_BLAKE3;
        let strict = LeanTrustOptions::default();

        // Depth-1 atomic leaf: 490 B
        let d1_src = r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_inner_leaf(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let d1_prog =
            noble_ssa::nssa_store_world_ir::parse_store_world_ssa(d1_src, &reg).expect("parse d1");
        let d1_bytes = vec![0x90u8; 490];
        let d1_raw = blake3::hash(&d1_bytes).to_hex().to_string();
        let d1_dom = hash_pcc_text_bytes(&d1_bytes);
        let d1_core = compute_store_world_contract_core_digest(&d1_prog, &d1_raw, &d1_dom);
        let d1_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(&d1_core, &d1_dom, sem_b3)
            .expect("d1 ids");
        let d1_olean = sandbox.out_olean.join("d1.olean");
        fs::write(&d1_olean, b"D1_FAKE_OLEAN").unwrap();
        let vo_d1 = VerifiedOleanBytes::from_private_sandbox_build(&d1_olean).unwrap();
        let d1_subranges = compute_store_world_body_subranges(490, 490, &[]).expect("d1 subranges");
        assert_eq!(
            d1_subranges,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 490,
            }]
        );

        let store_dir = sandbox.cwd.join("sw_store_depth3");
        let (d1_rec, _cd1, store_b3_1) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &store_dir,
                program: &format!("ssa:{}", d1_prog.fn_name()),
                canon_ids: &d1_ids,
                verified_olean: &vo_d1,
                parsed: &d1_prog,
                linked_image_bytes: &d1_bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: d1_subranges,
                stmt_blake3: blake3::hash(b"test:sw:d1:stmt").to_hex().as_str(),
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &StoreWorldPriorPin::Absent,
            })
            .expect("publish depth-1 leaf");
        let (store_1, _) =
            StoreWorldCalleeStore::load_from_path_with_blake3(&store_dir).expect("reload store 1");

        // Depth-2 composite `kv_batch_apply`: 263 B caller + 9 B pad + 490 B child @ 272 = 762 B
        let d2_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_batch_apply(buf.u8 %state, %delta: i64) -> i64 {{
  %r = call_sw @kv_inner_leaf#{d1_raw}(%state, %delta)
  ret %r
}}
"#
        );
        let d2_prog = parse_store_world_ssa_with_sw_store(&d2_src, &reg, Some(&store_1))
            .expect("parse d2");
        let d2_bytes = vec![0x90u8; 762];
        let d2_witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "ssa:kv_batch_apply".to_string(),
            fn_name: "kv_batch_apply".to_string(),
            caller_len: 263,
            linked_text_len: 762,
            frame_bytes: d2_prog.frame_bytes(),
            static_stack_bound_bytes: d2_prog.static_stack_bound_bytes(),
            callees: vec![StoreWorldCalleeWitness {
                callee_idx: 0,
                name: "kv_inner_leaf".to_string(),
                ssa_blake3: d1_rec.ssa_blake3.as_str().to_string(),
                raw_text_blake3: d1_raw.clone(),
                text_blake3: d1_dom.clone(),
                target_offset: 272,
                byte_len: 490,
                arity: d1_rec.arity,
                static_stack_bytes: d1_rec.static_stack_bytes,
            }],
            ssa_blake3: Some(d2_prog.ssa_blake3().to_string()),
        };
        let d2_verified_callees = validate_store_world_ssa_witness_with_sw_store(
            &d2_prog,
            &d2_witness,
            d2_bytes.len(),
            Some(&store_1),
        )
        .expect("validate d2 witness");
        assert_eq!(
            d2_verified_callees[0].body_subranges,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 490,
            }]
        );
        let d2_subranges =
            compute_store_world_body_subranges(263, 762, &d2_verified_callees).expect("d2 subranges");
        assert_eq!(
            d2_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 263,
                },
                CodeBodySubrange {
                    start_offset: 272,
                    end_offset: 762,
                },
            ]
        );

        let d2_raw = blake3::hash(&d2_bytes).to_hex().to_string();
        let d2_dom = hash_pcc_text_bytes(&d2_bytes);
        let d2_core = compute_store_world_contract_core_digest(&d2_prog, &d2_raw, &d2_dom);
        let d2_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(&d2_core, &d2_dom, sem_b3)
            .expect("d2 ids");
        let d2_olean = sandbox.out_olean.join("d2.olean");
        fs::write(&d2_olean, b"D2_FAKE_OLEAN").unwrap();
        let vo_d2 = VerifiedOleanBytes::from_private_sandbox_build(&d2_olean).unwrap();
        let pin_1 = StoreWorldPriorPin::Exact(Blake3Hex::parse(&store_b3_1).unwrap());
        let (d2_rec, _cd2, _store_b3_2) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &store_dir,
                program: &format!("ssa:{}", d2_prog.fn_name()),
                canon_ids: &d2_ids,
                verified_olean: &vo_d2,
                parsed: &d2_prog,
                linked_image_bytes: &d2_bytes,
                callee_target_offsets: vec![(0, 272)],
                body_subranges: d2_subranges.clone(),
                stmt_blake3: blake3::hash(b"test:sw:d2:stmt").to_hex().as_str(),
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &pin_1,
            })
            .expect("publish depth-2 composite");

        // Reload store from disk JSON and verify `body_subranges` persisted & sidecar verifies!
        let (store_2, _) =
            StoreWorldCalleeStore::load_from_path_with_blake3(&store_dir).expect("reload store 2");
        let reloaded_d2 = store_2
            .find_by_ssa_and_raw_hash(d2_rec.ssa_blake3.as_str(), d2_rec.raw_text_blake3.as_str())
            .expect("reloaded d2 record");
        assert_eq!(reloaded_d2.body_subranges, d2_subranges);
        verify_and_read_sw_callee_olean_binding_with_trust(reloaded_d2, sem_b3, &strict)
            .expect("reloaded d2 record passes sidecar contract digest check");

        // Depth-3 `kv_batch_outer`: 131 B caller + 13 B pad + 762 B `kv_batch_apply` @ 144 = 906 B
        let d3_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_batch_outer(buf.u8 %state, %delta: i64) -> i64 {{
  %r = call_sw @kv_batch_apply#{d2_raw}(%state, %delta)
  ret %r
}}
"#
        );
        let d3_prog = parse_store_world_ssa_with_sw_store(&d3_src, &reg, Some(&store_2))
            .expect("parse d3");
        let d3_witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "ssa:kv_batch_outer".to_string(),
            fn_name: "kv_batch_outer".to_string(),
            caller_len: 131,
            linked_text_len: 906,
            frame_bytes: d3_prog.frame_bytes(),
            static_stack_bound_bytes: d3_prog.static_stack_bound_bytes(),
            callees: vec![StoreWorldCalleeWitness {
                callee_idx: 0,
                name: "kv_batch_apply".to_string(),
                ssa_blake3: d2_rec.ssa_blake3.as_str().to_string(),
                raw_text_blake3: d2_raw,
                text_blake3: d2_dom,
                target_offset: 144,
                byte_len: 762,
                arity: d2_rec.arity,
                static_stack_bytes: d2_rec.static_stack_bytes,
            }],
            ssa_blake3: Some(d3_prog.ssa_blake3().to_string()),
        };
        let d3_verified_callees = validate_store_world_ssa_witness_with_sw_store(
            &d3_prog,
            &d3_witness,
            906,
            Some(&store_2),
        )
        .expect("validate d3 witness");
        assert_eq!(
            d3_verified_callees[0].body_subranges, d2_subranges,
            "depth-3 VerifiedStoreWorldCalleeInfo must carry depth-2 callee's relative non-padding body_subranges"
        );
        let d3_subranges =
            compute_store_world_body_subranges(131, 906, &d3_verified_callees).expect("d3 subranges");
        assert_eq!(
            d3_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 131,
                },
                CodeBodySubrange {
                    start_offset: 144,
                    end_offset: 407,
                },
                CodeBodySubrange {
                    start_offset: 416,
                    end_offset: 906,
                },
            ]
        );
        let total_non_pad: u64 = d3_subranges
            .iter()
            .map(|r| r.end_offset - r.start_offset)
            .sum();
        assert_eq!(total_non_pad, 884);
    }

    #[test]
    fn r28_p2_2_depth3_store_world_register_resolve_and_strict_v2_coverage_report() {
        // Real end-to-end depth-3 StoreWorld `StoreWorldCalleeRecord` -> `register` -> disk reload ->
        // `validate_store_world_ssa_witness_with_sw_store` -> `pcc_report::build_coverage_report_with_policy`
        // (`StrictMatchElf`), asserting exact 3 intervals `[0, 131)`, `[144, 407)`, `[416, 906)` =
        // **884 verified / 22 unverified**, plus fail-closed rejection on empty/missing `body_subranges`!
        let make_static_pvh_exec_elf = |exec_bytes: &[u8]| -> Vec<u8> {
            let phoff = 64u64;
            let phentsize = 56u16;
            let phnum = 2u16;
            let mut buf = vec![0u8; 0x1000 + exec_bytes.len()];
            buf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
            buf[4] = 2; // ELFCLASS64
            buf[5] = 1; // ELFDATA2LSB
            buf[6] = 1; // EV_CURRENT
            buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
            buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
            buf[20..24].copy_from_slice(&1u32.to_le_bytes());
            buf[24..32].copy_from_slice(&0x1000u64.to_le_bytes());
            buf[32..40].copy_from_slice(&phoff.to_le_bytes());
            buf[52..54].copy_from_slice(&64u16.to_le_bytes());
            buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
            buf[56..58].copy_from_slice(&phnum.to_le_bytes());
            let phdrs: [(u32, u32, u64, u64, u64); 2] = [
                (1, 4, 0, 0, 0x200),                                 // PT_LOAD R
                (1, 4 | 1, 0x1000, 0x1000, exec_bytes.len() as u64), // PT_LOAD R+X
            ];
            for (i, (pt, pf, off, va, sz)) in phdrs.into_iter().enumerate() {
                let b = (phoff as usize) + i * (phentsize as usize);
                buf[b..b + 4].copy_from_slice(&pt.to_le_bytes());
                buf[b + 4..b + 8].copy_from_slice(&pf.to_le_bytes());
                buf[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
                buf[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
                buf[b + 24..b + 32].copy_from_slice(&va.to_le_bytes()); // p_paddr == p_vaddr
                buf[b + 32..b + 40].copy_from_slice(&sz.to_le_bytes());
                buf[b + 40..b + 48].copy_from_slice(&sz.to_le_bytes());
                buf[b + 48..b + 56].copy_from_slice(&0x1000u64.to_le_bytes());
            }
            buf[0x1000..0x1000 + exec_bytes.len()].copy_from_slice(exec_bytes);
            buf
        };

        let sandbox = StoreWorldSandbox::create("r28_p2_2_sw_depth3_e2e").expect("sandbox");
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let sem_b3 = PINNED_STORE_WORLD_SEMANTICS_BLAKE3;
        let strict = LeanTrustOptions::default();

        // Depth-1 atomic leaf: 490 B
        let d1_src = r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_inner_leaf(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let d1_prog =
            noble_ssa::nssa_store_world_ir::parse_store_world_ssa(d1_src, &reg).expect("parse d1");
        let d1_bytes = vec![0x41u8; 490];
        let d1_raw = blake3::hash(&d1_bytes).to_hex().to_string();
        let d1_dom = hash_pcc_text_bytes(&d1_bytes);
        let d1_core = compute_store_world_contract_core_digest(&d1_prog, &d1_raw, &d1_dom);
        let d1_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(&d1_core, &d1_dom, sem_b3)
            .expect("d1 ids");
        let d1_olean = sandbox.out_olean.join("d1.olean");
        fs::write(&d1_olean, b"R28_D1_OLEAN").unwrap();
        let vo_d1 = VerifiedOleanBytes::from_private_sandbox_build(&d1_olean).unwrap();
        let d1_subranges = compute_store_world_body_subranges(490, 490, &[]).expect("d1 subranges");

        let store_dir = sandbox.cwd.join("sw_store_r28_d3");
        let (d1_rec, _cd1, store_b3_1) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &store_dir,
                program: &format!("ssa:{}", d1_prog.fn_name()),
                canon_ids: &d1_ids,
                verified_olean: &vo_d1,
                parsed: &d1_prog,
                linked_image_bytes: &d1_bytes,
                callee_target_offsets: Vec::new(),
                body_subranges: d1_subranges,
                stmt_blake3: blake3::hash(b"r28_p2_2:d1:stmt").to_hex().as_str(),
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &StoreWorldPriorPin::Absent,
            })
            .expect("publish depth-1");
        let (store_1, _) =
            StoreWorldCalleeStore::load_from_path_with_blake3(&store_dir).expect("reload store 1");

        // Depth-2 composite: 263 B caller + 9 B 0xCC pad [263, 272) + 490 B child @ 272 = 762 B
        let d2_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_batch_apply(buf.u8 %state, %delta: i64) -> i64 {{
  %r = call_sw @kv_inner_leaf#{d1_raw}(%state, %delta)
  ret %r
}}
"#
        );
        let d2_prog = parse_store_world_ssa_with_sw_store(&d2_src, &reg, Some(&store_1))
            .expect("parse d2");
        let mut d2_bytes = vec![0xCCu8; 762];
        d2_bytes[..263].fill(0x42);
        d2_bytes[272..762].copy_from_slice(&d1_bytes);
        let d2_witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "ssa:kv_batch_apply".to_string(),
            fn_name: "kv_batch_apply".to_string(),
            caller_len: 263,
            linked_text_len: 762,
            frame_bytes: d2_prog.frame_bytes(),
            static_stack_bound_bytes: d2_prog.static_stack_bound_bytes(),
            callees: vec![StoreWorldCalleeWitness {
                callee_idx: 0,
                name: "kv_inner_leaf".to_string(),
                ssa_blake3: d1_rec.ssa_blake3.as_str().to_string(),
                raw_text_blake3: d1_raw,
                text_blake3: d1_dom,
                target_offset: 272,
                byte_len: 490,
                arity: d1_rec.arity,
                static_stack_bytes: d1_rec.static_stack_bytes,
            }],
            ssa_blake3: Some(d2_prog.ssa_blake3().to_string()),
        };
        let d2_verified_callees = validate_store_world_ssa_witness_with_sw_store(
            &d2_prog,
            &d2_witness,
            d2_bytes.len(),
            Some(&store_1),
        )
        .expect("validate d2 witness");
        let d2_subranges =
            compute_store_world_body_subranges(263, 762, &d2_verified_callees).expect("d2 subranges");
        let d2_raw = blake3::hash(&d2_bytes).to_hex().to_string();
        let d2_dom = hash_pcc_text_bytes(&d2_bytes);
        let d2_core = compute_store_world_contract_core_digest(&d2_prog, &d2_raw, &d2_dom);
        let d2_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(&d2_core, &d2_dom, sem_b3)
            .expect("d2 ids");
        let d2_olean = sandbox.out_olean.join("d2.olean");
        fs::write(&d2_olean, b"R28_D2_OLEAN").unwrap();
        let vo_d2 = VerifiedOleanBytes::from_private_sandbox_build(&d2_olean).unwrap();
        let pin_1 = StoreWorldPriorPin::Exact(Blake3Hex::parse(&store_b3_1).unwrap());
        let (d2_rec, _cd2, store_b3_2) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &store_dir,
                program: &format!("ssa:{}", d2_prog.fn_name()),
                canon_ids: &d2_ids,
                verified_olean: &vo_d2,
                parsed: &d2_prog,
                linked_image_bytes: &d2_bytes,
                callee_target_offsets: vec![(0, 272)],
                body_subranges: d2_subranges.clone(),
                stmt_blake3: blake3::hash(b"r28_p2_2:d2:stmt").to_hex().as_str(),
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &pin_1,
            })
            .expect("publish depth-2");

        // Reload store from disk and resolve depth-3 via actual `pcc_store_world.rs` resolver!
        let (store_2, _) =
            StoreWorldCalleeStore::load_from_path_with_blake3(&store_dir).expect("reload store 2");
        let d3_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 1000
fn kv_batch_outer(buf.u8 %state, %delta: i64) -> i64 {{
  %r = call_sw @kv_batch_apply#{d2_raw}(%state, %delta)
  ret %r
}}
"#
        );
        let d3_prog = parse_store_world_ssa_with_sw_store(&d3_src, &reg, Some(&store_2))
            .expect("parse d3");
        let mut d3_bytes = vec![0xCCu8; 906];
        d3_bytes[..131].fill(0x43);
        d3_bytes[144..906].copy_from_slice(&d2_bytes);
        let d3_witness = StoreWorldWitness {
            schema: STORE_WORLD_WITNESS_SCHEMA.to_string(),
            program: "ssa:kv_batch_outer".to_string(),
            fn_name: "kv_batch_outer".to_string(),
            caller_len: 131,
            linked_text_len: 906,
            frame_bytes: d3_prog.frame_bytes(),
            static_stack_bound_bytes: d3_prog.static_stack_bound_bytes(),
            callees: vec![StoreWorldCalleeWitness {
                callee_idx: 0,
                name: "kv_batch_apply".to_string(),
                ssa_blake3: d2_rec.ssa_blake3.as_str().to_string(),
                raw_text_blake3: d2_raw,
                text_blake3: d2_dom,
                target_offset: 144,
                byte_len: 762,
                arity: d2_rec.arity,
                static_stack_bytes: d2_rec.static_stack_bytes,
            }],
            ssa_blake3: Some(d3_prog.ssa_blake3().to_string()),
        };
        let d3_verified_callees = validate_store_world_ssa_witness_with_sw_store(
            &d3_prog,
            &d3_witness,
            d3_bytes.len(),
            Some(&store_2),
        )
        .expect("resolve d3 callees from store");
        let d3_call_sites =
            collect_verified_store_world_ssa_call_sites(d3_prog.body(), &d3_verified_callees)
                .expect("collect d3 call sites from parsed StoreWorld program");
        let d3_subranges = compute_store_world_body_subranges(131, 906, &d3_verified_callees)
            .expect("d3 subranges");

        // Publish depth-3 into the same store so the hash-pinned `PinnedStoreWorldCalleeStore`
        // anchors BOTH the depth-2 child AND the depth-3 outer layout (`R30 P1-F`)!
        let d3_raw = blake3::hash(&d3_bytes).to_hex().to_string();
        let d3_dom = hash_pcc_text_bytes(&d3_bytes);
        let d3_core = compute_store_world_contract_core_digest(&d3_prog, &d3_raw, &d3_dom);
        let d3_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(&d3_core, &d3_dom, sem_b3)
            .expect("d3 ids");
        let d3_olean = sandbox.out_olean.join("d3.olean");
        fs::write(&d3_olean, b"R30_D3_OLEAN").unwrap();
        let vo_d3 = VerifiedOleanBytes::from_private_sandbox_build(&d3_olean).unwrap();
        let pin_2 = StoreWorldPriorPin::Exact(Blake3Hex::parse(&store_b3_2).unwrap());
        let d3_stmt_b3 = blake3::hash(b"r28_p2_2:d3:stmt").to_hex().to_string();
        let (_d3_rec, _cd3, store_b3_3) =
            publish_store_world_record(PublishStoreWorldRecordParams {
                register_store_path: &store_dir,
                program: &format!("ssa:{}", d3_prog.fn_name()),
                canon_ids: &d3_ids,
                verified_olean: &vo_d3,
                parsed: &d3_prog,
                linked_image_bytes: &d3_bytes,
                callee_target_offsets: vec![(0, 144)],
                body_subranges: d3_subranges,
                stmt_blake3: &d3_stmt_b3,
                semantics_blake3: sem_b3,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102",
                prior_pin: &pin_2,
            })
            .expect("publish depth-3");

        let pinned_sw = crate::pcc_report::PinnedStoreWorldCalleeStore::load_pinned(
            &store_dir,
            &store_b3_3,
        )
        .expect("load hash-pinned StoreWorld callee store");
        let authority = crate::pcc_report::PinnedLayoutAuthority::new(None, Some(pinned_sw));

        // Feed the actual resolved `d3_verified_callees` + real `d3_call_sites` straight into
        // `pcc_report` v2 strict report with pinned layout authority!
        let elf = make_static_pvh_exec_elf(&d3_bytes);
        let elf_b3 = blake3::hash(&elf).to_hex().to_string();
        let base = 0x1000u64;
        let receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            program: "ssa:kv_batch_outer".to_string(),
            fn_name: "kv_batch_outer".to_string(),
            ssa_blake3: Some(d3_prog.ssa_blake3().to_string()),
            stmt_blake3: blake3::hash(b"r28_p2_2:d3:stmt").to_hex().to_string(),
            semantics_blake3: sem_b3.to_string(),
            elf_blake3: elf_b3,
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len: 131,
            linked_text_len: 906,
            frame_bytes: d3_prog.frame_bytes(),
            static_stack_bound_bytes: d3_prog.static_stack_bound_bytes(),
            linked_text_blake3: d3_dom,
            raw_linked_text_blake3: d3_raw,
            verified_linked_text_hex: bytes_to_hex(&d3_bytes),
            vaddr_start: base,
            vaddr_end: base + 906,
            callees: d3_verified_callees.clone(),
            call_sites: d3_call_sites,
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 19,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: std::collections::BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(StoreWorldIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 10,
                nanoda_declarations_checked: 1024,
                nanoda_stack_size_bytes: STORE_WORLD_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 12,
                leanchecker_paranoid_sha256:
                    crate::pcc_elf::PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 5,
                exported_bytes: 4096,
                export_blake3: "a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102a3f0c2e4b6d89102"
                    .to_string(),
                export_format_version: "3.1.0".to_string(),
                exported_theorem_roots: Vec::new(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: crate::pcc_elf::PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: crate::pcc_elf::PINNED_NANODA_435_SHA256.to_string(),
            }),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let receipt_json = serde_json::to_string(&receipt).unwrap();
        let report = crate::pcc_report::build_coverage_report_with_authority(
            &elf,
            &[receipt_json.as_str()],
            false,
            crate::pcc_report::StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("strict v2 coverage report from real depth-3 StoreWorld resolver");

        let expected_ranges = vec![
            crate::pcc_report::VaddrRange {
                vaddr_start: base,
                vaddr_end: base + 131,
            },
            crate::pcc_report::VaddrRange {
                vaddr_start: base + 144,
                vaddr_end: base + 407,
            },
            crate::pcc_report::VaddrRange {
                vaddr_start: base + 416,
                vaddr_end: base + 906,
            },
        ];
        assert_eq!(report.schema, crate::pcc_report::PCC_COVERAGE_REPORT_SCHEMA);
        assert_eq!(report.total_exec_bytes, 906);
        assert_eq!(
            report.verified_functions[0].verified_code_ranges,
            expected_ranges
        );
        assert_eq!(report.merged_verified_ranges, expected_ranges);
        assert_eq!(report.verified_exec_bytes, 884);
        assert_eq!(report.unverified_text_bytes, 22);
        crate::pcc_report::check_coverage_gate(&report, &report)
            .expect("real depth-3 StoreWorld v2 coverage report passes gate");

        // R30 P2-B negative control: empty `call_sites` on non-empty `callees` MUST fail closed!
        let mut empty_sites_receipt = receipt.clone();
        empty_sites_receipt.call_sites.clear();
        let err_empty_sites = crate::pcc_report::build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&empty_sites_receipt).unwrap().as_str()],
            false,
            crate::pcc_report::StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("empty call_sites with non-empty callees MUST fail closed");
        assert_eq!(err_empty_sites.code, "E_PCC_REPORT_CALL_SITE_MISMATCH");

        // R30 P1-F negative control: widening depth-2 child `body_subranges` to `[[0, 762)]`
        // (trying to claim 893/13 instead of 884/22 without altering any ELF byte) MUST fail closed!
        let mut widened_child_receipt = receipt.clone();
        widened_child_receipt.callees[0].body_subranges = vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: 762,
        }];
        let err_widened_child = crate::pcc_report::build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&widened_child_receipt).unwrap().as_str()],
            false,
            crate::pcc_report::StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("widened child body_subranges MUST fail closed against pinned store");
        assert_eq!(
            err_widened_child.code,
            "E_PCC_REPORT_CHILD_LAYOUT_MISMATCH"
        );

        // R30 P1-F negative control: widening outer `caller_len` from 131 to 144 MUST fail closed!
        let mut widened_outer_receipt = receipt.clone();
        widened_outer_receipt.caller_len = 144;
        let err_widened_outer = crate::pcc_report::build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&widened_outer_receipt).unwrap().as_str()],
            false,
            crate::pcc_report::StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("widened outer caller_len MUST fail closed against pinned store");
        assert_eq!(err_widened_outer.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        // R30 P1-F negative control: submitting depth-3 without a pinned store MUST fail closed!
        let err_unpinned = crate::pcc_report::build_coverage_report_with_policy(
            &elf,
            &[receipt_json.as_str()],
            false,
            crate::pcc_report::StoreWorldCoveragePolicy::StrictMatchElf,
        )
        .expect_err("depth-3 composite receipt with builtins_only() MUST fail closed");
        assert_eq!(err_unpinned.code, "E_PCC_REPORT_UNPINNED_CHILD_LAYOUT");

        // R31 P1-1 negative control: forging `callees: []`, `call_sites: []`, `caller_len == 906`
        // on the real depth-3 StoreWorld receipt MUST fail closed against the real pinned store!
        let mut forged_empty_callees = receipt.clone();
        forged_empty_callees.callees.clear();
        forged_empty_callees.call_sites.clear();
        forged_empty_callees.caller_len = 906;
        let err_forged_empty = crate::pcc_report::build_coverage_report_with_authority(
            &elf,
            &[serde_json::to_string(&forged_empty_callees).unwrap().as_str()],
            false,
            crate::pcc_report::StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect_err("forged callees=[] on real depth-3 StoreWorld receipt MUST fail closed");
        assert_eq!(err_forged_empty.code, "E_PCC_REPORT_LAYOUT_MISMATCH");

        // Negative controls: empty/missing `body_subranges` MUST fail closed unconditionally!
        let mut empty_callee = d3_verified_callees[0].clone();
        empty_callee.body_subranges.clear();
        let err_comp = compute_store_world_body_subranges(131, 906, &[empty_callee])
            .expect_err("compute_store_world_body_subranges MUST reject empty body_subranges");
        assert_eq!(err_comp.code, "E_PCC_SW_MISSING_BODY_SUBRANGES");

        let mut empty_rec = d2_rec.clone();
        empty_rec.body_subranges.clear();
        let err_bind =
            verify_and_read_sw_callee_olean_binding_with_trust(&empty_rec, sem_b3, &strict)
                .expect_err("StoreWorld record with empty body_subranges MUST fail closed");
        assert_eq!(err_bind.code, "E_PCC_SW_MISSING_BODY_SUBRANGES");

        let mut rec_val = serde_json::to_value(&d2_rec).unwrap();
        rec_val
            .as_object_mut()
            .unwrap()
            .remove("body_subranges");
        assert!(
            serde_json::from_value::<StoreWorldCalleeRecord>(rec_val).is_err(),
            "StoreWorldCalleeRecord JSON omitting body_subranges MUST fail deserialization"
        );
        let mut rec_no_prog = serde_json::to_value(&d2_rec).unwrap();
        rec_no_prog.as_object_mut().unwrap().remove("program");
        assert!(
            serde_json::from_value::<StoreWorldCalleeRecord>(rec_no_prog).is_err(),
            "StoreWorldCalleeRecord JSON omitting program MUST fail deserialization"
        );
        let mut rec_no_stmt = serde_json::to_value(&d2_rec).unwrap();
        rec_no_stmt.as_object_mut().unwrap().remove("stmt_blake3");
        assert!(
            serde_json::from_value::<StoreWorldCalleeRecord>(rec_no_stmt).is_err(),
            "StoreWorldCalleeRecord JSON omitting stmt_blake3 MUST fail deserialization"
        );
    }

    #[test]
    fn r34_p1_a_builtin_store_world_authority_is_physically_disjoint_from_callable_store() {
        let sandbox = StoreWorldSandbox::create("r34_p1_a_builtin_manifest").expect("sandbox");
        let sem_b3 = PINNED_STORE_WORLD_SEMANTICS_BLAKE3;

        // 1. Attempting to publish a built-in `"wire_echo_be"` into callable
        //    `StoreWorldCalleeStore` via `publish_store_world_record` MUST fail closed with
        //    `E_SW_STORE_INVALID`!
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let dummy_ssa = r#"
@pre writable_const 0 16
fn wire_echo_be(buf.u8 %a, %b: i64) -> i64 {
  %c0 = const 0
  %v = buf.load_be.u64 %a, %c0
  ret %v
}
"#;
        let parsed_dummy = parse_store_world_ssa_with_sw_store(dummy_ssa, &reg, None)
            .expect("parse ssa");
        let mut echo_bytes = vec![0x90u8; 366];
        echo_bytes[0] = 0x55;
        echo_bytes[365] = 0xc3;
        let echo_raw = blake3::hash(&echo_bytes).to_hex().to_string();
        let echo_dom = hash_pcc_text_bytes(&echo_bytes);
        let echo_core = compute_store_world_contract_core_digest(&parsed_dummy, &echo_raw, &echo_dom);
        let echo_ids =
            CanonicalStoreWorldCalleeIds::from_identity_hashes(&echo_core, &echo_dom, sem_b3)
                .expect("canon ids");
        let olean_path = sandbox.out_olean.join("wire_echo_be.olean");
        fs::write(&olean_path, b"R34_P1_A_TEST_OLEAN").unwrap();
        let vo = VerifiedOleanBytes::from_private_sandbox_build(&olean_path).unwrap();
        let subranges =
            compute_store_world_body_subranges(echo_bytes.len(), echo_bytes.len(), &[])
                .expect("echo subranges");
        let canonical_lean = render_store_world_pcc_lean_module(
            StoreWorldProgram::WireEchoBe,
            &echo_bytes,
            &echo_bytes,
            &[],
        )
        .expect("render canonical wire_echo_be lean");
        let echo_stmt_b3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, canonical_lean.as_bytes());
        let echo_export_b3 = blake3::hash(b"r34:p1_a:echo:export").to_hex().to_string();
        let store_dir = sandbox.cwd.join("sw_store_reject_builtin");
        let err_publish_builtin = publish_store_world_record(PublishStoreWorldRecordParams {
            register_store_path: &store_dir,
            program: StoreWorldProgram::WireEchoBe.canonical_name(),
            canon_ids: &echo_ids,
            verified_olean: &vo,
            parsed: &parsed_dummy,
            linked_image_bytes: &echo_bytes,
            callee_target_offsets: Vec::new(),
            body_subranges: subranges.clone(),
            stmt_blake3: &echo_stmt_b3,
            semantics_blake3: sem_b3,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid",
            export_blake3: &echo_export_b3,
            prior_pin: &StoreWorldPriorPin::Absent,
        })
        .expect_err("built-in wire_echo_be MUST NOT be published into StoreWorldCalleeStore");
        assert_eq!(err_publish_builtin.code, "E_SW_STORE_INVALID");

        // 2. Genuine built-in `wire_echo_be` published via `publish_builtin_store_world_manifest`
        //    into a non-callable `PinnedBuiltinStoreWorldManifest` round-trips cleanly through
        //    `PinnedBuiltinStoreWorldManifest::load_pinned` + `coverage-report`!
        let manifest_path = sandbox.cwd.join("builtin-sw-manifest.json");
        let manifest_b3 = publish_builtin_store_world_manifest(
            &manifest_path,
            &ExpectedManifestPin::Absent,
            PinnedBuiltinStoreWorldEntry {
                program: StoreWorldProgram::WireEchoBe.canonical_name().to_string(),
                fn_name: "wire_echo_be".to_string(),
                code_blake3: echo_dom.clone(),
                raw_text_blake3: echo_raw.clone(),
                body_subranges: subranges,
                static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                    .expected_static_stack_bound_bytes(),
                stmt_blake3: echo_stmt_b3.clone(),
                semantics_blake3: sem_b3.to_string(),
                independent_kernel_verified: true,
                export_blake3: Some(echo_export_b3.clone()),
            },
        )
        .expect("publish built-in wire_echo_be manifest");

        let pinned_builtin = crate::pcc_report::PinnedBuiltinStoreWorldManifest::load_pinned(
            &manifest_path,
            &manifest_b3,
        )
        .expect("load pinned built-in StoreWorld manifest");
        let authority = crate::pcc_report::PinnedLayoutAuthority::builtins_only()
            .with_builtin_sw_manifest(Some(pinned_builtin));

        let elf = {
            let phoff = 64u64;
            let phentsize = 56u16;
            let phnum = 2u16;
            let mut buf = vec![0u8; 0x1000 + echo_bytes.len()];
            buf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
            buf[4] = 2;
            buf[5] = 1;
            buf[6] = 1;
            buf[16..18].copy_from_slice(&2u16.to_le_bytes());
            buf[18..20].copy_from_slice(&62u16.to_le_bytes());
            buf[20..24].copy_from_slice(&1u32.to_le_bytes());
            buf[24..32].copy_from_slice(&0x1000u64.to_le_bytes());
            buf[32..40].copy_from_slice(&phoff.to_le_bytes());
            buf[52..54].copy_from_slice(&64u16.to_le_bytes());
            buf[54..56].copy_from_slice(&phentsize.to_le_bytes());
            buf[56..58].copy_from_slice(&phnum.to_le_bytes());
            let phdrs: [(u32, u32, u64, u64, u64); 2] = [
                (1, 4, 0, 0, 0x200),
                (1, 4 | 1, 0x1000, 0x1000, echo_bytes.len() as u64),
            ];
            for (i, (pt, pf, off, va, sz)) in phdrs.into_iter().enumerate() {
                let b = (phoff as usize) + i * (phentsize as usize);
                buf[b..b + 4].copy_from_slice(&pt.to_le_bytes());
                buf[b + 4..b + 8].copy_from_slice(&pf.to_le_bytes());
                buf[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
                buf[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
                buf[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
                buf[b + 32..b + 40].copy_from_slice(&sz.to_le_bytes());
                buf[b + 40..b + 48].copy_from_slice(&sz.to_le_bytes());
                buf[b + 48..b + 56].copy_from_slice(&0x1000u64.to_le_bytes());
            }
            buf[0x1000..0x1000 + echo_bytes.len()].copy_from_slice(&echo_bytes);
            buf
        };
        let elf_b3 = blake3::hash(&elf).to_hex().to_string();
        let receipt = VerifyStoreWorldPccReceipt {
            schema: PCC_STORE_WORLD_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            program: "wire_echo_be".to_string(),
            fn_name: "wire_echo_be".to_string(),
            ssa_blake3: None,
            stmt_blake3: echo_stmt_b3,
            semantics_blake3: sem_b3.to_string(),
            elf_blake3: elf_b3,
            extraction_mode: Some(StoreWorldExtractionMode::StaticPvhVaddr),
            caller_len: echo_bytes.len(),
            linked_text_len: echo_bytes.len(),
            frame_bytes: StoreWorldProgram::WireEchoBe.expected_frame_bytes(),
            static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                .expected_static_stack_bound_bytes(),
            linked_text_blake3: echo_dom,
            raw_linked_text_blake3: echo_raw,
            verified_linked_text_hex: bytes_to_hex(&echo_bytes),
            vaddr_start: 0x1000,
            vaddr_end: 0x1000 + echo_bytes.len() as u64,
            callees: Vec::new(),
            call_sites: Vec::new(),
            transitive_isa_required: Vec::new(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            lean_ms: 15,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            inclusive_resource_verified: true,
            entry_pre_nonvacuous_verified: true,
            base_olean_pins: BTreeMap::new(),
            authenticated_base_olean_pins: None,
            independent_kernel_recheck: Some(StoreWorldIndependentKernelReport {
                nanoda_passed: true,
                nanoda_ms: 10,
                nanoda_declarations_checked: 2048,
                nanoda_stack_size_bytes: STORE_WORLD_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 12,
                leanchecker_paranoid_sha256:
                    crate::pcc_elf::PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
                leanexport_ms: 5,
                exported_bytes: 8192,
                export_blake3: echo_export_b3,
                export_format_version: "3.1.0".to_string(),
                exported_theorem_roots: Vec::new(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: crate::pcc_elf::PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: crate::pcc_elf::PINNED_NANODA_435_SHA256.to_string(),
            }),
            builtin_manifest_blake3: None,
            base_cert_blake3: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let receipt_json = serde_json::to_string(&receipt).unwrap();
        let report = crate::pcc_report::build_coverage_report_with_authority(
            &elf,
            &[receipt_json.as_str()],
            true,
            crate::pcc_report::StoreWorldCoveragePolicy::StrictMatchElf,
            &authority,
        )
        .expect("built-in wire_echo_be published via publish_builtin_store_world_manifest must round-trip cleanly");
        assert!(report.provenance_verified);
        assert_eq!(report.verified_exec_bytes, echo_bytes.len() as u64);
        assert_eq!(report.unverified_text_bytes, 0);
        assert_eq!(report.verified_functions.len(), 1);
        assert_eq!(report.verified_functions[0].fn_name, "wire_echo_be");
        assert!(report.verified_functions[0].independent_kernel_verified);
    }

    #[test]
    fn r34_p2_5_store_world_stmt_blake3_invariant_across_register_store_mode_and_digest_binds_export()
    {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre writable_const 0 16
fn sw_p2_5_fn(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
        let parsed = parse_store_world_ssa_with_sw_store(src, &reg, None).expect("parse sw ssa");
        let bytes = vec![0x55, 0x48, 0x89, 0xe5, 0x90, 0x5d, 0xc3];
        let raw_h = blake3::hash(&bytes).to_hex().to_string();
        let raw_hex = Blake3Hex::parse(&raw_h).unwrap();
        let dom_h = hash_pcc_text_bytes(&bytes);
        let core_d = compute_store_world_contract_core_digest(&parsed, &raw_h, &dom_h);
        let canon_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(
            &core_d,
            &dom_h,
            PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
        )
        .expect("canon ids");

        let (plain_lean, plain_stmt, _) = render_store_world_ssa_pcc_lean_and_canonical_stmt(
            &parsed,
            &bytes,
            &bytes,
            &[],
            &BTreeMap::new(),
            None,
            None,
        )
        .expect("render plain sw lean");
        let (reg_lean, reg_stmt, _) = render_store_world_ssa_pcc_lean_and_canonical_stmt(
            &parsed,
            &bytes,
            &bytes,
            &[],
            &BTreeMap::new(),
            None,
            Some((&canon_ids, &raw_hex)),
        )
        .expect("render register-store sw lean");

        assert_ne!(
            plain_lean, reg_lean,
            "register-store StoreWorld Lean module appends lifted export declarations"
        );
        assert!(reg_lean.contains("store_world_to_callee_contract"));
        assert!(!plain_lean.contains("store_world_to_callee_contract"));
        assert_eq!(
            plain_stmt, reg_stmt,
            "R34 P2-5: StoreWorld stmt_blake3 with register_store: None MUST equal stmt_blake3 with register_store: Some(...)"
        );

        // Also assert `compute_store_world_callee_contract_digest` commits `export_blake3` (`R34 P1-B`).
        let mut rec = StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: parsed.depth(),
                lean_module: canon_ids.lean_module().to_string(),
                lean_callee_fn: canon_ids.lean_callee_fn().to_string(),
                lean_contract_theorem: canon_ids.lean_contract_theorem().to_string(),
                lean_frame_theorem: canon_ids.lean_frame_theorem().to_string(),
                lean_resource_theorem: canon_ids.lean_resource_theorem().to_string(),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets: Vec::new(),
                parsed_prog: Box::new(parsed.clone()),
            },
            program: format!("ssa:{}", parsed.fn_name()),
            canonical_name: parsed.fn_name().to_string(),
            depth: parsed.depth(),
            arity: parsed.arity(),
            frame_bytes: parsed.frame_bytes(),
            static_stack_bytes: parsed.static_stack_bound_bytes(),
            isa_required: parsed.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(parsed.ssa_blake3()).unwrap(),
            stmt_blake3: plain_stmt,
            raw_text_blake3: raw_hex,
            text_blake3: Blake3Hex::parse(&dom_h).unwrap(),
            text_bytes: bytes.clone(),
            text_hex: bytes_to_hex(&bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes.len() as u64,
            }],
            entry_pre: parsed.entry_pre().clone(),
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"sw-export-x").to_hex().to_string()),
            semantics_closure_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            dependency_sw_hashes: Vec::new(),
        };
        let d_x = compute_store_world_callee_contract_digest(&rec).expect("digest X");
        rec.export_blake3 = Some(blake3::hash(b"sw-export-y").to_hex().to_string());
        let d_y = compute_store_world_callee_contract_digest(&rec).expect("digest Y");
        assert_ne!(
            d_x, d_y,
            "compute_store_world_callee_contract_digest MUST cryptographically bind export_blake3"
        );
    }

    #[test]
    fn r35_p1_1_builtin_sw_manifest_predecessor_pin_and_chaining() {
        let sandbox = StoreWorldSandbox::create("r35_p1_1_builtin_pin").expect("sandbox");
        let manifest_path = sandbox.cwd.join("builtin-sw-manifest.json");

        // 1. Unpaired flags fail closed with `E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED`
        //    (both via gate helper AND via `run_verify_store_world_pcc`!).
        assert_eq!(
            validate_builtin_sw_manifest_write_gate(Some(&manifest_path), None)
                .expect_err("write path without pin must fail")
                .code,
            "E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED"
        );
        assert_eq!(
            validate_builtin_sw_manifest_write_gate(None, Some("absent"))
                .expect_err("pin without write path must fail")
                .code,
            "E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED"
        );
        let unpaired_args = VerifyStoreWorldPccArgs {
            spec: StoreWorldVerifySpec::Builtin(StoreWorldProgram::WireEchoBe),
            elf_path: sandbox.cwd.join("nonexistent.elf"),
            witness_path: sandbox.cwd.join("nonexistent.witness.json"),
            elf_symbol: None,
            vaddr: None,
            proof_dir: PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../verification/gpu-lower/proofs"),
            lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
            olean_dir: None,
            certified_base_cache: None,
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            allow_unpinned_callee_store: false,
            register_store: None,
            expected_dest_store_blake3: None,
            write_builtin_manifest: Some(manifest_path.clone()),
            expected_builtin_sw_manifest_blake3: None,
            independent_kernel: false,
            timeout_ms: 10_000,
            trust: LeanTrustOptions::default(),
        };
        assert_eq!(
            run_verify_store_world_pcc(&unpaired_args)
                .expect_err("unpaired write_builtin_manifest must fail preflight")
                .code,
            "E_PCC_BUILTIN_MANIFEST_PIN_REQUIRED"
        );

        let echo_bytes = [0x48u8, 0x31, 0xc0, 0xc3];
        let kv_bytes = [0x48u8, 0xc7, 0xc0, 0x01, 0x00, 0x00, 0x00, 0xc3];
        let entry1 = PinnedBuiltinStoreWorldEntry {
            program: StoreWorldProgram::WireEchoBe.canonical_name().to_string(),
            fn_name: "wire_echo_be".to_string(),
            code_blake3: hash_pcc_text_bytes(&echo_bytes),
            raw_text_blake3: blake3::hash(&echo_bytes).to_hex().to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: echo_bytes.len() as u64,
            }],
            static_stack_bound_bytes: StoreWorldProgram::WireEchoBe
                .expected_static_stack_bound_bytes(),
            stmt_blake3: blake3::hash(b"r35:p1_1:echo:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            independent_kernel_verified: true,
            export_blake3: Some(blake3::hash(b"r35:p1_1:echo:exp").to_hex().to_string()),
        };
        let entry2 = PinnedBuiltinStoreWorldEntry {
            program: StoreWorldProgram::KvWireTx.canonical_name().to_string(),
            fn_name: "kv_wire_tx".to_string(),
            code_blake3: hash_pcc_text_bytes(&kv_bytes),
            raw_text_blake3: blake3::hash(&kv_bytes).to_hex().to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: kv_bytes.len() as u64,
            }],
            static_stack_bound_bytes: StoreWorldProgram::KvWireTx
                .expected_static_stack_bound_bytes(),
            stmt_blake3: blake3::hash(b"r35:p1_1:kv:stmt").to_hex().to_string(),
            semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            independent_kernel_verified: true,
            export_blake3: Some(blake3::hash(b"r35:p1_1:kv:exp").to_hex().to_string()),
        };
        let wrong_hex = Blake3Hex::parse(&blake3::hash(b"r35:p1_1:wrong").to_hex()).unwrap();

        // 2. Digest pin on absent destination fails closed (`E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH`).
        assert_eq!(
            publish_builtin_store_world_manifest_for_test(
                &manifest_path,
                &ExpectedManifestPin::Digest(wrong_hex.clone()),
                entry1.clone(),
            )
            .expect_err("digest pin on absent file must fail")
            .code,
            "E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH"
        );

        // 3. `absent` -> `<pin1>` succeeds and matches raw file BLAKE3.
        let pin1 = publish_builtin_store_world_manifest_for_test(
            &manifest_path,
            &ExpectedManifestPin::Absent,
            entry1,
        )
        .expect("absent -> pin1 succeeds");
        let disk1 = blake3::hash(&fs::read(&manifest_path).unwrap())
            .to_hex()
            .to_string();
        assert_eq!(pin1, disk1);

        // 4. `absent` on existing file fails closed (`E_PCC_BUILTIN_MANIFEST_UNEXPECTED_EXISTING`).
        assert_eq!(
            publish_builtin_store_world_manifest_for_test(
                &manifest_path,
                &ExpectedManifestPin::Absent,
                entry2.clone(),
            )
            .expect_err("absent on existing manifest must fail")
            .code,
            "E_PCC_BUILTIN_MANIFEST_UNEXPECTED_EXISTING"
        );

        // 5. Wrong prior digest fails closed (`E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH`).
        assert_eq!(
            publish_builtin_store_world_manifest_for_test(
                &manifest_path,
                &ExpectedManifestPin::Digest(wrong_hex),
                entry2.clone(),
            )
            .expect_err("wrong prior pin must fail")
            .code,
            "E_PCC_BUILTIN_MANIFEST_PIN_MISMATCH"
        );

        // 6. `<pin1>` -> `<pin2>` chains cleanly and authenticates via `load_pinned`!
        let pin1_hex = Blake3Hex::parse(&pin1).unwrap();
        let pin2 = publish_builtin_store_world_manifest_for_test(
            &manifest_path,
            &ExpectedManifestPin::Digest(pin1_hex),
            entry2,
        )
        .expect("pin1 -> pin2 succeeds");
        let disk2 = blake3::hash(&fs::read(&manifest_path).unwrap())
            .to_hex()
            .to_string();
        assert_eq!(pin2, disk2);
        assert_ne!(pin1, pin2);

        let loaded = crate::pcc_report::PinnedBuiltinStoreWorldManifest::load_pinned(
            &manifest_path,
            &pin2,
        )
        .expect("chained built-in SW manifest loads cleanly");
        assert_eq!(loaded.entries().len(), 2);
    }

    #[test]
    fn r35_p2_2_rejects_aliased_builtin_manifest_destinations_preserving_predecessor() {
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-r35-p2-2-sw-alias-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        let sub = tmp.join("sub");
        fs::create_dir_all(&sub).unwrap();

        let manifest_path = tmp.join("builtin-sw-manifest.json");
        let pred_bytes = br#"{"schema":"noble-pcc-builtin-sw-manifest/v1","entries":[]}"#;
        fs::write(&manifest_path, pred_bytes).unwrap();
        let pred_pin = blake3::hash(pred_bytes).to_hex().to_string();

        // 1. Direct `--write-builtin-manifest` vs `--out` alias checks
        assert_eq!(
            reject_aliased_builtin_manifest_output_path(&manifest_path, &manifest_path)
                .expect_err("identical manifest and receipt out path MUST fail closed")
                .code,
            "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS"
        );
        let dotdot_out = sub.join("..").join("builtin-sw-manifest.json");
        assert_eq!(
            reject_aliased_builtin_manifest_output_path(&manifest_path, &dotdot_out)
                .expect_err("dot-dot aliased receipt out path MUST fail closed")
                .code,
            "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS"
        );

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;
            let sym_out = tmp.join("out-symlink.json");
            symlink(&manifest_path, &sym_out).unwrap();
            assert_eq!(
                reject_aliased_builtin_manifest_output_path(&manifest_path, &sym_out)
                    .expect_err("symlinked receipt out path MUST fail closed")
                    .code,
                "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS"
            );
            let dir_link = tmp.join("dir-link");
            symlink(&tmp, &dir_link).unwrap();
            assert_eq!(
                reject_aliased_builtin_manifest_output_path(
                    &manifest_path,
                    &dir_link.join("builtin-sw-manifest.json"),
                )
                .expect_err("symlinked parent dir MUST fail closed")
                .code,
                "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS"
            );
        }

        // 2. End-to-end preflight rejection in `run_verify_store_world_pcc_with_registration`
        //    when `--write-builtin-manifest` aliases `--witness`, `--elf`, or `--callee-store`,
        //    leaving the predecessor manifest bytes completely untouched!
        let make_args = |elf: PathBuf, witness: PathBuf, callee_store: Option<PathBuf>| {
            VerifyStoreWorldPccArgs {
                spec: StoreWorldVerifySpec::Builtin(StoreWorldProgram::WireEchoBe),
                elf_path: elf,
                witness_path: witness,
                elf_symbol: Some("wire_echo_be".to_string()),
                vaddr: None,
                proof_dir: tmp.clone(),
                lean_bin: PathBuf::from(crate::pcc_elf::DEFAULT_LEAN_BIN),
                olean_dir: None,
                certified_base_cache: None,
                callee_store,
                expected_callee_store_blake3: None,
                require_pinned_store: false,
                allow_unpinned_callee_store: false,
                register_store: None,
                expected_dest_store_blake3: None,
                write_builtin_manifest: Some(manifest_path.clone()),
                expected_builtin_sw_manifest_blake3: Some(pred_pin.clone()),
                independent_kernel: false,
                timeout_ms: DEFAULT_STORE_WORLD_LEAN_TIMEOUT_MS,
                trust: LeanTrustOptions::default(),
            }
        };

        let err_witness = run_verify_store_world_pcc_with_registration(&make_args(
            tmp.join("distinct.elf"),
            dotdot_out.clone(),
            None,
        ))
        .expect_err("manifest aliasing --witness MUST fail closed");
        assert_eq!(err_witness.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
        assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

        let err_elf = run_verify_store_world_pcc_with_registration(&make_args(
            manifest_path.clone(),
            tmp.join("distinct.witness.json"),
            None,
        ))
        .expect_err("manifest aliasing --elf MUST fail closed");
        assert_eq!(err_elf.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
        assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

        let err_store = run_verify_store_world_pcc_with_registration(&make_args(
            tmp.join("distinct.elf"),
            tmp.join("distinct.witness.json"),
            Some(manifest_path.clone()),
        ))
        .expect_err("manifest aliasing --callee-store MUST fail closed");
        assert_eq!(err_store.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");
        assert_eq!(fs::read(&manifest_path).unwrap(), pred_bytes);

        // 3. Distinct paths pass cleanly
        reject_aliased_builtin_manifest_output_path(
            &manifest_path,
            &tmp.join("distinct-receipt.json"),
        )
        .expect("distinct builtin manifest & receipt paths must pass");

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r37_p2_1_posix_filesystem_order_path_resolution_rejects_symlink_dotdot_and_deep_chains() {
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-r37-p2-1-sw-posix-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        let dir_a_b = tmp.join("a").join("b");
        let dir_x = tmp.join("x");
        fs::create_dir_all(&dir_a_b).unwrap();
        fs::create_dir_all(&dir_x).unwrap();

        let absent_receipt = tmp.join("a").join("absent-manifest.json");

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            // (a) Absent manifest via symlinked ancestor + `..` aliasing absent receipt `--out`:
            //     `tmp/x/link_to_b/../absent-manifest.json` where `link_to_b -> ../a/b`.
            //     Lexical normalization before symlink resolution would wrongly produce
            //     `tmp/x/absent-manifest.json` != `tmp/a/absent-manifest.json`!
            //     Strict POSIX left-to-right resolution resolves `link_to_b` FIRST -> `tmp/a/b`,
            //     then `..` -> `tmp/a/absent-manifest.json` == `absent_receipt`!
            let link_to_b = dir_x.join("link_to_b");
            symlink(Path::new("../a/b"), &link_to_b).unwrap();
            let symlink_dotdot_manifest = link_to_b.join("..").join("absent-manifest.json");
            let err_alias = reject_aliased_builtin_manifest_output_path(
                &symlink_dotdot_manifest,
                &absent_receipt,
            )
            .expect_err("absent manifest with symlinked ancestor + `..` aliasing receipt MUST fail closed");
            assert_eq!(err_alias.code, "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS");

            // (b) >40-hop dangling symlink chain (41 hops) -> `E_PCC_MANIFEST_PATH_UNRESOLVABLE`!
            let chain_dir = tmp.join("chain41");
            fs::create_dir_all(&chain_dir).unwrap();
            let leaf_target = chain_dir.join("absent-final-target.json");
            for i in (0..41usize).rev() {
                let link_path = chain_dir.join(format!("hop_{i:02}"));
                let next_target = if i == 40 {
                    leaf_target.clone()
                } else {
                    chain_dir.join(format!("hop_{:02}", i + 1))
                };
                symlink(&next_target, &link_path).unwrap();
            }
            let err_chain41 = reject_aliased_builtin_manifest_output_path(
                &chain_dir.join("hop_00"),
                &tmp.join("a").join("other.json"),
            )
            .expect_err("41-hop dangling symlink chain (>40 MAXSYMLINKS) MUST fail closed");
            assert_eq!(err_chain41.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");

            // Exact boundary: 40 hops (`hop_01 -> ... -> hop_40 -> absent-final-target.json`)
            // resolves cleanly to `absent-final-target.json`, catching aliases to it AND allowing
            // distinct targets!
            assert_eq!(
                reject_aliased_builtin_manifest_output_path(
                    &chain_dir.join("hop_01"),
                    &leaf_target,
                )
                .expect_err("40-hop dangling chain aliasing final target MUST be caught")
                .code,
                "E_PCC_MANIFEST_RECEIPT_PATH_ALIAS"
            );
            reject_aliased_builtin_manifest_output_path(
                &chain_dir.join("hop_01"),
                &tmp.join("a").join("other.json"),
            )
            .expect("40-hop dangling chain to distinct target must pass");

            // (c) Symlink loop (`loop_a <-> loop_b`) -> `E_PCC_MANIFEST_PATH_UNRESOLVABLE`!
            let loop_a = tmp.join("loop_a");
            let loop_b = tmp.join("loop_b");
            symlink(&loop_b, &loop_a).unwrap();
            symlink(&loop_a, &loop_b).unwrap();
            assert_eq!(
                reject_aliased_builtin_manifest_output_path(&loop_a, &absent_receipt)
                    .expect_err("symlink loop MUST fail closed")
                    .code,
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE"
            );
        }

        // (d) Missing intermediate parent directory -> `E_PCC_MANIFEST_PATH_UNRESOLVABLE`!
        let missing_parent = tmp.join("no_such_parent").join("manifest.json");
        assert_eq!(
            reject_aliased_builtin_manifest_output_path(&missing_parent, &absent_receipt)
                .expect_err("missing intermediate parent dir MUST fail closed")
                .code,
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE"
        );
        let missing_parent_dotdot = tmp.join("no_such_parent").join("..").join("a").join("absent-manifest.json");
        assert_eq!(
            reject_aliased_builtin_manifest_output_path(&missing_parent_dotdot, &absent_receipt)
                .expect_err("`..` through missing parent dir MUST fail closed")
                .code,
            "E_PCC_MANIFEST_PATH_UNRESOLVABLE"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r37_p2_1_store_world_rejects_terminal_dir_semantics_and_dir_symlinks() {
        let tmp = std::env::temp_dir().join(format!(
            "noble-pcc-r37-p2-1-sw-term-dir-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp);
        let sub_dir = tmp.join("sub");
        fs::create_dir_all(&sub_dir).unwrap();

        let file = tmp.join("sw-manifest.json");
        fs::write(&file, b"{}").unwrap();
        let distinct = tmp.join("other-receipt.json");

        // Raw paths ending with `/`, `/.`, `/..`, or bare `.` / `..` MUST fail closed with
        // `E_PCC_MANIFEST_PATH_UNRESOLVABLE` (never stripped by `Path::components()`).
        for bad in [
            PathBuf::from(format!("{}/", file.display())),
            PathBuf::from(format!("{}/.", file.display())),
            PathBuf::from(format!("{}/..", file.display())),
            PathBuf::from(format!("{}/", sub_dir.display())),
            PathBuf::from(format!("{}/.", sub_dir.display())),
            PathBuf::from("."),
            PathBuf::from(".."),
            PathBuf::from("/"),
            sub_dir.clone(),
        ] {
            let err = reject_aliased_builtin_manifest_output_path(&bad, &distinct).expect_err(
                &format!("path `{}` with directory semantics MUST fail closed", bad.display()),
            );
            assert_eq!(err.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");
        }

        #[cfg(unix)]
        {
            use std::os::unix::fs::symlink;

            let sym_slash = tmp.join("sym_to_file_slash");
            let sym_dot = tmp.join("sym_to_file_dot");
            let sym_bare_dot = tmp.join("sym_to_dot");
            let sym_dir = tmp.join("sym_to_dir");
            symlink(PathBuf::from(format!("{}/", file.display())), &sym_slash).unwrap();
            symlink(PathBuf::from(format!("{}/.", file.display())), &sym_dot).unwrap();
            symlink(Path::new("."), &sym_bare_dot).unwrap();
            symlink(&sub_dir, &sym_dir).unwrap();

            for bad_sym in [&sym_slash, &sym_dot, &sym_bare_dot, &sym_dir] {
                let err = reject_aliased_builtin_manifest_output_path(bad_sym, &distinct)
                    .expect_err(&format!(
                        "terminal symlink `{}` pointing to dir-semantics target MUST fail closed",
                        bad_sym.display()
                    ));
                assert_eq!(err.code, "E_PCC_MANIFEST_PATH_UNRESOLVABLE");
            }

            // Intermediate symlink pointing to `file/` followed by child or `..` MUST fail closed!
            assert_eq!(
                reject_aliased_builtin_manifest_output_path(&sym_slash.join("child"), &distinct)
                    .expect_err("intermediate symlink to `file/` + child MUST fail closed")
                    .code,
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE"
            );
            assert_eq!(
                reject_aliased_builtin_manifest_output_path(
                    &sym_slash.join("..").join("x.json"),
                    &distinct
                )
                .expect_err("intermediate symlink to `file/` + `..` MUST fail closed")
                .code,
                "E_PCC_MANIFEST_PATH_UNRESOLVABLE"
            );

            // Positive control: intermediate symlink pointing to `sub/` + file resolves cleanly!
            let sym_dir_slash = tmp.join("sym_to_dir_slash");
            symlink(PathBuf::from(format!("{}/", sub_dir.display())), &sym_dir_slash).unwrap();
            reject_aliased_builtin_manifest_output_path(&sym_dir_slash.join("ok.json"), &distinct)
                .expect("intermediate symlink to real directory with trailing `/` + file must pass");
        }

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn r3_certified_base_cache_roundtrip_and_fail_closed_tamper_controls() {
        use crate::pcc_elf::{
            PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256,
            PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_SHA256,
            PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
        };

        let tmp = std::env::temp_dir().join(format!(
            "noble_sw_base_cert_test_{}_{}",
            std::process::id(),
            STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&tmp);
        let cache_dir = tmp.join("cache");
        let oleans_dir = cache_dir.join(SW_BASE_CERT_OLEANS_SUBDIR);
        fs::create_dir_all(&oleans_dir).unwrap();

        let toolchain = VerifiedLeanToolchain {
            lean_bin: PathBuf::from("/nix/store/fake/bin/lean"),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_path: None,
            libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.to_string(),
            libinit_shared_path: None,
            libinit_shared_sha256: "0".repeat(64),
            nix_store_anchored: true,
        };
        let ind_tools = VerifiedIndependentKernelTools {
            leanexport_bin: PathBuf::from("/nix/store/fake/bin/leanexport"),
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
            nanoda_bin: PathBuf::from("/nix/store/fake/bin/nanoda_bin"),
            nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
            con_ron_bin: PathBuf::from("/nix/store/fake/bin/con-ron"),
            con_ron_sha256: PINNED_CON_RON_435_SHA256.to_string(),
            leanchecker_paranoid_bin: PathBuf::from("/nix/store/fake/bin/leanchecker-paranoid"),
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
        };
        let trust = LeanTrustOptions::default();

        // 0. Missing cache dir -> E_PCC_BASE_CACHE_MISSING
        let missing_dir = tmp.join("does_not_exist");
        let err_missing_dir = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &missing_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("nonexistent cache dir must fail closed");
        assert_eq!(err_missing_dir.code, "E_PCC_BASE_CACHE_MISSING");

        // Missing sw-base-cert.json -> E_PCC_BASE_CACHE_MISSING
        let err_missing_cert = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("missing sw-base-cert.json must fail closed");
        assert_eq!(err_missing_cert.code, "E_PCC_BASE_CACHE_MISSING");

        // Populate synthetic 10-module `.olean` closure + valid `sw-base-cert.json`.
        let mut olean_blake3 = BTreeMap::new();
        for &m in STORE_WORLD_LEAN_MODULES {
            let payload = format!("OLEAN_BYTES::{m}::v1").into_bytes();
            let digest = blake3::hash(&payload).to_hex().to_string();
            fs::write(oleans_dir.join(format!("{m}.olean")), &payload).unwrap();
            olean_blake3.insert(m.to_string(), digest);
        }

        let make_valid_cert = |sem: &str| -> StoreWorldBaseCert {
            let mut c = StoreWorldBaseCert {
                schema: SW_BASE_CERT_SCHEMA.to_string(),
                semantics_blake3: sem.to_string(),
                olean_blake3: olean_blake3.clone(),
                lean_sha256: toolchain.lean_binary_sha256.clone(),
                libleanshared_sha256: toolchain.libleanshared_sha256.clone(),
                leanexport_sha256: ind_tools.leanexport_sha256.clone(),
                nanoda_sha256: ind_tools.nanoda_sha256.clone(),
                leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256.clone(),
                paranoid_verified: true,
                nanoda_8mb_verified: true,
                nanoda_stack_size_bytes: STORE_WORLD_NANODA_STACK_BYTES,
                nanoda_decl_count: 5123,
                paranoid_elapsed_ms: 214_500,
                nanoda_elapsed_ms: 4_300,
                leanexport_elapsed_ms: 2_100,
                export_blake3: blake3::hash(b"sw-base-export").to_hex().to_string(),
                axioms: vec![
                    "propext".to_string(),
                    "Classical.choice".to_string(),
                    "Quot.sound".to_string(),
                ],
                cert_blake3: String::new(),
            };
            c.cert_blake3 = compute_sw_base_cert_blake3(&c);
            c
        };

        let cert_path = cache_dir.join(SW_BASE_CERT_FILENAME);
        let valid_cert = make_valid_cert(PINNED_STORE_WORLD_SEMANTICS_BLAKE3);
        let valid_json = serde_json::to_string_pretty(&valid_cert).unwrap();
        fs::write(&cert_path, &valid_json).unwrap();

        // 1. Valid round-trip succeeds and binds all 10 verified `.olean`s + `cert_blake3`.
        let auth = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect("valid certified base cache must authenticate");
        assert_eq!(auth.cert_blake3(), valid_cert.cert_blake3);
        assert_eq!(auth.verified_oleans().len(), STORE_WORLD_LEAN_MODULES.len());
        assert_eq!(
            auth.verified_oleans()["X86_64StoreWorldSem"].blake3(),
            valid_cert.olean_blake3["X86_64StoreWorldSem"]
        );

        // 2. 1-bit tamper in `sw-base-cert.json` -> E_PCC_BASE_CACHE_TAMPERED
        let tampered_json = valid_json.replace("214500", "214501");
        assert_ne!(tampered_json, valid_json);
        fs::write(&cert_path, &tampered_json).unwrap();
        let err_tamper = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("1-bit tampered sw-base-cert.json must fail closed");
        assert_eq!(err_tamper.code, "E_PCC_BASE_CACHE_TAMPERED");

        // 2b. Re-signed cert with `paranoid_verified: false` or forbidden axiom -> E_PCC_BASE_CACHE_TAMPERED
        let mut unverified_cert = make_valid_cert(PINNED_STORE_WORLD_SEMANTICS_BLAKE3);
        unverified_cert.paranoid_verified = false;
        unverified_cert.cert_blake3 = compute_sw_base_cert_blake3(&unverified_cert);
        fs::write(&cert_path, serde_json::to_string_pretty(&unverified_cert).unwrap()).unwrap();
        let err_unver = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("paranoid_verified=false must fail closed");
        assert_eq!(err_unver.code, "E_PCC_BASE_CACHE_TAMPERED");

        let mut sorry_cert = make_valid_cert(PINNED_STORE_WORLD_SEMANTICS_BLAKE3);
        sorry_cert.axioms.push("sorryAx".to_string());
        sorry_cert.cert_blake3 = compute_sw_base_cert_blake3(&sorry_cert);
        fs::write(&cert_path, serde_json::to_string_pretty(&sorry_cert).unwrap()).unwrap();
        let err_sorry = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("sorryAx in cert must fail closed");
        assert_eq!(err_sorry.code, "E_PCC_BASE_CACHE_TAMPERED");

        // Restore valid cert before testing drift & olean mismatch.
        fs::write(&cert_path, &valid_json).unwrap();

        // 3. Semantics drift -> E_PCC_BASE_CACHE_SEMANTICS_DRIFT
        let drifted_sem = blake3::hash(b"drifted-semantics-v2").to_hex().to_string();
        let err_sem = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: &drifted_sem,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("drifted semantics_blake3 must fail closed");
        assert_eq!(err_sem.code, "E_PCC_BASE_CACHE_SEMANTICS_DRIFT");

        // 4. Tool binary drift (each of lean, nanoda, leanchecker-paranoid) -> E_PCC_BASE_CACHE_TOOL_DRIFT
        let mut drifted_tc = toolchain.clone();
        drifted_tc.lean_binary_sha256 = "f".repeat(64);
        let err_tool_lean = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &drifted_tc,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("drifted lean sha256 must fail closed");
        assert_eq!(err_tool_lean.code, "E_PCC_BASE_CACHE_TOOL_DRIFT");

        let mut drifted_ind = ind_tools.clone();
        drifted_ind.leanchecker_paranoid_sha256 = "e".repeat(64);
        let err_tool_lc = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &drifted_ind,
            trust: &trust,
        })
        .expect_err("drifted leanchecker-paranoid sha256 must fail closed");
        assert_eq!(err_tool_lc.code, "E_PCC_BASE_CACHE_TOOL_DRIFT");

        // 5. 1-bit flip in `X86_64StoreWorldSem.olean` -> E_PCC_BASE_CACHE_OLEAN_MISMATCH
        let sw_olean_path = oleans_dir.join("X86_64StoreWorldSem.olean");
        let mut sw_bytes = fs::read(&sw_olean_path).unwrap();
        sw_bytes[0] ^= 0x01;
        fs::write(&sw_olean_path, &sw_bytes).unwrap();
        let err_olean = authenticate_store_world_base_cache(&AuthenticateBaseCacheParams {
            cache_dir: &cache_dir,
            expected_semantics_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3,
            toolchain: &toolchain,
            ind_tools: &ind_tools,
            trust: &trust,
        })
        .expect_err("1-bit flipped .olean must fail closed");
        assert_eq!(err_olean.code, "E_PCC_BASE_CACHE_OLEAN_MISMATCH");

        // 6. Honest trust_model labels across all 3 closed modes
        assert_eq!(
            compute_store_world_trust_model_for_mode(
                StoreWorldIndependentKernelMode::PinnedParanoidBase,
                true,
                true,
                true,
                &trust,
                PINNED_LEAN_435_BINARY_SHA256,
            ),
            TRUST_MODEL_PINNED_PARANOID_BASE
        );
        assert_eq!(
            compute_store_world_trust_model_for_mode(
                StoreWorldIndependentKernelMode::FullParanoid,
                true,
                true,
                true,
                &trust,
                PINNED_LEAN_435_BINARY_SHA256,
            ),
            RELEASE_TRUST_MODEL
        );
        assert_eq!(
            compute_store_world_trust_model_for_mode(
                StoreWorldIndependentKernelMode::PinnedParanoidBase,
                false,
                true,
                true,
                &trust,
                PINNED_LEAN_435_BINARY_SHA256,
            ),
            "unpinned-dev"
        );

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn store_world_release_authority_cutover_downgrades_unpinned_and_binds_approved_closure() {
        use crate::release::custody::SourceSnapshot;

        let custom_lib = LeanTrustOptions {
            expected_libleanshared_sha256: Some("d".repeat(64)),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_store_world_trust_model_for_mode(
                StoreWorldIndependentKernelMode::FullParanoid,
                true,
                true,
                true,
                &custom_lib,
                PINNED_LEAN_435_BINARY_SHA256,
            ),
            "unpinned-dev"
        );
        assert!(PinnedToolchain::verify(Path::new("/nonexistent/lean"), &custom_lib).is_err());

        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
        let sandbox = StoreWorldSandbox::create("release_cutover").expect("sandbox");
        let snap = SourceSnapshot::materialize_approved_closure(
            &sandbox.root.join("approved_sw_snap"),
            ApprovedSourceClosure::StoreWorld,
            &proof_dir,
        )
        .expect("real proof_dir must satisfy compiled-in StoreWorld 10-module source closure pin");
        assert_eq!(
            snap.source_closure_blake3_hex(),
            ApprovedSourceClosure::StoreWorld.pinned_source_closure_blake3()
        );
        let pin = ReleaseBasePin::for_approved_closure(ApprovedSourceClosure::StoreWorld)
            .expect("compiled-in StoreWorld ReleaseBasePin must exist");
        assert_eq!(
            pin.module_olean_blake3s().len(),
            STORE_WORLD_LEAN_MODULES.len()
        );

        #[cfg(unix)]
        {
            let _ = fs::set_permissions(
                sandbox.root.join("approved_sw_snap"),
                fs::Permissions::from_mode(0o700),
            );
        }
    }
}
