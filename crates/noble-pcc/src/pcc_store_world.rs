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

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes, PccElfError};

use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, extract_elf_symbol_text_with_max_bytes,
    resolve_and_verify_independent_kernel_tools, resolve_and_verify_lean_toolchain,
    resolve_private_olean_cache_root, LeanTrustOptions, MAX_PCC_LINKED_TEXT_BYTES,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBLEANSHARED_435_SHA256,
};
use crate::pcc_leaf::extract_static_pvh_vaddr_bytes;
use crate::pcc_linked::{validate_leanchecker_paranoid_output, VerifiedOleanBytes};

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
    "33d46405f34be1c0a5cfb7a56afeb7d3ecc870ae6e4c19d4bf7cf6032ab6cda6";

/// Schema tag for the base `.olean` cache sidecar manifest written by `ensure_store_world_oleans`.
pub const STORE_WORLD_BASE_OLEANS_MANIFEST_SCHEMA: &str = "noble-pcc-storeworld-base-oleans/v1";

/// Filename of the cryptographic sidecar manifest stored inside the StoreWorld base `.olean` cache dir.
pub const STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME: &str = "base-oleans-manifest.json";

/// Domain tag for authenticating `StoreWorldBaseOleansManifest`.
pub const STORE_WORLD_BASE_OLEANS_MANIFEST_DOMAIN: &str =
    "noble-pcc-storeworld-base-oleans-manifest/v1";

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
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Verified callee metadata echoed in the `StoreWorld` PCC receipt.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedStoreWorldCalleeInfo {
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

/// Independent dual-kernel recheck report (`nanoda_bin` 8 MB stack + `leanchecker-paranoid --fresh`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreWorldIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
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
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<StoreWorldIndependentKernelReport>,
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
        verified_callees.push(VerifiedStoreWorldCalleeInfo {
            callee_idx: idx,
            name: rec.canonical_name.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            target_offset: w_callee.target_offset,
            byte_len: rec.text_bytes.len(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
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
/// trusted builtin `CalleeRegistry`, and extracted loader-view ELF length.
pub fn validate_store_world_ssa_witness(
    parsed: &StoreWorldSsaProgram,
    witness: &StoreWorldWitness,
    extracted_len: usize,
) -> Result<Vec<VerifiedStoreWorldCalleeInfo>, PccElfError> {
    let expected_program = format!("ssa:{}", parsed.fn_name);
    if witness.program != expected_program {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness program `{}` disagrees with consumer-parsed `{expected_program}`",
                witness.program
            ),
        ));
    }
    if witness.fn_name != parsed.fn_name {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness fn_name `{}` disagrees with consumer-parsed `{}`",
                witness.fn_name, parsed.fn_name
            ),
        ));
    }
    if let Some(ref w_ssa) = witness.ssa_blake3 {
        if w_ssa != &parsed.ssa_blake3 {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
                format!(
                    "witness ssa_blake3 ({w_ssa}) disagrees with consumer-parsed ssa_blake3 ({})",
                    parsed.ssa_blake3
                ),
            ));
        }
    }
    if witness.frame_bytes != parsed.frame_bytes {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_STACK_BOUND_MISMATCH",
            format!(
                "witness frame_bytes ({}) disagrees with consumer-parsed frame_bytes ({})",
                witness.frame_bytes, parsed.frame_bytes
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
    if witness.callees.len() != parsed.callees.len() {
        return Err(PccElfError::new(
            "E_PCC_STORE_WORLD_WITNESS_MISMATCH",
            format!(
                "witness callee count ({}) disagrees with consumer-parsed ({})",
                witness.callees.len(),
                parsed.callees.len()
            ),
        ));
    }

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut verified_callees = Vec::with_capacity(parsed.callees.len());
    let mut prev_end = witness.caller_len;

    for (idx, (expected_callee, w_callee)) in parsed
        .callees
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
        if w_callee.name != expected_callee.canonical_name {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callees[{idx}].name = `{}` (expected `{}`)",
                    w_callee.name, expected_callee.canonical_name
                ),
            ));
        }
        let rec = reg
            .find_by_name(&expected_callee.canonical_name)
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                    format!(
                        "trusted builtin callee `{}` missing from registry",
                        expected_callee.canonical_name
                    ),
                )
            })?;
        CalleeRegistry::verify_record_integrity(rec)
            .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message))?;

        if w_callee.raw_text_blake3 != rec.raw_text_blake3
            || w_callee.ssa_blake3 != rec.ssa_blake3
            || w_callee.text_blake3 != rec.text_blake3
            || expected_callee.raw_text_blake3 != rec.raw_text_blake3
        {
            return Err(PccElfError::new(
                "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callee[{idx}] (`{}`) BLAKE3 hash disagrees with trusted store",
                    w_callee.name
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
        verified_callees.push(VerifiedStoreWorldCalleeInfo {
            callee_idx: idx,
            name: rec.canonical_name.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            target_offset: w_callee.target_offset,
            byte_len: rec.text_bytes.len(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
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

fn format_lean_byte_chunks(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[\n");
    for (ci, chunk) in bytes.chunks(STORE_WORLD_LEAN_CHUNK_BYTES).enumerate() {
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

fn render_store_world_pcc_lean_module_inner(
    parsed_defs: Option<&StoreWorldSsaProgram>,
    prog_ident: &str,
    entry_pre_ident: &str,
    static_stack: usize,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    let mut out = String::with_capacity(linked_image_bytes.len() * 6 + 4096);
    out.push_str("/- Consumer-owned hash-pinned Noble PCC verification module (`verify-store-world-pcc`). -/\n");
    out.push_str("import X86_64StoreWorldSem\n\n");
    out.push_str("open NobleMemSem\n");
    out.push_str("open X86_64MemSem\n");
    out.push_str("open X86_64Avx2Sem\n");
    out.push_str("open X86_64CallLinkSem\n");
    out.push_str("open X86_64StoreWorldSem\n\n");
    out.push_str("set_option maxRecDepth 4096\n\n");

    // 0. Optional consumer-parsed `StoreWorldProg` + `StoreWorldEntryPre` (`--ssa` mode)
    if let Some(parsed) = parsed_defs {
        out.push_str(&format!(
            "def {prog_ident} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
            parsed.num_slots, parsed.frame_bytes, parsed.ret_slot
        ));
        fmt_lean_sw_stmt(&parsed.body, &mut out, 6);
        out.push_str("\n\n");

        out.push_str(&format!("def {entry_pre_ident} : StoreWorldEntryPre where\n"));
        fmt_lean_sw_entry_pre(&parsed.entry_pre, &mut out)?;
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
    out.push_str(
        "def swLinkedCallees\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n",
    );
    let mut frame_proofs: Vec<String> = Vec::with_capacity(callees.len());
    let mut resource_proofs: Vec<String> = Vec::with_capacity(callees.len());
    for (idx, c) in callees.iter().enumerate() {
        let comma = if idx + 1 < callees.len() { "," } else { "" };
        match c.name.as_str() {
            "fnv1a_hash_u8" => {
                out.push_str(&format!(
                    "  {{ targetOff := {},\n    contract := fnv1aHashU8Contract (fnHash := \"{}\"),\n    calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,\n    execFn := execFnv1aCallee,\n    peakStackFn := execFnv1aPeakStack,\n    sound := fnv1a_hash_u8_callee_sound (fnHash := \"{}\") }}{comma}\n",
                    c.target_offset, c.raw_text_blake3, c.raw_text_blake3
                ));
                frame_proofs.push(format!("fnv1a_frame_preserving \"{}\"", c.raw_text_blake3));
                resource_proofs.push(format!(
                    "fnv1a_hash_u8_resource_sound \"{}\"",
                    c.raw_text_blake3
                ));
            }
            "bytes_eq_avx512" => {
                out.push_str(&format!(
                    "  {{ targetOff := {},\n    contract := bytesEqAvx512Contract (fnHash := \"{}\"),\n    calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,\n    execFn := execBytesEqCalleeWithVec ymmInit zmmHiInit kInit,\n    peakStackFn := execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit,\n    sound := bytes_eq_avx512_callee_sound_any_vec \"{}\" ymmInit zmmHiInit kInit }}{comma}\n",
                    c.target_offset, c.raw_text_blake3, c.raw_text_blake3
                ));
                frame_proofs.push(format!("bytesEq_frame_preserving \"{}\"", c.raw_text_blake3));
                resource_proofs.push(format!(
                    "bytes_eq_avx512_resource_sound_any_vec \"{}\" ymmInit zmmHiInit kInit",
                    c.raw_text_blake3
                ));
            }
            "rfc1071_cksum_u8" => {
                out.push_str(&format!(
                    "  {{ targetOff := {},\n    contract := rfc1071CksumU8Contract (fnHash := \"{}\"),\n    calleeBytes := X86_64CksumSem.rfc1071CksumBytes,\n    execFn := execCksumCallee,\n    peakStackFn := execCksumPeakStack,\n    sound := rfc1071_cksum_u8_callee_sound (fnHash := \"{}\") }}{comma}\n",
                    c.target_offset, c.raw_text_blake3, c.raw_text_blake3
                ));
                frame_proofs.push(format!("rfc1071_frame_preserving \"{}\"", c.raw_text_blake3));
                resource_proofs.push(format!(
                    "rfc1071_cksum_u8_resource_sound \"{}\"",
                    c.raw_text_blake3
                ));
            }
            other => {
                return Err(PccElfError::new(
                    "E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH",
                    format!("unsupported StoreWorld callee `{other}`"),
                ));
            }
        }
    }
    out.push_str("]\n\n");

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
    out.push_str(&format!(
        "theorem sw_check_safe\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20checkStoreWorldSafe {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} = true := by\n\
         \x20\x20rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20rfl\n\n"
    ));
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

    // 5. Top-level concrete linked-binary certification theorem combining
    //    `validateStoreWorldLinked_sound` + `checkStoreWorldSafe_sound` on actual ELF bytes,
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
         \x20\x20have hsafe := checkStoreWorldSafe_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident}\n\
         \x20\x20\x20\x20(sw_check_safe ymmInit zmmHiInit kInit) init writable hpre\n\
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
         \x20\x20have hsafe := checkStoreWorldSafe_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident}\n\
         \x20\x20\x20\x20(sw_check_safe ymmInit zmmHiInit kInit) init writable hpre\n\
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

    out.push_str("#print axioms sw_store_world_pcc_sound\n");
    out.push_str("#print axioms sw_inclusive_resource_sound\n");
    out.push_str("#print axioms sw_entry_pre_nonvacuous\n");
    Ok(out)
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
    render_store_world_pcc_lean_module_inner(
        None,
        program.lean_prog_ident(),
        program.lean_entry_pre_ident(),
        program.expected_static_stack_bound_bytes(),
        caller_bytes,
        linked_image_bytes,
        callees,
    )
}

/// Generate the consumer-owned Lean 4.35 verification module directly from an independently
/// consumer-parsed `StoreWorldSsaProgram` (`--ssa` mode), emitting `def swParsedProg` +
/// `def swParsedEntryPre` + exact universal `sw_store_world_pcc_sound` theorem over actual ELF bytes.
pub fn render_store_world_ssa_pcc_lean_module(
    parsed: &StoreWorldSsaProgram,
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    render_store_world_pcc_lean_module_inner(
        Some(parsed),
        "swParsedProg",
        "swParsedEntryPre",
        parsed.static_stack_bound_bytes(),
        caller_bytes,
        linked_image_bytes,
        callees,
    )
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

/// Build the strict `LEAN_PATH` search order for `StoreWorld` verification: freshly compiled
/// consumer module output directory (`out_olean`) FIRST, followed ONLY by the private read-only
/// admitted base staging directory (`staged_base`). Raw `--olean-dir` NEVER enters `LEAN_PATH`.
pub fn build_store_world_lean_paths<'a>(
    out_olean: &'a Path,
    staged_base: &'a Path,
) -> [&'a Path; 2] {
    [out_olean, staged_base]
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

/// Compute honest `trust_model` label for `VerifyStoreWorldPccReceipt`, unified with `pcc_linked.rs`.
///
/// Requires strict pinned release Lean 4.35 (`lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256`,
/// zero `--allow-unpinned-semantics`, zero `--allow-unpinned-lean`, and zero non-release
/// `--expected-lean-sha256`/`--expected-libleanshared-sha256` override) to claim
/// `"lean4.35+nanoda-8MB+leanchecker-paranoid"` or `"lean4.35-only"`; otherwise downgrades
/// honestly to `"unpinned-dev"`.
pub fn compute_store_world_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    if !semantics_pinned
        || trust.allow_unpinned_semantics
        || !is_pinned_release_lean_trust(trust, lean_binary_sha256)
    {
        "unpinned-dev".to_string()
    } else if independent_kernel {
        "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string()
    } else {
        "lean4.35-only".to_string()
    }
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

fn ensure_store_world_oleans(
    source_snapshot: &BTreeMap<String, Vec<u8>>,
    lean_bin: &Path,
    lean_binary_sha256: &str,
    semantics_blake3: &str,
    explicit_olean_dir: Option<&Path>,
    sandbox: &StoreWorldSandbox,
    trust: &LeanTrustOptions,
) -> Result<BTreeMap<String, VerifiedOleanBytes>, PccElfError> {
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

    if fs::symlink_metadata(&manifest_path).is_ok() || has_any_existing_olean {
        // NEVER blindly trust bare or mtime-based `.olean` files: authenticate every module ONCE
        // into `VerifiedOleanBytes` against `base-oleans-manifest.json` + `semantics_blake3` +
        // `lean_binary_sha256` (+ optional pins)!
        let (_manifest, verified_map) = verify_and_read_store_world_base_oleans_manifest(
            &olean_dir,
            semantics_blake3,
            lean_binary_sha256,
            trust,
        )?;
        return Ok(verified_map);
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

        // Atomically publish the already-verified private bytes to external `olean_dir`.
        let pub_tmp = olean_dir.join(format!(
            ".{mod_name}.olean.tmp.{}.{}",
            std::process::id(),
            STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::write(&pub_tmp, verified.as_bytes()).map_err(|e| {
            let _ = fs::remove_file(&pub_tmp);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing published `{mod_name}.olean` tmp: {e}"),
            )
        })?;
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
    let tmp_manifest = olean_dir.join(format!(
        ".{STORE_WORLD_BASE_OLEANS_MANIFEST_FILENAME}.tmp.{}.{}",
        std::process::id(),
        STORE_WORLD_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    fs::write(&tmp_manifest, format!("{manifest_json}\n")).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing base olean manifest tmp: {e}"),
        )
    })?;
    fs::rename(&tmp_manifest, &manifest_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_manifest);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed renaming base olean manifest into place: {e}"),
        )
    })?;

    Ok(verified_map)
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

/// Run BOTH:
/// 1. `leanexport` -> `nanoda_bin` (strict 8 MB stack, `unpermitted_axiom_hard_error: true`), AND
/// 2. `leanchecker-paranoid --fresh --verbose <mod_name>`.
fn run_independent_dual_kernel_recheck(
    lean_bin: &Path,
    olean_paths: &[&Path],
    mod_name: &str,
    required_theorems: &[&str],
    sandbox: &StoreWorldSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<StoreWorldIndependentKernelReport, PccElfError> {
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

    // Step 3: `leanchecker-paranoid --fresh --verbose <mod_name>`
    let paranoid_timeout_ms = timeout_ms.max(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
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
    let lc_out = run_cmd_timeout(lc_cmd, paranoid_timeout_ms, "leanchecker-paranoid --fresh")?;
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
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms: lc_out.elapsed_ms,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
    })
}

/// Classify a Lean 4.35 `StoreWorldPccVerify` rejection into a deterministic machine-readable
/// error code distinguishing machine-byte mismatch, safety failure, and non-vacuity failure.
pub fn classify_store_world_lean_failure(combined: &str) -> &'static str {
    if combined.contains("sw_validate_linked_closed")
        || combined.contains("validateStoreWorldLinked")
    {
        "E_PCC_SW_BYTES_MISMATCH"
    } else if combined.contains("sw_check_safe") || combined.contains("checkStoreWorldSafe") {
        "E_PCC_SW_SAFETY_FAILED"
    } else if combined.contains("sw_entry_pre_nonvacuous")
        || combined.contains("checkSWEntryPreSat")
    {
        "E_PCC_SW_NONVACUITY_FAILED"
    } else {
        "E_PCC_STORE_WORLD_VERIFICATION_FAILED"
    }
}

// ============================================================================
// End-to-End `verify-store-world-pcc` Consumer Entry Point
// ============================================================================

/// Execute the full trusted consumer `verify-store-world-pcc` pipeline:
/// 1. Parse strictly data-only witness (`#[serde(deny_unknown_fields)]`)
/// 2. Extract loader-view executable `PT_LOAD` bytes from `--elf`
/// 3. Cross-check witness against consumer-owned spec & trusted callee registry
/// 4. Generate consumer-owned hash-pinned Lean 4.35 verification module over ACTUAL ELF bytes
/// 5. Run SHA-256-pinned Lean 4.35 + pure-kernel axiom audit
/// 6. When `--independent-kernel`, run BOTH `nanoda_bin` (8 MB stack) AND `leanchecker-paranoid --fresh`
pub fn run_verify_store_world_pcc(
    args: &VerifyStoreWorldPccArgs,
) -> Result<VerifyStoreWorldPccReceipt, PccElfError> {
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
            let extracted = extract_elf_symbol_text_with_max_bytes(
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
        lean_src,
    ) = match &args.spec {
        StoreWorldVerifySpec::Builtin(program) => {
            let symbol = args
                .elf_symbol
                .as_deref()
                .unwrap_or_else(|| program.canonical_name());
            let slice = extract_store_world_bytes(symbol)?;
            let verified_callees =
                validate_store_world_witness(*program, &witness, slice.bytes.len())?;
            let caller_bytes = &slice.bytes[..witness.caller_len];
            let linked_image_bytes = &slice.bytes[..];
            let lean_src = render_store_world_pcc_lean_module(
                *program,
                caller_bytes,
                linked_image_bytes,
                &verified_callees,
            )?;
            (
                program.canonical_name().to_string(),
                symbol.to_string(),
                None,
                program.canonical_name().to_string(),
                slice,
                verified_callees,
                lean_src,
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
            let parsed = parse_store_world_ssa(&ssa_raw, &reg)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            let symbol = args
                .elf_symbol
                .as_deref()
                .unwrap_or(&parsed.fn_name)
                .to_string();
            let slice = extract_store_world_bytes(&symbol)?;
            let verified_callees =
                validate_store_world_ssa_witness(&parsed, &witness, slice.bytes.len())?;
            let caller_bytes = &slice.bytes[..witness.caller_len];
            let linked_image_bytes = &slice.bytes[..];
            let lean_src = render_store_world_ssa_pcc_lean_module(
                &parsed,
                caller_bytes,
                linked_image_bytes,
                &verified_callees,
            )?;
            let tag: String = parsed
                .fn_name
                .chars()
                .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
                .take(32)
                .collect();
            (
                format!("ssa:{}", parsed.fn_name),
                symbol,
                Some(parsed.ssa_blake3),
                if tag.is_empty() {
                    "ssa".to_string()
                } else {
                    tag
                },
                slice,
                verified_callees,
                lean_src,
            )
        }
    };
    let vaddr_start = verified_slice.vaddr_start;
    let linked_image_bytes = &verified_slice.bytes[..];

    let stmt_blake3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, lean_src.as_bytes());
    let canonical_proof_dir = canonicalize_store_world_proof_dir(&args.proof_dir)?;
    let (semantics_blake3, source_snapshot) =
        read_and_hash_store_world_semantics_snapshot(&canonical_proof_dir)?;
    let semantics_pinned = verify_store_world_semantics_pin(&semantics_blake3, &args.trust)?;

    let verified_toolchain = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;
    let sandbox = StoreWorldSandbox::create(&sandbox_tag)?;
    let verified_base_oleans = ensure_store_world_oleans(
        &source_snapshot,
        &verified_toolchain.lean_bin,
        &verified_toolchain.lean_binary_sha256,
        &semantics_blake3,
        args.olean_dir.as_deref(),
        &sandbox,
        &args.trust,
    )?;
    stage_admitted_store_world_base_oleans_from_verified(
        &verified_base_oleans,
        &sandbox.staged_base,
    )?;

    let mod_name = "StoreWorldPccVerify";
    let lean_path = sandbox.src.join(format!("{mod_name}.lean"));
    let mod_olean_path = sandbox.out_olean.join(format!("{mod_name}.olean"));
    fs::write(&lean_path, &lean_src).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing {mod_name}.lean: {e}"),
        )
    })?;
    set_mode_checked(&lean_path, 0o400)?;

    // Freshly compiled consumer module dir (`sandbox.out_olean`) MUST precede `sandbox.staged_base`
    // in `LEAN_PATH`, and raw `--olean-dir` MUST NEVER appear on `LEAN_PATH`.
    let olean_paths = build_store_world_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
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

    let required_theorems = [
        "sw_store_world_pcc_sound",
        "sw_inclusive_resource_sound",
        "sw_entry_pre_nonvacuous",
    ];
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
        Some(run_independent_dual_kernel_recheck(
            &verified_toolchain.lean_bin,
            &olean_paths,
            mod_name,
            &required_theorems,
            &sandbox,
            args.timeout_ms,
            &args.trust,
        )?)
    } else {
        None
    };

    let trust_model = compute_store_world_trust_model(
        independent_kernel_recheck.is_some(),
        semantics_pinned,
        &args.trust,
        &verified_toolchain.lean_binary_sha256,
    );

    let linked_text_blake3 = hash_pcc_text_bytes(linked_image_bytes);
    let raw_linked_text_blake3 = blake3::hash(linked_image_bytes).to_hex().to_string();

    Ok(VerifyStoreWorldPccReceipt {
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
        lean_binary_sha256: verified_toolchain.lean_binary_sha256,
        lean_ms: lean_out.elapsed_ms,
        axioms,
        inclusive_resource_verified: true,
        entry_pre_nonvacuous_verified: true,
        independent_kernel_recheck,
    })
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
                ssa_blake3: fnv.ssa_blake3.clone(),
                raw_text_blake3: fnv.raw_text_blake3.clone(),
                text_blake3: fnv.text_blake3.clone(),
                target_offset: 2848,
                byte_len: fnv.text_bytes.len(),
                arity: fnv.arity,
                static_stack_bytes: fnv.static_stack_bytes,
            },
            VerifiedStoreWorldCalleeInfo {
                callee_idx: 1,
                name: beq.canonical_name.clone(),
                ssa_blake3: beq.ssa_blake3.clone(),
                raw_text_blake3: beq.raw_text_blake3.clone(),
                text_blake3: beq.text_blake3.clone(),
                target_offset: 2896,
                byte_len: beq.text_bytes.len(),
                arity: beq.arity,
                static_stack_bytes: beq.static_stack_bytes,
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
            "lean4.35+nanoda-8MB+leanchecker-paranoid"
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
            "lean4.35+nanoda-8MB+leanchecker-paranoid"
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

        // 1. Bare `.olean` without `base-oleans-manifest.json` -> E_PCC_OLEAN_CACHE_TAMPERED!
        fs::write(olean_dir.join("NobleMemSem.olean"), b"BARE_FORGED_OLEAN")
            .expect("write bare olean");
        let err_bare = ensure_store_world_oleans(
            &snap_v1,
            Path::new("/nonexistent/lean"),
            &lean_sha,
            &sem_v1,
            Some(&olean_dir),
            &sandbox,
            &LeanTrustOptions::default(),
        )
        .expect_err("must reject bare unmanifested .olean");
        assert_eq!(err_bare.code, "E_PCC_OLEAN_CACHE_TAMPERED");

        // 2. Populate valid manifested `.olean` set -> PASS!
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

        let hit_oleans = ensure_store_world_oleans(
            &snap_v1,
            Path::new("/nonexistent/lean"),
            &lean_sha,
            &sem_v1,
            Some(&olean_dir),
            &sandbox,
            &LeanTrustOptions::default(),
        )
        .expect("authentic manifested olean cache hits");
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
        let err_stale = ensure_store_world_oleans(
            &snap_v2,
            Path::new("/nonexistent/lean"),
            &lean_sha,
            &sem_v2,
            Some(&olean_dir),
            &sandbox,
            &LeanTrustOptions::default(),
        )
        .expect_err("must reject stale warm --olean-dir after .lean source mutation");
        assert_eq!(err_stale.code, "E_PCC_OLEAN_CACHE_TAMPERED");

        // 4. Enforce `require_pinned_oleans` and `expected_olean_blake3` fail-closed!
        let err_unauth = ensure_store_world_oleans(
            &snap_v1,
            Path::new("/nonexistent/lean"),
            &lean_sha,
            &sem_v1,
            Some(&olean_dir),
            &sandbox,
            &LeanTrustOptions {
                require_pinned_oleans: true,
                ..LeanTrustOptions::default()
            },
        )
        .expect_err("require_pinned_oleans without table must reject");
        assert_eq!(err_unauth.code, "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED");

        let mut wrong_pins = modules.clone();
        wrong_pins.insert(
            "X86_64StoreWorldSem".to_string(),
            blake3::hash(b"wrong-sw-pin").to_hex().to_string(),
        );
        let err_pin_mismatch = ensure_store_world_oleans(
            &snap_v1,
            Path::new("/nonexistent/lean"),
            &lean_sha,
            &sem_v1,
            Some(&olean_dir),
            &sandbox,
            &LeanTrustOptions {
                expected_olean_blake3: wrong_pins,
                require_pinned_oleans: true,
                ..LeanTrustOptions::default()
            },
        )
        .expect_err("mismatched expected_olean_blake3 must reject");
        assert_eq!(err_pin_mismatch.code, "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED");

        ensure_store_world_oleans(
            &snap_v1,
            Path::new("/nonexistent/lean"),
            &lean_sha,
            &sem_v1,
            Some(&olean_dir),
            &sandbox,
            &LeanTrustOptions {
                expected_olean_blake3: modules,
                require_pinned_oleans: true,
                ..LeanTrustOptions::default()
            },
        )
        .expect("exact pinned oleans pass");

        // 5. Symlinked `.olean` rejected fail-closed!
        #[cfg(unix)]
        {
            let sw_olean = olean_dir.join("X86_64StoreWorldSem.olean");
            let alt_file = sandbox.cwd.join("alt_sw.olean");
            fs::copy(&sw_olean, &alt_file).expect("copy alt");
            fs::remove_file(&sw_olean).expect("rm orig");
            std::os::unix::fs::symlink(&alt_file, &sw_olean).expect("symlink");
            let err_sym = ensure_store_world_oleans(
                &snap_v1,
                Path::new("/nonexistent/lean"),
                &lean_sha,
                &sem_v1,
                Some(&olean_dir),
                &sandbox,
                &LeanTrustOptions::default(),
            )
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
        let err_tamper = ensure_store_world_oleans(
            &snap_v1,
            Path::new("/nonexistent/lean"),
            &lean_sha,
            &sem_v1,
            Some(&olean_dir),
            &sandbox,
            &LeanTrustOptions::default(),
        )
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
        //     and NEVER includes raw `--olean-dir`.
        let paths = build_store_world_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
        assert_eq!(paths.len(), 2);
        assert_eq!(paths[0], sandbox.out_olean.as_path());
        assert_eq!(paths[1], sandbox.staged_base.as_path());
        assert_ne!(paths[0], olean_dir.as_path());
        assert_ne!(paths[1], olean_dir.as_path());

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
        let parsed = parse_store_world_ssa(src, &reg).expect("parse tiny_be");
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
            frame_bytes: parsed.frame_bytes,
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
            ssa_blake3: Some(parsed.ssa_blake3.clone()),
            ..bad_witness.clone()
        };
        let err_fn = validate_store_world_ssa_witness(&parsed, &bad_fn_witness, 2)
            .expect_err("mismatched fn_name in witness must be rejected");
        assert_eq!(err_fn.code, "E_PCC_STORE_WORLD_WITNESS_MISMATCH");

        // Arbitrary trailing pad beyond caller_len when callees is empty must reject fail-closed:
        let padded_witness = StoreWorldWitness {
            linked_text_len: 10,
            ssa_blake3: Some(parsed.ssa_blake3.clone()),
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
        assert_eq!(
            classify_store_world_lean_failure("unknown lean error"),
            "E_PCC_STORE_WORLD_VERIFICATION_FAILED"
        );
    }
}
