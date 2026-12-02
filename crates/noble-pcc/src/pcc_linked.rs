#![forbid(unsafe_code)]
//! NSSA-1.5B: TRUSTED Consumer-Owned Linked-ELF Proof-Carrying Code Binder (`noble-pcc`).
//!
//! **Strict TCB Architecture (`AGENTS.md §3`):**
//! - `crates/noble-pcc` has **EXCLUSIVE** ownership of Lean theorem statement generation and
//!   linked-ELF acceptance (`noble-lower` NEVER emits Lean source or proof tactics, and
//!   `noble-pcc` NEVER calls `noble-lower`).
//! - Verification flow (`verify-linked-pcc`):
//!   1. Independently parses consumer-requested `--ssa <file.nssa>` via `noble-ssa` against
//!      `noble-pcc`'s own trusted `CalleeRegistry` (4 proved leaf kernels + previously
//!      `noble-pcc`-certified callers for Depth-3+ composition `A → B → C`).
//!   2. Independently extracts the **loader-view executable `PT_LOAD` bytes** from `--elf`
//!      via `extract_elf_symbol_text_with_max_bytes` (rejecting W+X, `DT_NEEDED`, `PT_TLS`,
//!      exec `PT_GNU_STACK`, `DT_INIT`/`DT_FINI`, relocations overlapping code, etc.).
//!   3. Parses `--witness <witness.json>` strictly as **data-only** untrusted layout hints
//!      (`#[serde(deny_unknown_fields)]`, rejecting smuggled tactics with
//!      `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`), resolving every callee strictly by cryptographic
//!      BLAKE3 hash against `noble-pcc`'s trusted store.
//!   4. Generates the consumer-owned hash-pinned Lean 4.35 verification module itself invoking
//!      `X86_64CallLinkSem.validateLinkedBinary_sound` (discharging `ExecLinkedBinary` on the
//!      ACTUAL extracted loader-view ELF bytes!) AND `X86_64CallLinkSem.checkProgSafe_sound`
//!      (`EntryPre → ProgSafe`).
//!   5. Runs SHA-256-pinned Lean 4.35 + pure-kernel axiom audit
//!      (`⊆ ["propext", "Classical.choice", "Quot.sound"]`, `0 sorryAx`, `0` native axioms)
//!      and optional independent Rust Lean kernel **`nanoda_bin` under strict 8 MB stack**
//!      (`stack_size_bytes: 8_388_608`, `unpermitted_axiom_hard_error: true`).
//!   6. Optionally registers the verified caller (`--register-store <store.json>`) using
//!      `caller_to_callee_contract` + compiled `.olean` so Depth-3+ callers can import and
//!      certify against it **without re-checking or unfolding callee proofs**!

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
use noble_ssa::nssa_call_ir::{
    parse_nssa_call_fn, parse_nssa_call_fn_with_contract_impls, BuiltinCalleeKind,
    CalleeMemoryEffect, CalleeOrigin, CalleeRecord, CalleeRegistry, ContractRegistry,
    EntryExtentPre, IsaRequirement, LinkedCallWitness, ParsedScalarCallFn, ScalarCallProg,
    ScalarCallStmt, TargetIsaProfile, LINKED_CALL_WITNESS_SCHEMA,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes, PccElfError};

use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, extract_elf_symbol_text_with_max_bytes,
    resolve_and_verify_independent_kernel_tools, resolve_and_verify_lean_toolchain,
    resolve_private_olean_cache_root, validate_carrier_fn_name, LeanTrustOptions,
    DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR, MAX_PCC_LINKED_TEXT_BYTES,
};

/// Schema tag for `verify-linked-pcc` verification receipts.
pub const PCC_LINKED_RECEIPT_SCHEMA: &str = "noble-pcc-linked-verify/v1";

/// Schema tag for persisted `.olean` callee cryptographic binding sidecars.
pub const CALLEE_OLEAN_BINDING_SCHEMA: &str = "noble-pcc-callee-olean-binding/v1";

/// Domain tag for hashing consumer-generated Lean statement text (`stmt_blake3`).
pub const PCC_LINKED_STMT_DOMAIN: &str = "noble-pcc-linked-stmt/v1";

/// Domain tag for hashing the `X86_64CallLinkSem` Lean source closure.
pub const PCC_LINKED_SEMANTICS_DOMAIN: &str = "noble-pcc-linked-semantics/v1";

/// Domain tag for hashing a certified callee's exported contract digest.
pub const PCC_CALLEE_CONTRACT_DOMAIN: &str = "noble-pcc-callee-contract/v1";

/// Domain tag for binding a persisted callee `.olean` to `(ssa_blake3, text_blake3, contract_digest, semantics_closure_blake3)`.
pub const PCC_CALLEE_OLEAN_BINDING_DOMAIN: &str = "noble-pcc-linked-olean-binding/v1";

/// Maximum feasible stack headroom ceiling used by `validate_entry_extent_pre_non_vacuous` (64 MiB).
pub const DEFAULT_MAX_FEASIBLE_STACK_BYTES: usize = 64 * 1024 * 1024;

/// Strict 8 MB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const NANODA_STRICT_STACK_BYTES: u64 = 8_388_608;

/// Chunk size (in bytes) for Lean `List (List UInt8)` byte literals (ensures `O(N)` `nanoda_bin` 8 MB stack).
pub const LEAN_CODE_CHUNK_BYTES: usize = 32;

/// Default Lean timeout (ms) for linked-binary verification.
pub const DEFAULT_LINKED_LEAN_TIMEOUT_MS: u64 = 120_000;

/// Default `.olean` build timeout (ms) for building the `X86_64CallLinkSem` closure.
const LINKED_OLEAN_BUILD_TIMEOUT_MS: u64 = 300_000;

/// Strict topological order of Lean modules required by `X86_64CallLinkSem` + `X86_64ContractSwapSem`.
pub const CALL_LINK_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64ContractSwapSem",
];

const ALLOWED_WITNESS_KEYS: &[&str] = &[
    "schema",
    "fn_name",
    "caller_len",
    "linked_text_len",
    "frame_bytes",
    "static_stack_bound_bytes",
    "callees",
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
    "contract_blake3",
];

static LINKED_TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

/// CLI / library request for `noble-pcc verify-linked-pcc`.
#[derive(Clone, Debug)]
pub struct VerifyLinkedPccArgs {
    pub ssa_path: PathBuf,
    pub elf_path: PathBuf,
    pub witness_path: PathBuf,
    /// Optional symbol name override inside `--elf` (defaults to consumer-parsed `fn_name`).
    pub elf_symbol: Option<String>,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    /// Optional pre-built `.olean` cache dir (defaults to private user-owned cache).
    pub olean_dir: Option<PathBuf>,
    /// Optional trusted callee store JSON file (read for depth-3+ callees).
    pub callee_store: Option<PathBuf>,
    /// Optional trusted callee store JSON file to register this verified caller into (depth-2 -> depth-3).
    pub register_store: Option<PathBuf>,
    /// Run independent Rust Lean kernel `nanoda_bin` (strict 8 MB stack) via `leanexport`.
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Resolved callee metadata echoed in the verification receipt.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedLinkedCalleeInfo {
    pub callee_idx: usize,
    pub name: String,
    pub depth: usize,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    /// Abstract behavioral contract BLAKE3 when bound via `call @contract#<hash>`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_blake3: Option<String>,
    /// Selected implementation's canonical SSA BLAKE3 (`NSSA-1.6` verified late binding).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub selected_impl_ssa_blake3: Option<String>,
    /// Selected implementation's domain-separated `.text` BLAKE3 (`NSSA-1.6`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub selected_impl_text_blake3: Option<String>,
    /// Hardware ISA eligibility requirement of the verified implementation.
    #[serde(default)]
    pub isa_required: IsaRequirement,
    /// Contract static stack ceiling (bytes) when contract-bound.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub contract_max_stack_bytes: Option<usize>,
}

/// Independent `nanoda_bin` (strict 8 MB stack) recheck report for linked PCC verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinkedNanodaReport {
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
}

/// Receipt returned on successful `noble-pcc verify-linked-pcc`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyLinkedPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub trust_model: String,
    pub fn_name: String,
    pub depth: usize,
    pub ssa_blake3: String,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub linked_text_blake3: String,
    pub raw_linked_text_blake3: String,
    pub verified_linked_text_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vaddr_start: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub vaddr_end: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub static_step_bound: Option<u64>,
    pub callees: Vec<VerifiedLinkedCalleeInfo>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<LinkedNanodaReport>,
    pub registered_in_store: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub registered_lean_module: Option<String>,
}

// ============================================================================
// Strictly Data-Only Untrusted Witness Parser (Zero Tactic Smuggling)
// ============================================================================

/// Parse an untrusted `LinkedCallWitness` JSON payload fail-closed.
/// Rejects any forbidden tactic/Lean fields or unknown keys with `E_PCC_UNTRUSTED_TACTIC_FORBIDDEN`.
pub fn parse_linked_witness_data_only(raw_json: &str) -> Result<LinkedCallWitness, PccElfError> {
    let val: serde_json::Value = serde_json::from_str(raw_json).map_err(|e| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            format!("invalid JSON in linked call witness: {e}"),
        )
    })?;
    let obj = val.as_object().ok_or_else(|| {
        PccElfError::new(
            "E_PCC_INVALID_WITNESS",
            "linked call witness JSON must be an object",
        )
    })?;
    for forbidden in ["lean_proof_tactic", "lean_stub", "lean_source", "proof_script"] {
        if obj.contains_key(forbidden) {
            return Err(PccElfError::new(
                "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
                format!("witness carries forbidden field `{forbidden}`; witness must be strictly data-only"),
            ));
        }
    }
    let schema = obj.get("schema").and_then(|v| v.as_str());
    if schema != Some(LINKED_CALL_WITNESS_SCHEMA) {
        return Err(PccElfError::new(
            "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN",
            format!(
                "unsupported witness schema {schema:?} (expected `{LINKED_CALL_WITNESS_SCHEMA}`)"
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
            format!("invalid LinkedCallWitness structure: {e}"),
        )
    })
}

// ============================================================================
// Round-9 TCB Hygiene: Hardened `.olean` Callee Binding, Non-Vacuous `EntryExtentPre`,
// and Witness Stack-Bound Verification
// ============================================================================

/// Persisted consumer-owned cryptographic binding sidecar (`<lean_module>.olean.binding.json`)
/// pinning a certified caller's `.olean` to `(ssa_blake3, text_blake3, contract_digest,
/// semantics_closure_blake3)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CalleeOleanBinding {
    pub schema: String,
    pub lean_module: String,
    pub olean_blake3: String,
    pub ssa_blake3: String,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub contract_digest: String,
    pub semantics_closure_blake3: String,
    pub binding_blake3: String,
}

/// Compute a canonical domain-separated BLAKE3 digest of a certified callee's exported contract.
pub fn compute_callee_contract_digest(rec: &CalleeRecord) -> Result<String, PccElfError> {
    let mut buf = Vec::new();
    buf.extend_from_slice(rec.canonical_name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(rec.depth as u64).to_le_bytes());
    buf.extend_from_slice(&(rec.arity as u64).to_le_bytes());
    buf.extend_from_slice(&(rec.static_stack_bytes as u64).to_le_bytes());
    buf.extend_from_slice(rec.ssa_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(rec.raw_text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(rec.text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(rec.lean_contract_ident.as_bytes());
    buf.push(0);
    buf.extend_from_slice(rec.lean_theorem.as_bytes());
    buf.push(0);
    if let CalleeOrigin::CertifiedCaller { parsed_fn, .. } = &rec.origin {
        let pre_bytes = serde_json::to_vec(&parsed_fn.entry_pre).map_err(|e| {
            PccElfError::new(
                "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                format!("failed serializing callee entry_pre for contract digest: {e}"),
            )
        })?;
        buf.extend_from_slice(&(pre_bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(&pre_bytes);
        buf.push(0);
        buf.extend_from_slice(parsed_fn.canonical_ssa_blake3.as_bytes());
    }
    Ok(blake3_domain(PCC_CALLEE_CONTRACT_DOMAIN, &buf))
}

/// Compute the composite cryptographic binding digest tying a persisted `.olean` file to
/// `(ssa_blake3, text_blake3, contract_digest, semantics_closure_blake3, lean_module)`.
pub fn compute_callee_olean_binding_blake3(
    olean_blake3: &str,
    ssa_blake3: &str,
    text_blake3: &str,
    contract_digest: &str,
    semantics_closure_blake3: &str,
    lean_module: &str,
) -> String {
    let mut buf = Vec::new();
    for part in [
        olean_blake3,
        ssa_blake3,
        text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
    ] {
        buf.extend_from_slice(part.as_bytes());
        buf.push(0);
    }
    blake3_domain(PCC_CALLEE_OLEAN_BINDING_DOMAIN, &buf)
}

/// Persist the `.olean` cryptographic binding sidecar next to `<lean_module>.olean`.
pub fn write_callee_olean_binding(
    olean_dir: &Path,
    rec: &CalleeRecord,
    olean_blake3: &str,
    semantics_closure_blake3: &str,
) -> Result<CalleeOleanBinding, PccElfError> {
    let CalleeOrigin::CertifiedCaller { lean_module, .. } = &rec.origin else {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            "cannot write .olean binding for non-CertifiedCaller record",
        ));
    };
    let contract_digest = compute_callee_contract_digest(rec)?;
    let binding_blake3 = compute_callee_olean_binding_blake3(
        olean_blake3,
        &rec.ssa_blake3,
        &rec.text_blake3,
        &contract_digest,
        semantics_closure_blake3,
        lean_module,
    );
    let binding = CalleeOleanBinding {
        schema: CALLEE_OLEAN_BINDING_SCHEMA.to_string(),
        lean_module: lean_module.clone(),
        olean_blake3: olean_blake3.to_string(),
        ssa_blake3: rec.ssa_blake3.clone(),
        text_blake3: rec.text_blake3.clone(),
        raw_text_blake3: rec.raw_text_blake3.clone(),
        contract_digest,
        semantics_closure_blake3: semantics_closure_blake3.to_string(),
        binding_blake3,
    };
    let binding_path = olean_dir.join(format!("{lean_module}.olean.binding.json"));
    let json = serde_json::to_string_pretty(&binding).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing callee olean binding: {e}"),
        )
    })?;
    fs::write(&binding_path, format!("{json}\n")).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing {}: {e}", binding_path.display()),
        )
    })?;
    Ok(binding)
}

/// Strictly verify a persisted `CertifiedCaller`'s `.olean` file BEFORE adding its directory
/// to `LEAN_PATH`.
///
/// Enforces fail-closed (`E_PCC_LINKED_OLEAN_HASH_MISMATCH`):
/// - `olean_dir` and `olean_blake3` MUST be present (never skipped)
/// - `CalleeRegistry::verify_record_integrity(rec)` holds and `parsed_fn.canonical_ssa_blake3 == rec.ssa_blake3`
/// - `lean_module` matches `NoblePccLinked_<raw_text_blake3[..16]>`
/// - Actual `.olean` file bytes match `olean_blake3`
/// - Persisted `<lean_module>.olean.binding.json` matches `(olean_blake3, ssa_blake3, text_blake3,
///   raw_text_blake3, contract_digest, semantics_closure_blake3, binding_blake3)`
pub fn verify_certified_callee_olean_binding(
    rec: &CalleeRecord,
    expected_semantics_blake3: &str,
) -> Result<PathBuf, PccElfError> {
    let CalleeOrigin::CertifiedCaller {
        lean_module,
        olean_dir,
        olean_blake3,
        parsed_fn,
        ..
    } = &rec.origin
    else {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            "verify_certified_callee_olean_binding called on non-CertifiedCaller",
        ));
    };

    CalleeRegistry::verify_record_integrity(rec).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!("certified callee `{}` record integrity failed: {e}", rec.canonical_name),
        )
    })?;

    if parsed_fn.canonical_ssa_blake3 != rec.ssa_blake3 {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` parsed_fn SSA hash ({}) disagrees with record ssa_blake3 ({})",
                rec.canonical_name, parsed_fn.canonical_ssa_blake3, rec.ssa_blake3
            ),
        ));
    }

    if rec.raw_text_blake3.len() < 16 {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` has invalid raw_text_blake3 `{}`",
                rec.canonical_name, rec.raw_text_blake3
            ),
        ));
    }
    let expected_mod = format!("NoblePccLinked_{}", &rec.raw_text_blake3[..16]);
    if *lean_module != expected_mod {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` lean_module `{lean_module}` disagrees with hash-bound `{expected_mod}`",
                rec.canonical_name
            ),
        ));
    }

    let (Some(dir), Some(expected_olean_hash)) = (olean_dir.as_deref(), olean_blake3.as_deref())
    else {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` missing required olean_dir or olean_blake3 pin",
                rec.canonical_name
            ),
        ));
    };

    let olean_path = Path::new(dir).join(format!("{lean_module}.olean"));
    let olean_bytes = fs::read(&olean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "missing certified callee olean {}: {e}",
                olean_path.display()
            ),
        )
    })?;
    let actual_olean_hash = blake3::hash(&olean_bytes).to_hex().to_string();
    if actual_olean_hash != expected_olean_hash {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "forged or tampered callee olean `{lean_module}.olean`: expected BLAKE3 {expected_olean_hash}, got {actual_olean_hash}"
            ),
        ));
    }

    let binding_path = Path::new(dir).join(format!("{lean_module}.olean.binding.json"));
    let binding_raw = fs::read_to_string(&binding_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "missing callee olean cryptographic binding sidecar {}: {e}",
                binding_path.display()
            ),
        )
    })?;
    let binding: CalleeOleanBinding = serde_json::from_str(&binding_raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "malformed callee olean binding sidecar {}: {e}",
                binding_path.display()
            ),
        )
    })?;

    let expected_contract_digest = compute_callee_contract_digest(rec)?;
    let expected_binding_blake3 = compute_callee_olean_binding_blake3(
        &actual_olean_hash,
        &rec.ssa_blake3,
        &rec.text_blake3,
        &expected_contract_digest,
        expected_semantics_blake3,
        lean_module,
    );

    if binding.schema != CALLEE_OLEAN_BINDING_SCHEMA
        || binding.lean_module != *lean_module
        || binding.olean_blake3 != actual_olean_hash
        || binding.ssa_blake3 != rec.ssa_blake3
        || binding.text_blake3 != rec.text_blake3
        || binding.raw_text_blake3 != rec.raw_text_blake3
        || binding.contract_digest != expected_contract_digest
        || binding.semantics_closure_blake3 != expected_semantics_blake3
        || binding.binding_blake3 != expected_binding_blake3
    {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "callee olean `{lean_module}.olean` cryptographic binding mismatch (ssa/text/contract/semantics closure disagreement)"
            ),
        ));
    }

    if let Some(rest) = rec.precond_summary.split("binding=").nth(1) {
        let pinned_binding = rest.split([')', ';', ' ']).next().unwrap_or("");
        if pinned_binding != expected_binding_blake3 {
            return Err(PccElfError::new(
                "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                format!(
                    "callee `{}` precond_summary binding pin ({pinned_binding}) disagrees with verified olean binding ({expected_binding_blake3})",
                    rec.canonical_name
                ),
            ));
        }
    }

    Ok(PathBuf::from(dir))
}

/// Generic structural non-vacuity check on `EntryExtentPre` + feasible stack headroom.
///
/// Rejects vacuous or contradictory entry preconditions fail-closed with `E_PCC_VACUOUS_ENTRY_PRE`:
/// - Any `argIdx >= 4` (outside System V AMD64 4-register `rdi/rsi/rdx/rcx` signature)
/// - Any `argBounds` with `lo > hi`, or contradictory intersection across multiple `argBounds` /
///   `readableSlices.maxLen` / `readableTables.maxMask`
/// - Any extent violating Lean `EntryPreSatRaw` (`minBytes >= 2^62`, `maxLen >= 2^62`,
///   `strideShift >= 30`, `(maxMask + 1) * 2^strideShift >= 2^62`) or wrapping 64-bit address space
/// - Zero or infeasible stack headroom (`static_stack_bound < 8` or
///   `static_stack_bound + 8 >= max_feasible_stack_bytes` or total extents + stack leave no
///   disjoint 16-byte-aligned stack slot in 64-bit virtual address space)
pub fn validate_entry_extent_pre_non_vacuous(
    pre: &EntryExtentPre,
    static_stack_bound: usize,
    max_feasible_stack_bytes: usize,
) -> Result<(), PccElfError> {
    if static_stack_bound < 8
        || static_stack_bound
            .checked_add(8)
            .is_none_or(|need| need >= max_feasible_stack_bytes)
    {
        return Err(PccElfError::new(
            "E_PCC_VACUOUS_ENTRY_PRE",
            format!(
                "infeasible or zero stack headroom: static_stack_bound={static_stack_bound}, max_feasible_stack_bytes={max_feasible_stack_bytes}"
            ),
        ));
    }

    const LIMIT_2_62: u64 = 1u64 << 62;
    const LIMIT_2_62_U128: u128 = 1u128 << 62;
    const LIMIT_2_64_U128: u128 = 1u128 << 64;

    let mut eff_lo = [0u64; 4];
    let mut eff_hi = [u64::MAX; 4];

    for &(arg_idx, lo, hi) in &pre.arg_bounds {
        if arg_idx >= 4 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("argBounds references invalid argIdx {arg_idx} (must be < 4)"),
            ));
        }
        if lo > hi {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("vacuous argBounds on arg {arg_idx}: lo ({lo}) > hi ({hi})"),
            ));
        }
        eff_lo[arg_idx] = eff_lo[arg_idx].max(lo);
        eff_hi[arg_idx] = eff_hi[arg_idx].min(hi);
        if eff_lo[arg_idx] > eff_hi[arg_idx] {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "contradictory argBounds intersection on arg {arg_idx}: effective [{}, {}] is empty",
                    eff_lo[arg_idx], eff_hi[arg_idx]
                ),
            ));
        }
    }

    for &(ptr_idx, len_idx, max_len) in &pre.readable_slices {
        if ptr_idx >= 4 || len_idx >= 4 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "readableSlices references invalid argIdx (ptr={ptr_idx}, len={len_idx}; must be < 4)"
                ),
            ));
        }
        if max_len >= LIMIT_2_62 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("vacuous readableSlices maxLen ({max_len}) >= 2^62"),
            ));
        }
        eff_hi[len_idx] = eff_hi[len_idx].min(max_len);
        if eff_lo[len_idx] > eff_hi[len_idx] {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "contradictory readableSlices maxLen ({max_len}) vs argBounds lower bound ({}) on len arg {len_idx}",
                    eff_lo[len_idx]
                ),
            ));
        }
    }

    for t in &pre.readable_tables {
        if t.base_arg_idx >= 4 || t.mask_arg_idx >= 4 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "readableTables references invalid argIdx (base={}, mask={}; must be < 4)",
                    t.base_arg_idx, t.mask_arg_idx
                ),
            ));
        }
        if t.stride_shift >= 30 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("vacuous readableTables strideShift ({}) >= 30", t.stride_shift),
            ));
        }
        let stride = 1u128 << t.stride_shift;
        let max_span = (u128::from(t.max_mask) + 1).saturating_mul(stride);
        if max_span >= LIMIT_2_62_U128 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "vacuous readableTables span (maxMask={} + 1) * 2^{} >= 2^62",
                    t.max_mask, t.stride_shift
                ),
            ));
        }
        eff_hi[t.mask_arg_idx] = eff_hi[t.mask_arg_idx].min(t.max_mask);
        if eff_lo[t.mask_arg_idx] > eff_hi[t.mask_arg_idx] {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "contradictory readableTables maxMask ({}) vs argBounds lower bound ({}) on mask arg {}",
                    t.max_mask, eff_lo[t.mask_arg_idx], t.mask_arg_idx
                ),
            ));
        }
    }

    // Verify addressability (no-wrap) and aggregate footprint feasibility for stack disjointness.
    let mut total_min_extent_bytes: u128 = 0;

    for &(arg_idx, min_bytes) in &pre.readable_const {
        if arg_idx >= 4 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("readableConst references invalid argIdx {arg_idx} (must be < 4)"),
            ));
        }
        if min_bytes >= LIMIT_2_62 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("vacuous readableConst minBytes ({min_bytes}) >= 2^62"),
            ));
        }
        if u128::from(eff_lo[arg_idx]) + u128::from(min_bytes) >= LIMIT_2_64_U128 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "vacuous readableConst on arg {arg_idx}: min addr {} + minBytes {min_bytes} wraps 2^64",
                    eff_lo[arg_idx]
                ),
            ));
        }
        total_min_extent_bytes = total_min_extent_bytes.saturating_add(u128::from(min_bytes));
    }

    for &(arg_idx, min_bytes) in &pre.writable_const {
        if arg_idx >= 4 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("writableConst references invalid argIdx {arg_idx} (must be < 4)"),
            ));
        }
        if min_bytes >= LIMIT_2_62 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!("vacuous writableConst minBytes ({min_bytes}) >= 2^62"),
            ));
        }
        if u128::from(eff_lo[arg_idx]) + u128::from(min_bytes) >= LIMIT_2_64_U128 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "vacuous writableConst on arg {arg_idx}: min addr {} + minBytes {min_bytes} wraps 2^64",
                    eff_lo[arg_idx]
                ),
            ));
        }
        total_min_extent_bytes = total_min_extent_bytes.saturating_add(u128::from(min_bytes));
    }

    for &(ptr_idx, len_idx, _) in &pre.readable_slices {
        let min_len = eff_lo[len_idx];
        if u128::from(eff_lo[ptr_idx]) + u128::from(min_len) >= LIMIT_2_64_U128 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "vacuous readableSlices on ptr arg {ptr_idx}/len arg {len_idx}: min addr {} + min len {min_len} wraps 2^64",
                    eff_lo[ptr_idx]
                ),
            ));
        }
        total_min_extent_bytes = total_min_extent_bytes.saturating_add(u128::from(min_len));
    }

    for t in &pre.readable_tables {
        let stride = 1u128 << t.stride_shift;
        let min_span = (u128::from(eff_lo[t.mask_arg_idx]) + 1).saturating_mul(stride);
        if u128::from(eff_lo[t.base_arg_idx]) + min_span >= LIMIT_2_64_U128 {
            return Err(PccElfError::new(
                "E_PCC_VACUOUS_ENTRY_PRE",
                format!(
                    "vacuous readableTables on base arg {}: min addr {} + min span {min_span} wraps 2^64",
                    t.base_arg_idx, eff_lo[t.base_arg_idx]
                ),
            ));
        }
        total_min_extent_bytes = total_min_extent_bytes.saturating_add(min_span);
    }

    // Ensure non-zero disjoint 16-byte-aligned stack headroom remains in 64-bit address space.
    let stack_need = (static_stack_bound as u128) + 24;
    if total_min_extent_bytes.saturating_add(stack_need) >= LIMIT_2_64_U128 {
        return Err(PccElfError::new(
            "E_PCC_VACUOUS_ENTRY_PRE",
            "declared EntryExtentPre memory extents leave zero disjoint stack headroom in 64-bit address space",
        ));
    }

    Ok(())
}

/// Resolve witness-selected concrete implementations for any `@contract#<contract_blake3>` call
/// sites against `noble-pcc`'s trusted `ContractRegistry` + `CalleeRegistry`, enforcing fail-closed:
/// - `E_PCC_CONTRACT_MISMATCH`: missing/forged `contract_blake3` or wrong-contract substitution
/// - `E_PCC_CONTRACT_IMPL_UNVERIFIED`: unknown or unverified implementation not in trusted store
/// - `E_PCC_CONTRACT_STACK_EXCEEDED`: implementation stack usage exceeds contract ceiling
/// - `E_PCC_CONTRACT_ISA_UNSUPPORTED`: target profile (`InstallOK`) does not satisfy `isa_required`
pub fn resolve_contract_bound_witness_impls(
    ssa_source: &str,
    default_parsed: &ParsedScalarCallFn,
    witness: &LinkedCallWitness,
    registry: &CalleeRegistry,
    target_profile: TargetIsaProfile,
) -> Result<ParsedScalarCallFn, PccElfError> {
    if witness.callees.len() != default_parsed.callees.len() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_VERIFICATION_FAILED",
            format!(
                "witness callee count ({}) disagrees with consumer-parsed .nssa callee count ({})",
                witness.callees.len(),
                default_parsed.callees.len()
            ),
        ));
    }

    let contracts = ContractRegistry::builtin_contracts();
    let mut overrides: BTreeMap<String, String> = BTreeMap::new();
    let mut has_contract_site = false;

    for (idx, (consumer_callee, w_callee)) in default_parsed
        .callees
        .iter()
        .zip(witness.callees.iter())
        .enumerate()
    {
        if let Some(expected_contract_hash) = &consumer_callee.contract_blake3 {
            has_contract_site = true;
            match w_callee.contract_blake3.as_deref() {
                Some(wh) if wh == expected_contract_hash => {}
                other => {
                    return Err(PccElfError::new(
                        "E_PCC_CONTRACT_MISMATCH",
                        format!(
                            "witness callee[{idx}] contract_blake3 ({other:?}) disagrees with consumer-parsed contract `{expected_contract_hash}`"
                        ),
                    ));
                }
            }

            let contract = contracts
                .resolve_by_hash(expected_contract_hash)
                .map_err(|e| PccElfError::new("E_PCC_CONTRACT_MISMATCH", e.message))?;

            // Look up the witness's chosen implementation strictly in trusted `CalleeRegistry`.
            let found_impl = registry.all().iter().find(|rec| {
                rec.raw_text_blake3 == w_callee.raw_text_blake3
                    || rec.ssa_blake3 == w_callee.ssa_blake3
                    || rec.canonical_name == w_callee.name
            });
            let Some(impl_rec) = found_impl else {
                return Err(PccElfError::new(
                    "E_PCC_CONTRACT_IMPL_UNVERIFIED",
                    format!(
                        "witness callee[{idx}] (`{}`) for contract `{}` is unknown/unverified in trusted store",
                        w_callee.name, contract.contract_name
                    ),
                ));
            };
            CalleeRegistry::verify_record_integrity(impl_rec)
                .map_err(|e| PccElfError::new(e.code, e.message))?;

            // Reject substituting an impl proved for a DIFFERENT contract (e.g. fnv1a into byte_class_scanner).
            if !ContractRegistry::admits_impl(contract, &impl_rec.canonical_name) {
                return Err(PccElfError::new(
                    "E_PCC_CONTRACT_MISMATCH",
                    format!(
                        "implementation `{}` is NOT proved to satisfy contract `{}` (#{})",
                        impl_rec.canonical_name,
                        contract.contract_name,
                        &contract.contract_blake3[..12]
                    ),
                ));
            }

            // Reject stack usage exceeding the contract's exported static stack ceiling.
            if w_callee.static_stack_bytes > contract.max_stack_bytes
                || impl_rec.static_stack_bytes > contract.max_stack_bytes
            {
                return Err(PccElfError::new(
                    "E_PCC_CONTRACT_STACK_EXCEEDED",
                    format!(
                        "implementation `{}` stack usage (witness={} B, trusted={} B) exceeds contract `{}` ceiling ({} B)",
                        impl_rec.canonical_name,
                        w_callee.static_stack_bytes,
                        impl_rec.static_stack_bytes,
                        contract.contract_name,
                        contract.max_stack_bytes
                    ),
                ));
            }

            // Enforce hardware ISA eligibility (`InstallOK(target_profile, impl_rec)`).
            if !target_profile.satisfies(impl_rec.isa_required) {
                return Err(PccElfError::new(
                    "E_PCC_CONTRACT_ISA_UNSUPPORTED",
                    format!(
                        "implementation `{}` requires ISA `{}` which is unsupported by target profile `{}`",
                        impl_rec.canonical_name,
                        impl_rec.isa_required.as_str(),
                        target_profile.as_str()
                    ),
                ));
            }

            overrides.insert(
                expected_contract_hash.clone(),
                impl_rec.canonical_name.clone(),
            );
        } else {
            if let Some(spurious) = &w_callee.contract_blake3 {
                return Err(PccElfError::new(
                    "E_PCC_CONTRACT_MISMATCH",
                    format!(
                        "witness callee[{idx}] injected contract_blake3 `{spurious}` on a direct callee call site"
                    ),
                ));
            }
            if !target_profile.satisfies(consumer_callee.isa_required) {
                return Err(PccElfError::new(
                    "E_PCC_CONTRACT_ISA_UNSUPPORTED",
                    format!(
                        "callee `{}` requires ISA `{}` which is unsupported by target profile `{}`",
                        consumer_callee.canonical_name,
                        consumer_callee.isa_required.as_str(),
                        target_profile.as_str()
                    ),
                ));
            }
        }
    }

    if !has_contract_site {
        return Ok(default_parsed.clone());
    }

    let reparsed = parse_nssa_call_fn_with_contract_impls(ssa_source, registry, &overrides)
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    if reparsed.canonical_ssa_blake3 != default_parsed.canonical_ssa_blake3 {
        return Err(PccElfError::new(
            "E_PCC_CONTRACT_MISMATCH",
            "caller canonical_ssa_blake3 changed across contract implementation late binding",
        ));
    }
    Ok(reparsed)
}

/// JSON payload for `noble-pcc list-contracts` printing canonical abstract behavioral contracts
/// (`contract_blake3`) and their `nanoda_bin`-certified implementations + ISA requirements.
pub fn list_contracts_json() -> serde_json::Value {
    let contracts = ContractRegistry::builtin_contracts();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let entries: Vec<serde_json::Value> = contracts
        .all()
        .iter()
        .map(|c| {
            let impls: Vec<serde_json::Value> = c
                .admitted_impls
                .iter()
                .filter_map(|name| reg.find_by_name(name))
                .map(|r| {
                    serde_json::json!({
                        "canonical_name": r.canonical_name,
                        "ssa_blake3": r.ssa_blake3,
                        "raw_text_blake3": r.raw_text_blake3,
                        "text_blake3": r.text_blake3,
                        "byte_len": r.text_bytes.len(),
                        "static_stack_bytes": r.static_stack_bytes,
                        "isa_required": r.isa_required.as_str(),
                        "lean_theorem": r.lean_theorem,
                    })
                })
                .collect();
            serde_json::json!({
                "contract_name": c.contract_name,
                "contract_blake3": c.contract_blake3,
                "lean_contract_ident": c.lean_contract_ident,
                "arity": c.arity,
                "memory_effect": c.memory_effect,
                "max_stack_bytes": c.max_stack_bytes,
                "entry_pre_summary": c.entry_pre_summary,
                "admitted_impls": impls,
            })
        })
        .collect();
    serde_json::json!({
        "schema": "noble-pcc-contracts/v1",
        "status": "ok",
        "binding_model": "verified-late-binding",
        "contract_count": entries.len(),
        "contracts": entries,
    })
}

/// Validate an untrusted `LinkedCallWitness` + `EntryExtentPre` against the consumer-parsed
/// `ParsedScalarCallFn` and extracted loader-view ELF length.
///
/// Enforces fail-closed:
/// - `EntryExtentPre` structural non-vacuity (`E_PCC_VACUOUS_ENTRY_PRE`)
/// - Exact callee count, indices, BLAKE3 hashes, arity, byte length, and callee stack bounds
/// - Exact `frame_bytes` and `static_stack_bound_bytes` (rejecting under-claimed stack bounds
///   like `bound - 1` with `E_PCC_LINKED_STACK_BOUND_MISMATCH`)
/// - Exact `linked_text_len` and valid `caller_len`
pub fn validate_linked_witness_and_entry_pre(
    parsed: &ParsedScalarCallFn,
    witness: &LinkedCallWitness,
    extracted_len: usize,
) -> Result<(Vec<usize>, Vec<VerifiedLinkedCalleeInfo>, usize), PccElfError> {
    if witness.callees.len() != parsed.callees.len() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_VERIFICATION_FAILED",
            format!(
                "witness callee count ({}) disagrees with consumer-parsed .nssa callee count ({})",
                witness.callees.len(),
                parsed.callees.len()
            ),
        ));
    }

    let mut resolved_offsets = Vec::with_capacity(parsed.callees.len());
    let mut verified_callees = Vec::with_capacity(parsed.callees.len());
    for (idx, (consumer_callee, w_callee)) in parsed
        .callees
        .iter()
        .zip(witness.callees.iter())
        .enumerate()
    {
        if w_callee.callee_idx != idx {
            return Err(PccElfError::new(
                "E_PCC_LINKED_WITNESS_MISMATCH",
                format!(
                    "witness callees[{idx}].callee_idx = {} (expected {idx})",
                    w_callee.callee_idx
                ),
            ));
        }
        if w_callee.raw_text_blake3 != consumer_callee.raw_text_blake3
            || w_callee.ssa_blake3 != consumer_callee.ssa_blake3
            || w_callee.text_blake3 != consumer_callee.text_blake3
        {
            return Err(PccElfError::new(
                "E_PCC_LINKED_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callee[{idx}] (`{}`) BLAKE3 hash disagrees with trusted store for `{}` (witness raw={}, trusted raw={})",
                    w_callee.name,
                    consumer_callee.canonical_name,
                    w_callee.raw_text_blake3,
                    consumer_callee.raw_text_blake3
                ),
            ));
        }
        if w_callee.arity != consumer_callee.arity
            || w_callee.byte_len != consumer_callee.text_bytes.len()
        {
            return Err(PccElfError::new(
                "E_PCC_LINKED_CALLEE_HASH_MISMATCH",
                format!(
                    "witness callee[{idx}] arity/len ({}/{}) disagrees with trusted store ({}/{})",
                    w_callee.arity,
                    w_callee.byte_len,
                    consumer_callee.arity,
                    consumer_callee.text_bytes.len()
                ),
            ));
        }
        if w_callee.contract_blake3 != consumer_callee.contract_blake3 {
            return Err(PccElfError::new(
                "E_PCC_CONTRACT_MISMATCH",
                format!(
                    "witness callee[{idx}] contract_blake3 ({:?}) disagrees with consumer-parsed ({:?})",
                    w_callee.contract_blake3, consumer_callee.contract_blake3
                ),
            ));
        }
        if w_callee.static_stack_bytes != consumer_callee.static_stack_bytes {
            return Err(PccElfError::new(
                "E_PCC_LINKED_STACK_BOUND_MISMATCH",
                format!(
                    "witness callee[{idx}] static_stack_bytes ({}) disagrees with trusted store ({})",
                    w_callee.static_stack_bytes, consumer_callee.static_stack_bytes
                ),
            ));
        }
        resolved_offsets.push(w_callee.target_offset);
        verified_callees.push(VerifiedLinkedCalleeInfo {
            callee_idx: idx,
            name: consumer_callee.canonical_name.clone(),
            depth: consumer_callee.depth,
            ssa_blake3: consumer_callee.ssa_blake3.clone(),
            raw_text_blake3: consumer_callee.raw_text_blake3.clone(),
            text_blake3: consumer_callee.text_blake3.clone(),
            target_offset: w_callee.target_offset,
            byte_len: consumer_callee.text_bytes.len(),
            arity: consumer_callee.arity,
            static_stack_bytes: consumer_callee.static_stack_bytes,
            contract_blake3: consumer_callee.contract_blake3.clone(),
            selected_impl_ssa_blake3: consumer_callee
                .contract_blake3
                .as_ref()
                .map(|_| consumer_callee.ssa_blake3.clone()),
            selected_impl_text_blake3: consumer_callee
                .contract_blake3
                .as_ref()
                .map(|_| consumer_callee.text_blake3.clone()),
            isa_required: consumer_callee.isa_required,
            contract_max_stack_bytes: consumer_callee.contract_max_stack_bytes,
        });
    }

    let expected_stack = compute_expected_static_stack(&parsed.prog, &verified_callees);

    // Reject vacuous/contradictory EntryExtentPre declarations fail-closed before Lean invocation!
    validate_entry_extent_pre_non_vacuous(
        &parsed.entry_pre,
        expected_stack,
        DEFAULT_MAX_FEASIBLE_STACK_BYTES,
    )?;

    if witness.frame_bytes != parsed.prog.frame_bytes {
        return Err(PccElfError::new(
            "E_PCC_LINKED_STACK_BOUND_MISMATCH",
            format!(
                "witness frame_bytes ({}) disagrees with consumer-parsed frame_bytes ({})",
                witness.frame_bytes, parsed.prog.frame_bytes
            ),
        ));
    }

    if witness.static_stack_bound_bytes != expected_stack {
        return Err(PccElfError::new(
            "E_PCC_LINKED_STACK_BOUND_MISMATCH",
            format!(
                "witness static_stack_bound_bytes ({}) disagrees with consumer-computed staticStackBound ({expected_stack})",
                witness.static_stack_bound_bytes
            ),
        ));
    }

    if witness.caller_len == 0 || witness.caller_len > extracted_len {
        return Err(PccElfError::new(
            "E_PCC_LINKED_VERIFICATION_FAILED",
            format!(
                "witness caller_len ({}) out of bounds for extracted ELF PT_LOAD length ({extracted_len})",
                witness.caller_len
            ),
        ));
    }

    if witness.linked_text_len != extracted_len {
        return Err(PccElfError::new(
            "E_PCC_LINKED_WITNESS_MISMATCH",
            format!(
                "witness linked_text_len ({}) disagrees with extracted ELF PT_LOAD length ({extracted_len})",
                witness.linked_text_len
            ),
        ));
    }

    Ok((resolved_offsets, verified_callees, expected_stack))
}

fn static_stmt_step_bound_opt(stmt: &ScalarCallStmt) -> Option<u64> {
    match stmt {
        ScalarCallStmt::Nop => Some(0),
        ScalarCallStmt::SetConst { .. } | ScalarCallStmt::Copy { .. } => Some(2),
        ScalarCallStmt::BinOp { op, .. } => {
            let core = match op {
                noble_ssa::nssa_call_ir::ScalarBinOp::Eq
                | noble_ssa::nssa_call_ir::ScalarBinOp::Ne
                | noble_ssa::nssa_call_ir::ScalarBinOp::Ult
                | noble_ssa::nssa_call_ir::ScalarBinOp::Ule
                | noble_ssa::nssa_call_ir::ScalarBinOp::Slt
                | noble_ssa::nssa_call_ir::ScalarBinOp::Sle => 3u64,
                _ => 1u64,
            };
            Some(2 + core + 1)
        }
        ScalarCallStmt::Load { .. } => Some(4),
        ScalarCallStmt::Call { args, .. } => Some(args.len() as u64 + 2),
        ScalarCallStmt::IfNz {
            then_body,
            else_body,
            ..
        } => {
            let t = static_stmt_step_bound_opt(then_body)?;
            let e = static_stmt_step_bound_opt(else_body)?;
            Some(3u64.checked_add(t.checked_add(1)?.max(e))?)
        }
        ScalarCallStmt::ForLoop { .. } => None,
        ScalarCallStmt::Pair(a, b) => {
            static_stmt_step_bound_opt(a)?.checked_add(static_stmt_step_bound_opt(b)?)
        }
    }
}

/// Compute a sound static upper bound on caller steps when loop-free (matches `X86_64CallLinkSem.stepBound`).
pub fn compute_static_step_bound_opt(prog: &ScalarCallProg) -> Option<u64> {
    let body = static_stmt_step_bound_opt(&prog.body)?;
    6u64.checked_add(body)?.checked_add(4)
}

// ============================================================================
// Consumer-Owned Hash-Pinned Lean 4.35 Statement Generator
// ============================================================================

/// Compute BLAKE3 over the complete `X86_64CallLinkSem` Lean semantics source closure.
pub fn compute_call_link_semantics_blake3(proof_dir: &Path) -> Result<String, PccElfError> {
    let mut buf = Vec::new();
    for &mod_name in CALL_LINK_LEAN_MODULES {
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
    }
    Ok(blake3_domain(PCC_LINKED_SEMANTICS_DOMAIN, &buf))
}

fn fmt_lean_stmt(stmt: &ScalarCallStmt, out: &mut String, indent: usize) {
    match stmt {
        ScalarCallStmt::Nop => out.push_str(".nop"),
        ScalarCallStmt::SetConst { dst, imm } => {
            out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)"));
        }
        ScalarCallStmt::Copy { dst, src } => {
            out.push_str(&format!(".copy {dst} {src}"));
        }
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
            out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor()));
        }
        ScalarCallStmt::Load {
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(".load {} {dst} {base} {idx}", width.lean_ctor()));
        }
        ScalarCallStmt::Call {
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
        ScalarCallStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_lean_stmt(then_body, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_stmt(else_body, out, indent + 2);
            out.push(')');
        }
        ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let pad = " ".repeat(indent);
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_lean_stmt(body, out, indent + 2);
            out.push(')');
        }
        ScalarCallStmt::Pair(a, b) => {
            let pad = " ".repeat(indent);
            out.push_str(".pair\n");
            out.push_str(&format!("{pad}("));
            fmt_lean_stmt(a, out, indent + 2);
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_stmt(b, out, indent + 2);
            out.push(')');
        }
    }
}

fn fmt_lean_entry_pre(pre: &EntryExtentPre, out: &mut String) {
    out.push_str("  { readableConst := [");
    for (i, &(a, n)) in pre.readable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("],\n    writableConst := [");
    for (i, &(a, n)) in pre.writable_const.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {n})"));
    }
    out.push_str("],\n    readableSlices := [");
    for (i, &(p, l, m)) in pre.readable_slices.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({p}, {l}, {m})"));
    }
    out.push_str("],\n    readableTables := [");
    for (i, t) in pre.readable_tables.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let ptr_s = match t.indir_ptr_off {
            Some(v) => format!("some {v}"),
            None => "none".to_string(),
        };
        let len_s = match t.indir_len_off {
            Some(v) => format!("some {v}"),
            None => "none".to_string(),
        };
        out.push_str(&format!(
            "{{ baseArgIdx := {}, maskArgIdx := {}, strideShift := {}, maxMask := {}, indirPtrOff := {ptr_s}, indirLenOff := {len_s} }}",
            t.base_arg_idx, t.mask_arg_idx, t.stride_shift, t.max_mask
        ));
    }
    out.push_str("],\n    argBounds := [");
    for (i, &(a, lo, hi)) in pre.arg_bounds.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("({a}, {lo}, {hi})"));
    }
    out.push_str("] }\n");
}

fn fmt_lean_chunks(def_name: &str, bytes: &[u8], out: &mut String) {
    out.push_str(&format!("def {def_name} : List (List UInt8) := [\n"));
    let chunks: Vec<&[u8]> = bytes.chunks(LEAN_CODE_CHUNK_BYTES).collect();
    for (ci, chunk) in chunks.iter().enumerate() {
        out.push_str("  [");
        for (bi, &b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("0x{b:02x}"));
        }
        let comma = if ci + 1 < chunks.len() { "," } else { "" };
        out.push_str(&format!("]{comma}\n"));
    }
    out.push_str("]\n\n");
}

fn compute_expected_static_stack(prog: &ScalarCallProg, callees: &[VerifiedLinkedCalleeInfo]) -> usize {
    let max_callee = callees
        .iter()
        .map(|c| 8 + c.contract_max_stack_bytes.unwrap_or(c.static_stack_bytes))
        .max()
        .unwrap_or(0);
    8 + prog.frame_bytes + max_callee
}

/// Consumer-owned Lean 4.35 verification module renderer (EXCLUSIVE to `noble-pcc`!).
///
/// Binds the consumer-parsed `ScalarCallProg` + `EntryExtentPre` directly against the
/// loader-view `PT_LOAD` bytes extracted from the ELF64 binary, proving:
/// - `validateLinkedBinary_sound` (`ExecLinkedBinary` on the real extracted linked image!)
/// - `checkProgSafe_sound` (`EntryPreSat → ProgSafe`)
/// - Exact `staticStackBound`
/// - When `export_lifted_callee == true`, ALSO exports `caller_to_callee_contract` so
///   Depth-3+ callers can import this module's `.olean` without re-checking it!
pub fn render_consumer_linked_pcc_lean(
    mod_prefix: &str,
    parsed: &ParsedScalarCallFn,
    resolved_offsets: &[usize],
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    raw_linked_blake3: &str,
    export_lifted_callee: bool,
) -> Result<(String, usize), PccElfError> {
    validate_carrier_fn_name(mod_prefix)?;
    if parsed.callees.len() != resolved_offsets.len() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_WITNESS_MISMATCH",
            format!(
                "callee count mismatch: parsed {} vs witness offsets {}",
                parsed.callees.len(),
                resolved_offsets.len()
            ),
        ));
    }

    let mut extra_imports: BTreeSet<String> = BTreeSet::new();
    for c in &parsed.callees {
        match &c.origin {
            CalleeOrigin::Builtin {
                kind:
                    BuiltinCalleeKind::K1BaseScalar
                    | BuiltinCalleeKind::K1FastBitmask
                    | BuiltinCalleeKind::K1Avx2Lut,
            } => {
                extra_imports.insert("X86_64ContractSwapSem".to_string());
            }
            CalleeOrigin::Builtin { .. } => {}
            CalleeOrigin::CertifiedCaller { lean_module, .. } => {
                validate_carrier_fn_name(lean_module)?;
                extra_imports.insert(lean_module.clone());
            }
        }
    }

    let mut out = String::with_capacity(linked_image_bytes.len() * 6 + 4096);
    out.push_str("import X86_64CallLinkSem\n");
    for imp in &extra_imports {
        out.push_str(&format!("import {imp}\n"));
    }
    out.push_str("\n/-!\n");
    out.push_str(&format!(
        "  Consumer-owned hash-pinned NSSA-1.5 PCC verification module `{mod_prefix}`.\n"
    ));
    out.push_str("  Generated EXCLUSIVELY by trusted `crates/noble-pcc` from:\n");
    out.push_str("  - Consumer-parsed `.nssa` AST + `EntryExtentPre`\n");
    out.push_str("  - Loader-view ELF64 `PT_LOAD` executable bytes\n");
    out.push_str("  - Trusted BLAKE3 callee contracts (leaf or lifted depth>=2 `.olean`s)\n");
    out.push_str("-/\n\n");
    out.push_str("open NobleMemSem X86_64MemSem X86_64CallLinkSem\n\n");
    out.push_str("set_option maxRecDepth 4096\n\n");

    // 1. Program AST
    out.push_str(&format!("def {mod_prefix}Prog : ScalarCallProg :=\n"));
    out.push_str(&format!("  {{ numSlots := {},\n", parsed.prog.num_slots));
    out.push_str(&format!("    frameBytes := {},\n", parsed.prog.frame_bytes));
    out.push_str(&format!("    retSlot := {},\n", parsed.prog.ret_slot));
    out.push_str("    body := ");
    fmt_lean_stmt(&parsed.prog.body, &mut out, 6);
    out.push_str(" }\n\n");

    // 2. EntryExtentPre
    out.push_str(&format!("def {mod_prefix}EntryPre : EntryExtentPre :=\n"));
    fmt_lean_entry_pre(&parsed.entry_pre, &mut out);
    out.push('\n');

    // 3. Extracted loader-view caller & full linked-image byte chunks
    fmt_lean_chunks(&format!("{mod_prefix}CallerChunks"), caller_bytes, &mut out);
    fmt_lean_chunks(
        &format!("{mod_prefix}LinkedImageChunks"),
        linked_image_bytes,
        &mut out,
    );

    // 4. LinkedCallees (bound strictly to trusted leaf proofs or imported certified caller `.olean`s!)
    let mut frame_proofs: Vec<String> = Vec::with_capacity(parsed.callees.len());
    out.push_str(&format!("noncomputable def {mod_prefix}LinkedCallees : List LinkedCallee := [\n"));
    for (idx, (callee, &target_off)) in parsed
        .callees
        .iter()
        .zip(resolved_offsets.iter())
        .enumerate()
    {
        let comma = if idx + 1 < parsed.callees.len() { "," } else { "" };
        match &callee.origin {
            CalleeOrigin::Builtin { kind } => {
                let link_hash = callee.expected_call_hash();
                match kind {
                    BuiltinCalleeKind::K1BaseScalar
                    | BuiltinCalleeKind::K1FastBitmask
                    | BuiltinCalleeKind::K1Avx2Lut => {
                        let ctor = match kind {
                            BuiltinCalleeKind::K1BaseScalar => {
                                "X86_64ContractSwapSem.k1BaseLinkedCallee"
                            }
                            BuiltinCalleeKind::K1FastBitmask => {
                                "X86_64ContractSwapSem.k1FastLinkedCallee"
                            }
                            BuiltinCalleeKind::K1Avx2Lut => {
                                "X86_64ContractSwapSem.k1Avx2LinkedCallee"
                            }
                            _ => unreachable!(),
                        };
                        out.push_str(&format!("  {ctor} {target_off} \"{link_hash}\"{comma}\n"));
                        frame_proofs.push(format!(
                            "X86_64ContractSwapSem.byteClassScanner_frame_preserving \"{link_hash}\""
                        ));
                    }
                    _ => {
                        let (contract_fn, bytes_ident, exec_ident, sound_fn, frame_fn) = match kind
                        {
                            BuiltinCalleeKind::Fnv1aHashU8 => (
                                "fnv1aHashU8Contract",
                                "X86_64Fnv1aSem.fnv1aHashU8Bytes",
                                "execFnv1aCallee",
                                "fnv1a_hash_u8_callee_sound",
                                "fnv1a_frame_preserving",
                            ),
                            BuiltinCalleeKind::BytesEqAvx512 => (
                                "bytesEqAvx512Contract",
                                "X86_64MemEqSem.bytesEqAvx512Bytes",
                                "execBytesEqCallee",
                                "bytes_eq_avx512_callee_sound",
                                "bytesEq_frame_preserving",
                            ),
                            BuiltinCalleeKind::Rfc1071CksumU8 => (
                                "rfc1071CksumU8Contract",
                                "X86_64CksumSem.rfc1071CksumBytes",
                                "execCksumCallee",
                                "rfc1071_cksum_u8_callee_sound",
                                "rfc1071_frame_preserving",
                            ),
                            BuiltinCalleeKind::RespIndexLfAvx512 => {
                                return Err(PccElfError::new(
                                    "E_PCC_LINKED_UNSUPPORTED_CALLEE",
                                    "resp_index_lf_avx512 writes memory and requires explicit writable-frame lifting",
                                ));
                            }
                            BuiltinCalleeKind::K1BaseScalar
                            | BuiltinCalleeKind::K1FastBitmask
                            | BuiltinCalleeKind::K1Avx2Lut => unreachable!(),
                        };
                        out.push_str(&format!(
                            "  {{ targetOff := {target_off},\n    contract := {contract_fn} (fnHash := \"{link_hash}\"),\n    calleeBytes := {bytes_ident},\n    execFn := {exec_ident},\n    sound := {sound_fn} (fnHash := \"{link_hash}\") }}{comma}\n"
                        ));
                        frame_proofs.push(format!("{frame_fn} \"{link_hash}\""));
                    }
                }
            }
            CalleeOrigin::CertifiedCaller {
                lean_linked_callee_fn,
                lean_frame_theorem,
                ..
            } => {
                validate_carrier_fn_name(lean_linked_callee_fn)?;
                validate_carrier_fn_name(lean_frame_theorem)?;
                out.push_str(&format!(
                    "  {lean_linked_callee_fn} {target_off}{comma}\n"
                ));
                frame_proofs.push(lean_frame_theorem.clone());
            }
        }
    }
    out.push_str("]\n\n");

    let max_callee_stack = parsed
        .callees
        .iter()
        .map(|c| 8 + c.effective_stack_bytes())
        .max()
        .unwrap_or(0);
    let static_stack = 8 + parsed.prog.frame_bytes + max_callee_stack;

    // 5. Reflective validations via `rfl` (ZERO per-function tactics!)
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_validated :\n  validateLinkedBinary {mod_prefix}Prog {mod_prefix}LinkedCallees {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks = true := rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_prog_safe :\n  checkProgSafe {mod_prefix}Prog ({mod_prefix}LinkedCallees.map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre = true := rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_static_stack_bound :\n  staticStackBound {mod_prefix}Prog ({mod_prefix}LinkedCallees.map LinkedCallee.toLinkEntry) = {static_stack} := rfl\n\n"
    ));

    // 6. Callee frame-preservation discharge
    out.push_str(&format!(
        "theorem {mod_prefix}_callees_frame_preserving :\n  ∀ lc ∈ {mod_prefix}LinkedCallees, CalleeFramePreserving lc.contract := by\n"
    ));
    if frame_proofs.is_empty() {
        out.push_str("  intro lc hlc\n  cases hlc\n\n");
    } else if frame_proofs.len() == 1 {
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [{mod_prefix}LinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  subst hlc\n  exact {}\n\n",
            frame_proofs[0]
        ));
    } else {
        let disj_pattern = vec!["rfl"; frame_proofs.len()].join(" | ");
        out.push_str(&format!(
            "  intro lc hlc\n  simp only [{mod_prefix}LinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  rcases hlc with {disj_pattern}\n"
        ));
        for fp in &frame_proofs {
            out.push_str(&format!("  · exact {fp}\n"));
        }
        out.push('\n');
    }

    // 7. Top-level ExecLinkedBinary + EntryPre->ProgSafe + stepBound + StackMemDisjoint theorem!
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_binary_sound\n\
         \x20\x20(init : MemAbiInitState)\n\
         \x20\x20(writable : List MemRange)\n\
         \x20\x20(stackLimit : Nat)\n\
         \x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20(hstack : {static_stack} ≤ stackLimit)\n\
         \x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20(hpre : EntryPreSat {mod_prefix}EntryPre init writable) :\n\
         \x20\x20let linkTable := {mod_prefix}LinkedCallees.map LinkedCallee.toLinkEntry\n\
         \x20\x20let spec := evalScalarCallProg {mod_prefix}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20ExecLinkedBinary {mod_prefix}LinkedImageChunks.flatten {mod_prefix}LinkedCallees steps\n\
         \x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit) post ∧\n\
         \x20\x20\x20\x20steps ≤ stepBound {mod_prefix}Prog linkTable init ∧\n\
         \x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
         \x20\x20have hstack' : staticStackBound {mod_prefix}Prog ({mod_prefix}LinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [{mod_prefix}_static_stack_bound]; exact hstack\n\
         \x20\x20have hsafe := checkProgSafe_sound {mod_prefix}Prog ({mod_prefix}LinkedCallees.map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre\n\
         \x20\x20\x20\x20{mod_prefix}_prog_safe init writable hpre\n\
         \x20\x20have hres := validateLinkedBinary_sound {mod_prefix}Prog {mod_prefix}LinkedCallees {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks\n\
         \x20\x20\x20\x20{mod_prefix}_linked_validated {mod_prefix}_callees_frame_preserving init writable stackLimit halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only at hres\n\
         \x20\x20rw [{mod_prefix}_static_stack_bound] at hres\n\
         \x20\x20exact hres\n\n"
    ));

    // 8. Optional multi-level lifting (`caller_to_callee_contract`) for Depth-3+ composition!
    if export_lifted_callee {
        let arity = parsed.params.len();
        out.push_str(&format!(
            "theorem {mod_prefix}_arity_ok :\n  arityOkB {arity} {mod_prefix}Prog {mod_prefix}EntryPre = true := rfl\n\n"
        ));
        out.push_str(&format!(
            "theorem {mod_prefix}_lifted_frame_preserving :\n\
             \x20\x20CalleeFramePreserving\n\
             \x20\x20\x20\x20(callerToCalleeContract \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n\
             \x20\x20\x20\x20\x20\x20({mod_prefix}LinkedCallees.map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre {mod_prefix}_arity_ok) :=\n\
             \x20\x20callerToCalleeContract_frame_preserving \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n\
             \x20\x20\x20\x20{mod_prefix}LinkedCallees {mod_prefix}EntryPre {mod_prefix}_arity_ok {mod_prefix}_prog_safe {mod_prefix}_callees_frame_preserving\n\n"
        ));
        out.push_str(&format!(
            "noncomputable def {mod_prefix}_as_linked_callee (targetOff : Nat) : LinkedCallee :=\n\
             \x20\x20caller_to_callee_contract \"{raw_linked_blake3}\" {arity} targetOff\n\
             \x20\x20\x20\x20{mod_prefix}Prog {mod_prefix}LinkedCallees {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks {mod_prefix}EntryPre\n\
             \x20\x20\x20\x20{mod_prefix}_arity_ok {mod_prefix}_linked_validated {mod_prefix}_prog_safe {mod_prefix}_callees_frame_preserving\n\n"
        ));
    }

    out.push_str(&format!("#print axioms {mod_prefix}_linked_binary_sound\n"));
    Ok((out, static_stack))
}

// ============================================================================
// Subprocess Sandbox, Olean Cache, Axiom Audit & Strict 8 MB `nanoda_bin` Runner
// ============================================================================

#[cfg(unix)]
fn set_mode(path: &Path, mode: u32) {
    let _ = fs::set_permissions(path, fs::Permissions::from_mode(mode));
}

#[cfg(not(unix))]
fn set_mode(_path: &Path, _mode: u32) {}

struct LinkedSandbox {
    root: PathBuf,
    cwd: PathBuf,
    home: PathBuf,
    tmp: PathBuf,
}

impl LinkedSandbox {
    fn create(tag: &str) -> Result<Self, PccElfError> {
        let pid = std::process::id();
        let seq = LINKED_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("noble_pcc_linked_{tag}_{pid}_{seq}"));
        let cwd = root.join("cwd");
        let home = root.join("home");
        let tmp = root.join("tmp");
        for dir in [&root, &cwd, &home, &tmp] {
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            builder.create(dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating sandbox dir {}: {e}", dir.display()),
                )
            })?;
            set_mode(dir, 0o700);
        }
        Ok(Self {
            root,
            cwd,
            home,
            tmp,
        })
    }
}

impl Drop for LinkedSandbox {
    fn drop(&mut self) {
        set_mode(&self.cwd, 0o700);
        set_mode(&self.home, 0o700);
        set_mode(&self.root, 0o700);
        let _ = fs::remove_dir_all(&self.root);
    }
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

fn ensure_call_link_oleans(
    proof_dir: &Path,
    lean_bin: &Path,
    semantics_blake3: &str,
    explicit_olean_dir: Option<&Path>,
    sandbox: &LinkedSandbox,
) -> Result<PathBuf, PccElfError> {
    let olean_dir = match explicit_olean_dir {
        Some(p) => {
            fs::create_dir_all(p).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating olean dir {}: {e}", p.display()),
                )
            })?;
            p.to_path_buf()
        }
        None => {
            let root = resolve_private_olean_cache_root()?;
            let dir = root.join(format!("calllink_{}", &semantics_blake3[..16]));
            fs::create_dir_all(&dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating private olean cache dir {}: {e}", dir.display()),
                )
            })?;
            set_mode(&dir, 0o700);
            dir
        }
    };

    for &mod_name in CALL_LINK_LEAN_MODULES {
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        if olean_path.exists() {
            continue;
        }
        let src_path = proof_dir.join(format!("{mod_name}.lean"));
        let tmp_olean = olean_dir.join(format!(
            ".{mod_name}.olean.tmp.{}.{}",
            std::process::id(),
            LINKED_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let mut cmd = Command::new(lean_bin);
        cmd.arg("-R")
            .arg(proof_dir)
            .arg("-o")
            .arg(&tmp_olean)
            .arg(&src_path);
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            &[olean_dir.as_path()],
        );
        let out = run_cmd_timeout(
            cmd,
            LINKED_OLEAN_BUILD_TIMEOUT_MS,
            &format!("lean -o {mod_name}.olean"),
        )?;
        if !out.success || out.exit_code != Some(0) {
            let _ = fs::remove_file(&tmp_olean);
            return Err(PccElfError::new(
                "E_PCC_PROOF_LIB_BUILD_FAILED",
                format!(
                    "failed compiling `{mod_name}.lean` into private olean cache (exit {:?})",
                    out.exit_code
                ),
            )
            .with_lean_details(
                out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", out.stdout, out.stderr)),
            ));
        }
        fs::rename(&tmp_olean, &olean_path).map_err(|e| {
            let _ = fs::remove_file(&tmp_olean);
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed moving `{mod_name}.olean` into place: {e}"),
            )
        })?;
    }

    Ok(olean_dir)
}

fn is_pure_kernel_axiom(ax: &str) -> bool {
    matches!(ax, "propext" | "Classical.choice" | "Quot.sound")
}

/// Parse `#print axioms <theorem_name>` output and enforce STRICT pure-kernel axioms
/// (`⊆ ["propext", "Classical.choice", "Quot.sound"]`, `0 sorryAx`, `0` native axioms).
pub fn parse_and_validate_pure_kernel_axioms(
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
    required_theorem: &str,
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
                            .or_else(|| part.get("i").and_then(|v| v.as_u64()).map(|n| n.to_string()))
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
    if !found_theorems.contains(required_theorem) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!("export closure omits required theorem `{required_theorem}`"),
        ));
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

/// Run `leanexport` + `nanoda_bin` under **strict 8 MB stack (`stack_size_bytes: 8_388_608`)**
/// and `unpermitted_axiom_hard_error: true`!
fn run_independent_nanoda_strict_8mb(
    lean_bin: &Path,
    olean_paths: &[&Path],
    mod_name: &str,
    theorem_name: &str,
    sandbox: &LinkedSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<LinkedNanodaReport, PccElfError> {
    let ind_tools = resolve_and_verify_independent_kernel_tools(lean_bin, trust)?;
    let export_path = sandbox.root.join(format!("{mod_name}.export.ndjson"));

    let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
    exp_cmd.arg(mod_name).arg("--").arg(theorem_name);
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
        inspect_export_closure(&export_path, theorem_name)?;

    let cfg_path = sandbox.root.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": NANODA_STRICT_STACK_BYTES,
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
            format!("nanoda_bin (8 MB stack) rejected export (exit {:?})", nan_out.exit_code),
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

    Ok(LinkedNanodaReport {
        nanoda_passed: true,
        nanoda_ms: nan_out.elapsed_ms,
        nanoda_declarations_checked: checked,
        nanoda_stack_size_bytes: NANODA_STRICT_STACK_BYTES,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes,
        export_blake3,
        export_format_version: format_version,
        axioms,
        leanexport_sha256: ind_tools.leanexport_sha256,
        nanoda_sha256: ind_tools.nanoda_sha256,
    })
}

// ============================================================================
// Main Consumer Entrypoint: `run_verify_linked_pcc`
// ============================================================================

/// Consumer-owned zero-trust linked-ELF PCC verifier (`noble-pcc verify-linked-pcc`).
///
/// NEVER calls `noble-lower`. Independently parses `.nssa`, extracts `PT_LOAD` bytes from the
/// ELF64 `.so`, resolves callees strictly by BLAKE3 hash from `noble-pcc`'s trusted store,
/// generates the hash-pinned Lean 4.35 statement (`validateLinkedBinary_sound` +
/// `checkProgSafe_sound`), runs pinned Lean 4.35 + optional `nanoda_bin` (strict 8 MB stack),
/// and optionally registers the verified caller (`caller_to_callee_contract`) for Depth-3+ use!
pub fn run_verify_linked_pcc(
    args: &VerifyLinkedPccArgs,
) -> Result<VerifyLinkedPccReceipt, PccElfError> {
    run_verify_linked_pcc_with_profile(args, TargetIsaProfile::X86_64Avx512)
}

/// Consumer-owned zero-trust linked-ELF PCC verifier (`noble-pcc verify-linked-pcc`) with explicit
/// target hardware ISA eligibility check (`--target-profile x86_64-baseline|x86_64-avx2|x86_64-avx512`).
pub fn run_verify_linked_pcc_with_profile(
    args: &VerifyLinkedPccArgs,
    target_profile: TargetIsaProfile,
) -> Result<VerifyLinkedPccReceipt, PccElfError> {
    // Step 1: Compute semantics closure BLAKE3, load trusted callee store (7 built-in leaf
    // kernels + any certified callers), and verify EVERY imported certified caller's `.olean`
    // digest + cryptographic binding `(ssa_blake3, text_blake3, contract_digest,
    // semantics_closure_blake3)` BEFORE any `.olean` directory ever enters `LEAN_PATH`!
    let semantics_blake3 = compute_call_link_semantics_blake3(&args.proof_dir)?;
    let mut registry = CalleeRegistry::with_builtin_and_store(args.callee_store.as_deref())
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    let mut callee_olean_dirs: Vec<PathBuf> = Vec::new();
    for rec in registry.all() {
        if matches!(rec.origin, CalleeOrigin::CertifiedCaller { .. }) {
            let dir_buf = verify_certified_callee_olean_binding(rec, &semantics_blake3)?;
            if !callee_olean_dirs.contains(&dir_buf) {
                callee_olean_dirs.push(dir_buf);
            }
        }
    }

    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SSA_IO",
            format!("failed reading {}: {e}", args.ssa_path.display()),
        )
    })?;
    let default_parsed = parse_nssa_call_fn(&ssa_source, &registry)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    // Step 2: Independently parse strictly data-only untrusted link witness.
    let witness_raw = fs::read_to_string(&args.witness_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_WITNESS_IO",
            format!("failed reading {}: {e}", args.witness_path.display()),
        )
    })?;
    let witness = parse_linked_witness_data_only(&witness_raw)?;

    // Step 2B: Resolve & validate any `@contract#<contract_blake3>` verified late-binding impls
    // fail-closed against trusted `ContractRegistry`, stack ceiling, and `target_profile` (`InstallOK`).
    let parsed = resolve_contract_bound_witness_impls(
        &ssa_source,
        &default_parsed,
        &witness,
        &registry,
        target_profile,
    )?;

    // Step 3: Independently extract loader-view executable `PT_LOAD` bytes from `--elf`.
    let elf_bytes = fs::read(&args.elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_ELF_IO",
            format!("failed reading {}: {e}", args.elf_path.display()),
        )
    })?;
    let sym_to_extract = args.elf_symbol.as_deref().unwrap_or(&parsed.fn_name);
    let extracted = match extract_elf_symbol_text_with_max_bytes(
        &elf_bytes,
        sym_to_extract,
        MAX_PCC_LINKED_TEXT_BYTES,
    ) {
        Ok(ex) => ex,
        Err(err) if err.code == "E_PCC_DYNSYM_MISSING" || err.code == "E_PCC_SYMBOL_MISSING" => {
            return Err(PccElfError::new(
                "E_PCC_LINKED_VERIFICATION_FAILED",
                format!(
                    "ELF artifact does not export consumer-requested symbol `{sym_to_extract}` (possible artifact swap): {}",
                    err.message
                ),
            ));
        }
        Err(err) => return Err(err),
    };

    // Step 4: Validate EntryExtentPre non-vacuity, witness stack bounds, and callee hashes
    // against consumer-resolved trusted BLAKE3 callees.
    // Note: We do NOT pre-check instruction byte contents in Rust — we hand the ACTUAL
    // extracted ELF bytes straight into Lean's `validateLinkedBinary_sound` so Lean 4.35
    // itself catches any tampered caller byte, tampered `call rel32`, tampered callee byte,
    // or shifted offset!
    let (resolved_offsets, verified_callees, expected_stack) =
        validate_linked_witness_and_entry_pre(&parsed, &witness, extracted.bytes.len())?;

    let caller_bytes = &extracted.bytes[..witness.caller_len];
    let linked_image_bytes = &extracted.bytes;
    let raw_linked_blake3 = blake3::hash(linked_image_bytes).to_hex().to_string();
    let linked_text_blake3 = hash_pcc_text_bytes(linked_image_bytes);
    let vaddr_start = Some(extracted.vaddr);
    let vaddr_end = extracted
        .vaddr
        .checked_add(linked_image_bytes.len() as u64);
    let static_step_bound = compute_static_step_bound_opt(&parsed.prog);

    // Step 5: Consumer generates the hash-pinned Lean 4.35 statement itself!
    let mod_name = format!("NoblePccLinked_{}", &raw_linked_blake3[..16]);
    let export_lifted = args.register_store.is_some();
    let (lean_stmt, static_stack_bound_bytes) = render_consumer_linked_pcc_lean(
        &mod_name,
        &parsed,
        &resolved_offsets,
        caller_bytes,
        linked_image_bytes,
        &raw_linked_blake3,
        export_lifted,
    )?;
    let stmt_blake3 = blake3_domain(PCC_LINKED_STMT_DOMAIN, lean_stmt.as_bytes());
    debug_assert_eq!(static_stack_bound_bytes, expected_stack);

    // Step 6: Verify SHA-256-pinned Lean 4.35 toolchain & compile `X86_64CallLinkSem` `.olean`s.
    let verified_tc = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;
    let sandbox = LinkedSandbox::create("verify")?;
    let base_olean_dir = ensure_call_link_oleans(
        &args.proof_dir,
        &verified_tc.lean_bin,
        &semantics_blake3,
        args.olean_dir.as_deref(),
        &sandbox,
    )?;

    // Write consumer-generated Lean module into isolated sandbox `cwd` (required by `lean -o`).
    let lean_file = sandbox.cwd.join(format!("{mod_name}.lean"));
    fs::write(&lean_file, lean_stmt.as_bytes()).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed writing consumer Lean file: {e}"),
        )
    })?;
    let compiled_olean = sandbox.cwd.join(format!("{mod_name}.olean"));

    let mut lean_paths: Vec<&Path> = vec![base_olean_dir.as_path()];
    for d in &callee_olean_dirs {
        lean_paths.push(d.as_path());
    }

    let mut lean_cmd = Command::new(&verified_tc.lean_bin);
    if args.independent_kernel || export_lifted {
        lean_cmd.arg("-o").arg(&compiled_olean);
    }
    lean_cmd.arg(&lean_file);
    apply_scrubbed_lean_env_with_paths(
        &mut lean_cmd,
        &verified_tc.lean_bin,
        &sandbox.cwd,
        &sandbox.home,
        &sandbox.tmp,
        &lean_paths,
    );

    let lean_out = run_cmd_timeout(lean_cmd, args.timeout_ms, "lean (linked PCC)")?;
    let lean_ms = lean_out.elapsed_ms;
    let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr);
    if !lean_out.success || lean_out.exit_code != Some(0) {
        // Distinguish `checkProgSafe` rejection from `validateLinkedBinary` rejection cleanly!
        let err_code = if combined.contains("checkProgSafe")
            && !combined.contains("validateLinkedBinary")
        {
            "E_PCC_PROG_SAFETY_FAILED"
        } else {
            "E_PCC_LINKED_VERIFICATION_FAILED"
        };
        return Err(PccElfError::new(
            err_code,
            format!(
                "consumer-owned Lean 4.35 verification rejected `{}` (exit {:?})",
                parsed.fn_name, lean_out.exit_code
            ),
        )
        .with_lean_details(lean_ms, Vec::new(), Some(combined)));
    }

    // Step 7: Strict pure-kernel axiom audit (`⊆ ["propext", "Classical.choice", "Quot.sound"]`).
    let theorem_name = format!("{mod_name}_linked_binary_sound");
    let axioms = parse_and_validate_pure_kernel_axioms(&lean_out.stdout, &theorem_name)?;

    // Step 8: Optional independent Rust Lean kernel `nanoda_bin` (strict 8 MB stack!).
    let independent_kernel_recheck = if args.independent_kernel {
        let mut exp_paths = lean_paths.clone();
        exp_paths.push(sandbox.cwd.as_path());
        let report = run_independent_nanoda_strict_8mb(
            &verified_tc.lean_bin,
            &exp_paths,
            &mod_name,
            &theorem_name,
            &sandbox,
            args.timeout_ms,
            &args.trust,
        )?;
        Some(report)
    } else {
        None
    };

    // Step 9: Optional registration into trusted callee store (for Depth-3+ composition!).
    let mut registered_in_store = false;
    let mut registered_lean_module = None;
    if let Some(ref store_path) = args.register_store {
        let store_olean_dir = store_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .join("oleans");
        fs::create_dir_all(&store_olean_dir).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed creating store olean dir: {e}"),
            )
        })?;
        let dest_olean = store_olean_dir.join(format!("{mod_name}.olean"));
        fs::copy(&compiled_olean, &dest_olean).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed persisting verified callee olean: {e}"),
            )
        })?;
        let olean_bytes = fs::read(&dest_olean).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed reading persisted callee olean: {e}"),
            )
        })?;
        let olean_blake3 = blake3::hash(&olean_bytes).to_hex().to_string();

        let canon_olean_dir = fs::canonicalize(&store_olean_dir).unwrap_or(store_olean_dir);
        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.clone(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                olean_dir: Some(canon_olean_dir.display().to_string()),
                olean_blake3: Some(olean_blake3.clone()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            raw_text_blake3: raw_linked_blake3.clone(),
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{theorem_name}"),
            canonical_ssa_source: ssa_source,
            text_bytes: linked_image_bytes.to_vec(),
            text_hex: bytes_to_hex(linked_image_bytes),
            text_blake3: linked_text_blake3.clone(),
            arity: parsed.params.len(),
            static_stack_bytes: static_stack_bound_bytes,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: parsed
                .callees
                .iter()
                .map(|c| c.isa_required)
                .max()
                .unwrap_or(IsaRequirement::BaselineX86_64),
        };
        let binding = write_callee_olean_binding(
            &canon_olean_dir,
            &rec,
            &olean_blake3,
            &semantics_blake3,
        )?;
        rec.precond_summary = format!(
            "EntryExtentPre(depth={};binding={})",
            parsed.depth, binding.binding_blake3
        );
        registry
            .register_record(rec)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        registry
            .save_certified_store(store_path)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        registered_in_store = true;
        registered_lean_module = Some(mod_name);
    }

    Ok(VerifyLinkedPccReceipt {
        schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
        status: "verified".to_string(),
        verified: true,
        trust_model: format!(
            "consumer-owned-statement-binder + loader-view-PT_LOAD + pure-Lean-4.35 + nanoda-8MB + verified-late-binding ({})",
            target_profile.as_str()
        ),
        fn_name: parsed.fn_name,
        depth: parsed.depth,
        ssa_blake3: parsed.canonical_ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        caller_len: caller_bytes.len(),
        linked_text_len: linked_image_bytes.len(),
        frame_bytes: parsed.prog.frame_bytes,
        static_stack_bound_bytes,
        linked_text_blake3,
        raw_linked_text_blake3: raw_linked_blake3,
        verified_linked_text_hex: bytes_to_hex(linked_image_bytes),
        vaddr_start,
        vaddr_end,
        static_step_bound,
        callees: verified_callees,
        lean_binary_sha256: verified_tc.lean_binary_sha256,
        lean_ms,
        axioms,
        independent_kernel_recheck,
        registered_in_store,
        registered_lean_module,
    })
}

pub fn default_linked_proof_dir() -> PathBuf {
    PathBuf::from(DEFAULT_PROOF_DIR)
}

pub fn default_linked_lean_bin() -> PathBuf {
    PathBuf::from(DEFAULT_LEAN_BIN)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn witness_parser_rejects_smuggled_lean_tactics_and_unknown_keys() {
        let smuggled = r#"{
            "schema": "noble-linked-call-witness/v1",
            "fn_name": "evil",
            "caller_len": 64,
            "linked_text_len": 128,
            "frame_bytes": 64,
            "static_stack_bound_bytes": 80,
            "callees": [],
            "lean_proof_tactic": "sorry"
        }"#;
        let err = parse_linked_witness_data_only(smuggled).expect_err("must reject tactic");
        assert_eq!(err.code, "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN");

        let unknown = r#"{
            "schema": "noble-linked-call-witness/v1",
            "fn_name": "evil",
            "caller_len": 64,
            "linked_text_len": 128,
            "frame_bytes": 64,
            "static_stack_bound_bytes": 80,
            "callees": [],
            "extra_smuggled": true
        }"#;
        let err2 = parse_linked_witness_data_only(unknown).expect_err("must reject unknown key");
        assert_eq!(err2.code, "E_PCC_UNTRUSTED_TACTIC_FORBIDDEN");
    }

    #[test]
    fn pure_kernel_axiom_parser_rejects_native_and_sorry_axioms() {
        let ok = parse_and_validate_pure_kernel_axioms(
            "'foo_linked_binary_sound' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
            "foo_linked_binary_sound",
        )
        .expect("pure axioms ok");
        assert_eq!(ok, vec!["propext", "Classical.choice", "Quot.sound"]);

        let bad_native = parse_and_validate_pure_kernel_axioms(
            "'foo_linked_binary_sound' depends on axioms: [propext, Lean.ofReduceBool]\n",
            "foo_linked_binary_sound",
        )
        .expect_err("must reject Lean.ofReduceBool");
        assert_eq!(bad_native.code, "E_PCC_FORBIDDEN_AXIOM");

        let bad_sorry = parse_and_validate_pure_kernel_axioms(
            "'foo_linked_binary_sound' depends on axioms: [sorryAx]\n",
            "foo_linked_binary_sound",
        )
        .expect_err("must reject sorryAx");
        assert_eq!(bad_sorry.code, "E_PCC_FORBIDDEN_AXIOM");
    }

    #[test]
    fn consumer_statement_renderer_binds_validate_linked_binary_and_check_prog_safe() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn mid_demo(buf.u8 %buf, %n: i64, %salt: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %b0 = buf.load.u8 %buf, 0
  %x = i64.xor %h, %salt
  %y = i64.add %x, %b0
  ret %y
}
"#;
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse");
        let (lean, stack) = render_consumer_linked_pcc_lean(
            "NoblePccLinked_0123456789abcdef",
            &parsed,
            &[256],
            &[0x90; 240],
            &[0x90; 304],
            "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
            true,
        )
        .expect("render");
        assert!(stack >= 8 + parsed.prog.frame_bytes + 8);
        assert!(lean.contains("validateLinkedBinary_sound"));
        assert!(lean.contains("checkProgSafe_sound"));
        assert!(lean.contains("caller_to_callee_contract"));
        assert!(lean.contains("StackMemDisjoint"));
        assert!(lean.contains("stepBound"));
        assert!(!lean.contains("import Lean"));
    }

    #[test]
    fn forged_olean_under_valid_callee_hash_name_is_rejected_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn mid_demo(buf.u8 %buf, %n: i64, %salt: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %b0 = buf.load.u8 %buf, 0
  %x = i64.xor %h, %salt
  %y = i64.add %x, %b0
  ret %y
}
"#;
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse");
        let text_bytes = vec![0x90u8; 64];
        let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(&text_bytes);
        let mod_name = format!("NoblePccLinked_{}", &raw_text_blake3[..16]);
        let semantics_blake3 = "12".repeat(32);

        let sandbox = LinkedSandbox::create("forged_olean_test").expect("sandbox");
        let olean_path = sandbox.cwd.join(format!("{mod_name}.olean"));
        let legit_olean_bytes = b"LEGIT_OLEAN_PAYLOAD_V1";
        fs::write(&olean_path, legit_olean_bytes).expect("write legit olean");
        let legit_olean_hash = blake3::hash(legit_olean_bytes).to_hex().to_string();

        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.clone(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                olean_dir: Some(sandbox.cwd.display().to_string()),
                olean_blake3: Some(legit_olean_hash.clone()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            raw_text_blake3: raw_text_blake3.clone(),
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{mod_name}_linked_binary_sound"),
            canonical_ssa_source: src.to_string(),
            text_bytes,
            text_hex: bytes_to_hex(&[0x90u8; 64]),
            text_blake3,
            arity: parsed.params.len(),
            static_stack_bytes: 8 + parsed.prog.frame_bytes + 8,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: IsaRequirement::BaselineX86_64,
        };
        let binding =
            write_callee_olean_binding(&sandbox.cwd, &rec, &legit_olean_hash, &semantics_blake3)
                .expect("write binding");
        rec.precond_summary = format!(
            "EntryExtentPre(depth={};binding={})",
            parsed.depth, binding.binding_blake3
        );

        // Positive control: authentic `.olean` + matching `(ssa, text, contract, semantics)` passes.
        verify_certified_callee_olean_binding(&rec, &semantics_blake3)
            .expect("legit callee olean passes");

        // Negative control 1A: Different semantics_closure_blake3 -> REJECT!
        let wrong_sem = "ff".repeat(32);
        let err_sem = verify_certified_callee_olean_binding(&rec, &wrong_sem)
            .expect_err("must reject stale semantics closure");
        assert_eq!(err_sem.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");

        // Negative control 1B: Forged `.olean` written under the exact same valid hash filename!
        fs::write(&olean_path, b"FORGED_OLEAN_WITH_SORRY_AXIOM").expect("write forged olean");
        let err_forged = verify_certified_callee_olean_binding(&rec, &semantics_blake3)
            .expect_err("must reject forged olean under valid hash name");
        assert_eq!(err_forged.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");

        // Negative control 1C: Attacker omits `olean_blake3` in CalleeStoreFile (fail-open attempt) -> REJECT!
        fs::write(&olean_path, legit_olean_bytes).expect("restore legit olean");
        let mut rec_missing_pin = rec.clone();
        if let CalleeOrigin::CertifiedCaller {
            ref mut olean_blake3,
            ..
        } = rec_missing_pin.origin
        {
            *olean_blake3 = None;
        }
        let err_unpinned = verify_certified_callee_olean_binding(&rec_missing_pin, &semantics_blake3)
            .expect_err("must reject missing olean_blake3 pin");
        assert_eq!(err_unpinned.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");
    }

    #[test]
    fn vacuous_entry_extent_pre_is_rejected_fail_closed() {
        // Negative control 5A: lo > hi on argBounds -> E_PCC_VACUOUS_ENTRY_PRE
        let pre_inverted = EntryExtentPre {
            arg_bounds: vec![(1, 100, 50)],
            ..EntryExtentPre::default()
        };
        let err = validate_entry_extent_pre_non_vacuous(
            &pre_inverted,
            64,
            DEFAULT_MAX_FEASIBLE_STACK_BYTES,
        )
        .expect_err("must reject lo > hi");
        assert_eq!(err.code, "E_PCC_VACUOUS_ENTRY_PRE");

        // Negative control 5B: contradictory argBounds lower bound vs readableSlices maxLen
        let pre_contra_maxlen = EntryExtentPre {
            arg_bounds: vec![(1, 200, 500)],
            readable_slices: vec![(0, 1, 100)],
            ..EntryExtentPre::default()
        };
        let err2 = validate_entry_extent_pre_non_vacuous(
            &pre_contra_maxlen,
            64,
            DEFAULT_MAX_FEASIBLE_STACK_BYTES,
        )
        .expect_err("must reject contradictory maxLen");
        assert_eq!(err2.code, "E_PCC_VACUOUS_ENTRY_PRE");

        // Negative control 5C: invalid argIdx >= 4
        let pre_bad_arg = EntryExtentPre {
            readable_const: vec![(4, 16)],
            ..EntryExtentPre::default()
        };
        let err3 = validate_entry_extent_pre_non_vacuous(
            &pre_bad_arg,
            64,
            DEFAULT_MAX_FEASIBLE_STACK_BYTES,
        )
        .expect_err("must reject argIdx >= 4");
        assert_eq!(err3.code, "E_PCC_VACUOUS_ENTRY_PRE");

        // Negative control 5D: zero feasible stack headroom
        let pre_ok = EntryExtentPre {
            arg_bounds: vec![(1, 0, 1024)],
            readable_slices: vec![(0, 1, 1024)],
            ..EntryExtentPre::default()
        };
        let err4 = validate_entry_extent_pre_non_vacuous(&pre_ok, 64, 64)
            .expect_err("must reject zero stack headroom");
        assert_eq!(err4.code, "E_PCC_VACUOUS_ENTRY_PRE");

        // Positive control: structurally satisfiable EntryExtentPre passes cleanly.
        validate_entry_extent_pre_non_vacuous(&pre_ok, 64, DEFAULT_MAX_FEASIBLE_STACK_BYTES)
            .expect("satisfiable EntryExtentPre passes");
    }

    #[test]
    fn under_claimed_static_stack_bound_in_witness_is_rejected_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn mid_demo(buf.u8 %buf, %n: i64, %salt: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %b0 = buf.load.u8 %buf, 0
  %x = i64.xor %h, %salt
  %y = i64.add %x, %b0
  ret %y
}
"#;
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse");
        let callee = &parsed.callees[0];
        let true_bound = 8 + parsed.prog.frame_bytes + (8 + callee.static_stack_bytes);
        let linked_len = 256 + callee.text_bytes.len();

        let make_witness = |claimed_bound: usize| LinkedCallWitness {
            schema: LINKED_CALL_WITNESS_SCHEMA.to_string(),
            fn_name: parsed.fn_name.clone(),
            caller_len: 256,
            linked_text_len: linked_len,
            frame_bytes: parsed.prog.frame_bytes,
            static_stack_bound_bytes: claimed_bound,
            callees: vec![noble_ssa::nssa_call_ir::LinkedCalleeWitness {
                callee_idx: 0,
                name: callee.canonical_name.clone(),
                ssa_blake3: callee.ssa_blake3.clone(),
                raw_text_blake3: callee.raw_text_blake3.clone(),
                text_blake3: callee.text_blake3.clone(),
                target_offset: 256,
                byte_len: callee.text_bytes.len(),
                arity: callee.arity,
                static_stack_bytes: callee.static_stack_bytes,
                contract_blake3: None,
            }],
        };

        // Positive control: exact bound passes.
        let (_, _, bound) =
            validate_linked_witness_and_entry_pre(&parsed, &make_witness(true_bound), linked_len)
                .expect("exact stack bound passes");
        assert_eq!(bound, true_bound);

        // Negative control 6: under-claimed static_stack_bound (bound - 1) -> REJECT!
        let err = validate_linked_witness_and_entry_pre(
            &parsed,
            &make_witness(true_bound - 1),
            linked_len,
        )
        .expect_err("must reject under-claimed static_stack_bound");
        assert_eq!(err.code, "E_PCC_LINKED_STACK_BOUND_MISMATCH");
    }

    #[test]
    fn contract_verified_late_binding_and_fail_closed_error_codes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let contracts_json = list_contracts_json();
        assert_eq!(contracts_json["status"], "ok");
        assert_eq!(contracts_json["contract_count"], 5);

        let bcs_hash = noble_ssa::nssa_call_ir::BYTE_CLASS_SCANNER_CONTRACT_BLAKE3;
        let src = format!(
            "@pre readable_slice 0 2 1048576\n\
             @pre writable_const 1 8\n\
             fn scan_wire(buf.u8 %buf, buf %out_stats, %n: i64) -> i64 {{\n\
               %cnt = call @contract#{} (%buf, %out_stats, %n)\n\
               ret %cnt\n\
             }}\n",
            bcs_hash
        );
        let default_parsed = parse_nssa_call_fn(&src, &reg).expect("default parse");

        let make_witness_for = |impl_rec: &CalleeRecord,
                                contract_field: Option<String>,
                                stack_override: Option<usize>| {
            let static_stack_bytes = stack_override.unwrap_or(impl_rec.static_stack_bytes);
            let linked_len = 256 + impl_rec.text_bytes.len();
            LinkedCallWitness {
                schema: LINKED_CALL_WITNESS_SCHEMA.to_string(),
                fn_name: default_parsed.fn_name.clone(),
                caller_len: 256,
                linked_text_len: linked_len,
                frame_bytes: default_parsed.prog.frame_bytes,
                static_stack_bound_bytes: 8 + default_parsed.prog.frame_bytes + (8 + 8),
                callees: vec![noble_ssa::nssa_call_ir::LinkedCalleeWitness {
                    callee_idx: 0,
                    name: impl_rec.canonical_name.clone(),
                    ssa_blake3: impl_rec.ssa_blake3.clone(),
                    raw_text_blake3: impl_rec.raw_text_blake3.clone(),
                    text_blake3: impl_rec.text_blake3.clone(),
                    target_offset: 256,
                    byte_len: impl_rec.text_bytes.len(),
                    arity: impl_rec.arity,
                    static_stack_bytes,
                    contract_blake3: contract_field,
                }],
            }
        };

        // Positive controls: all 3 proved k1 impls pass under x86_64-avx2 with identical caller_ssa_blake3!
        for kind in [
            BuiltinCalleeKind::K1BaseScalar,
            BuiltinCalleeKind::K1FastBitmask,
            BuiltinCalleeKind::K1Avx2Lut,
        ] {
            let rec = reg.get_builtin(kind);
            let w = make_witness_for(rec, Some(bcs_hash.to_string()), None);
            let resolved = resolve_contract_bound_witness_impls(
                &src,
                &default_parsed,
                &w,
                &reg,
                TargetIsaProfile::X86_64Avx2,
            )
            .expect("admitted k1 impl passes under x86_64-avx2");
            assert_eq!(resolved.canonical_ssa_blake3, default_parsed.canonical_ssa_blake3);
            let (lean_src, bound) = render_consumer_linked_pcc_lean(
                "TestK1Swap",
                &resolved,
                &[256],
                &[0x90u8; 32],
                &[0x90u8; 64],
                &"11".repeat(32),
                false,
            )
            .expect("render lean");
            assert!(lean_src.contains("import X86_64ContractSwapSem"));
            assert_eq!(bound, 8 + resolved.prog.frame_bytes + 16);
        }

        // Hardware ISA gate (`InstallOK`): k1_avx2_lut rejected under x86_64-baseline, scalar passes!
        let rec_avx2 = reg.get_builtin(BuiltinCalleeKind::K1Avx2Lut);
        let w_avx2 = make_witness_for(rec_avx2, Some(bcs_hash.to_string()), None);
        let err_isa = resolve_contract_bound_witness_impls(
            &src,
            &default_parsed,
            &w_avx2,
            &reg,
            TargetIsaProfile::X86_64Baseline,
        )
        .expect_err("must reject AVX2 impl on x86_64-baseline");
        assert_eq!(err_isa.code, "E_PCC_CONTRACT_ISA_UNSUPPORTED");

        let rec_fast = reg.get_builtin(BuiltinCalleeKind::K1FastBitmask);
        let w_fast = make_witness_for(rec_fast, Some(bcs_hash.to_string()), None);
        resolve_contract_bound_witness_impls(
            &src,
            &default_parsed,
            &w_fast,
            &reg,
            TargetIsaProfile::X86_64Baseline,
        )
        .expect("baseline k1_fast_bitmask passes under x86_64-baseline");

        // Negative control A: wrong-contract substitution (`fnv1a_hash_u8` into `byte_class_scanner`) -> E_PCC_CONTRACT_MISMATCH
        let rec_fnv = reg.get_builtin(BuiltinCalleeKind::Fnv1aHashU8);
        let w_wrong_impl = make_witness_for(rec_fnv, Some(bcs_hash.to_string()), None);
        let err_wrong = resolve_contract_bound_witness_impls(
            &src,
            &default_parsed,
            &w_wrong_impl,
            &reg,
            TargetIsaProfile::X86_64Avx512,
        )
        .expect_err("must reject wrong-contract impl");
        assert_eq!(err_wrong.code, "E_PCC_CONTRACT_MISMATCH");

        // Negative control B: witness lies about `contract_blake3` -> E_PCC_CONTRACT_MISMATCH
        let w_lie = make_witness_for(rec_fast, Some("00".repeat(32)), None);
        let err_lie = resolve_contract_bound_witness_impls(
            &src,
            &default_parsed,
            &w_lie,
            &reg,
            TargetIsaProfile::X86_64Avx512,
        )
        .expect_err("must reject forged contract_blake3");
        assert_eq!(err_lie.code, "E_PCC_CONTRACT_MISMATCH");

        // Negative control C: unknown/unverified impl -> E_PCC_CONTRACT_IMPL_UNVERIFIED
        let mut w_unverified = make_witness_for(rec_fast, Some(bcs_hash.to_string()), None);
        w_unverified.callees[0].name = "rogue_unproved_scanner".to_string();
        w_unverified.callees[0].ssa_blake3 = "aa".repeat(32);
        w_unverified.callees[0].raw_text_blake3 = "bb".repeat(32);
        let err_unv = resolve_contract_bound_witness_impls(
            &src,
            &default_parsed,
            &w_unverified,
            &reg,
            TargetIsaProfile::X86_64Avx512,
        )
        .expect_err("must reject unverified impl");
        assert_eq!(err_unv.code, "E_PCC_CONTRACT_IMPL_UNVERIFIED");

        // Negative control D: impl stack exceeds contract max_stack_bytes (8 B) -> E_PCC_CONTRACT_STACK_EXCEEDED
        let w_stack = make_witness_for(rec_fast, Some(bcs_hash.to_string()), Some(64));
        let err_stk = resolve_contract_bound_witness_impls(
            &src,
            &default_parsed,
            &w_stack,
            &reg,
            TargetIsaProfile::X86_64Avx512,
        )
        .expect_err("must reject stack overflow over contract max");
        assert_eq!(err_stk.code, "E_PCC_CONTRACT_STACK_EXCEEDED");
    }
}
