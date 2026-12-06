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
    parse_nssa_call_fn, parse_nssa_call_fn_with_contract_impls, Blake3Hex, BuiltinCalleeKind,
    CalleeMemoryEffect, CalleeOrigin, CalleeRecord, CalleeRegistrationOutcome, CalleeRegistry,
    CalleeStoreLock, CalleeStorePriorPin, CodeBodySubrange, ContractRegistry, EntryExtentPre,
    IsaRequirement, LinkedCallWitness, ParsedScalarCallFn, ScalarCallProg, ScalarCallStmt,
    TargetIsaProfile, LINKED_CALL_WITNESS_SCHEMA,
};
use noble_ssa::nssa_store_world_ir::validate_code_body_subranges;
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes, PccElfError};

use crate::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, extract_elf_dynamic_symbol_text_loader_view_only,
    resolve_and_verify_independent_kernel_tools, resolve_and_verify_lean_toolchain,
    resolve_private_olean_cache_root, validate_carrier_fn_name, LeanTrustOptions,
    DEFAULT_LEAN_BIN, DEFAULT_PROOF_DIR, MAX_PCC_LINKED_TEXT_BYTES,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_LIBLEANSHARED_435_SHA256,
};
use crate::pcc_store_world::{
    parse_expected_dest_store_pin, publish_immutable_no_replace, validate_callee_store_pin,
    write_unique_exclusive_tmp, ExpectedDestStorePin,
};
use crate::release::check::{
    classify_trust_model, is_release_pinned_trust, BoundObligation, DevDiagnostic,
    LinkedObligationInput, ReleaseChecker,
};
use crate::release::custody::{
    ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL,
};
use crate::release::receipt::ReleaseReceipt;

/// Schema tag for `verify-linked-pcc` verification receipts.
pub const PCC_LINKED_RECEIPT_SCHEMA: &str = "noble-pcc-linked-verify/v1";

/// Schema tag for persisted `.olean` callee cryptographic binding sidecars.
pub const CALLEE_OLEAN_BINDING_SCHEMA: &str = "noble-pcc-callee-olean-binding/v1";

/// Domain tag for hashing consumer-generated Lean statement text (`stmt_blake3`).
pub const PCC_LINKED_STMT_DOMAIN: &str = "noble-pcc-linked-stmt/v1";

/// Domain tag for hashing the `X86_64CallLinkSem` Lean source closure.
pub const PCC_LINKED_SEMANTICS_DOMAIN: &str = "noble-pcc-linked-semantics/v1";

/// Compiled-in cryptographic BLAKE3 pin of the `X86_64CallLinkSem` + `X86_64ContractSwapSem`
/// Lean 4.35 semantics source closure (`CALL_LINK_LEAN_MODULES` under
/// `verification/gpu-lower/proofs/`).
///
/// Update this single constant whenever any module in `CALL_LINK_LEAN_MODULES` is updated on
/// `main`. Any `--proof-dir` whose semantics closure hash disagrees is rejected fail-closed with
/// `E_PCC_SEMANTICS_PIN_MISMATCH` unless `--allow-unpinned-semantics` is explicitly passed (which
/// marks `trust_model = "unpinned-dev"`).
pub const PINNED_CALL_LINK_SEMANTICS_BLAKE3: &str =
    "6f02c65748639bd36814156fd477958847fe4270e6dbd33c0cf668e9459083cb";

/// Schema tag for the base `.olean` cache sidecar manifest written by `ensure_call_link_oleans`.
pub const BASE_OLEANS_MANIFEST_SCHEMA: &str = "noble-pcc-calllink-base-oleans/v1";

/// Filename of the cryptographic sidecar manifest stored inside the base `.olean` cache dir.
pub const BASE_OLEANS_MANIFEST_FILENAME: &str = "base-oleans-manifest.json";

/// Domain tag for authenticating `BaseOleansManifest`.
pub const BASE_OLEANS_MANIFEST_DOMAIN: &str = "noble-pcc-calllink-base-oleans-manifest/v1";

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

/// Minimum timeout (ms) for full `--fresh` independent-kernel replay (`leanchecker-paranoid` + `nanoda_bin`).
const LINKED_INDEPENDENT_KERNEL_TIMEOUT_MS: u64 = 600_000;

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
    /// Consumer-pinned BLAKE3 hex digest of the `--callee-store` JSON snapshot (R12 P1 #1).
    pub expected_callee_store_blake3: Option<String>,
    /// Require `--expected-callee-store-blake3` whenever `--callee-store` is supplied.
    pub require_pinned_store: bool,
    /// Diagnostic-only opt-in to import an unpinned `--callee-store` (downgrades `trust_model`
    /// to `"unpinned-dev"`, suppresses `authenticated_base_olean_pins`, forbidden on `--register-store`).
    pub allow_unpinned_callee_store: bool,
    /// Optional trusted callee store JSON file to register this verified caller into (depth-2 -> depth-3).
    pub register_store: Option<PathBuf>,
    /// Expected prior state of `--register-store` (`<HEX>` or `"absent"`, R12 P1 #3).
    pub expected_dest_store_blake3: Option<String>,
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
    /// Exact non-padding verified machine-code subranges `[start_offset, end_offset)` relative to
    /// this callee's base offset `0` (`R28 P1 #1`, `R28 P1-B`). Always explicitly required and
    /// non-empty (`[[0, byte_len)]` for atomic leaf callees; recursive non-padding body intervals
    /// for composite nested scalar linked callees).
    pub body_subranges: Vec<CodeBodySubrange>,
}

/// Compute exact sorted, non-overlapping non-padding `CodeBodySubrange`s relative to base `0`
/// for a scalar linked PCC artifact (`[0, caller_len)` PLUS every direct callee's translated
/// `body_subranges`, excluding both outer and nested internal alignment padding; `R28 P1 #1`).
///
/// Fails closed with `E_PCC_LINKED_MISSING_BODY_SUBRANGES` if any callee has empty or invalid
/// `body_subranges` (ZERO silent full-span fallback!).
pub fn compute_linked_body_subranges(
    caller_len: usize,
    linked_len: usize,
    callees: &[VerifiedLinkedCalleeInfo],
) -> Result<Vec<CodeBodySubrange>, PccElfError> {
    if caller_len == 0 || caller_len > linked_len {
        return Err(PccElfError::new(
            "E_PCC_LINKED_WITNESS_MISMATCH",
            format!("linked caller_len ({caller_len}) outside [1, {linked_len}]"),
        ));
    }

    let mut ordered: Vec<&VerifiedLinkedCalleeInfo> = callees.iter().collect();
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
                "E_PCC_LINKED_WITNESS_MISMATCH",
                format!(
                    "linked callee[{}] (`{}`) has zero byte_len",
                    c.callee_idx, c.name
                ),
            ));
        }
        if c.target_offset < prev_callee_end {
            return Err(PccElfError::new(
                "E_PCC_LINKED_WITNESS_MISMATCH",
                format!(
                    "linked callee[{}] (`{}`) target_offset ({}) overlaps previous range end ({prev_callee_end})",
                    c.callee_idx, c.name, c.target_offset
                ),
            ));
        }
        let end_off = c.target_offset.checked_add(c.byte_len).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_LINKED_WITNESS_MISMATCH",
                format!(
                    "linked callee[{}] (`{}`) offset+len overflow",
                    c.callee_idx, c.name
                ),
            )
        })?;
        if end_off > linked_len {
            return Err(PccElfError::new(
                "E_PCC_LINKED_WITNESS_MISMATCH",
                format!(
                    "linked callee[{}] (`{}`) slice [{}..{end_off}) exceeds linked_len ({linked_len})",
                    c.callee_idx, c.name, c.target_offset
                ),
            ));
        }
        prev_callee_end = end_off;

        let base = c.target_offset as u64;
        if c.body_subranges.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_LINKED_MISSING_BODY_SUBRANGES",
                format!(
                    "linked callee[{}] (`{}`) has empty body_subranges (silent full-span fallback is forbidden)",
                    c.callee_idx, c.name
                ),
            ));
        }
        validate_code_body_subranges(
            &c.body_subranges,
            c.byte_len as u64,
            &format!("linked callee[{}] (`{}`)", c.callee_idx, c.name),
        )
        .map_err(|e| PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", e.message))?;
        for sub in &c.body_subranges {
            let CodeBodySubrange {
                start_offset,
                end_offset,
            } = *sub;
            let s = base.checked_add(start_offset).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_LINKED_WITNESS_MISMATCH",
                    format!(
                        "linked callee[{}] (`{}`) body_subrange start overflow",
                        c.callee_idx, c.name
                    ),
                )
            })?;
            let e = base.checked_add(end_offset).ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_LINKED_WITNESS_MISMATCH",
                    format!(
                        "linked callee[{}] (`{}`) body_subrange end overflow",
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

    validate_code_body_subranges(&subranges, linked_len as u64, "linked PCC artifact")
        .map_err(|e| PccElfError::new("E_PCC_LINKED_WITNESS_MISMATCH", e.message))?;
    Ok(subranges)
}

/// Verifier-emitted canonical call-site-to-callee binding in deterministic source order
/// (`site_0`, `site_1`, ...) for exact 1-to-1 site-level linkset depgraph closure (R23 P1 #1).
///
/// Two genuine call sites invoking the same callee emit two distinct entries (`site_0`, `site_1`)
/// pointing to that callee's index and hashes.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct VerifiedCallSiteInfo {
    pub site_id: String,
    pub callee_index: usize,
    pub callee_fn: String,
    pub callee_code_blake3: String,
    pub callee_ssa_blake3: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee_contract_blake3: Option<String>,
}

/// Collect verifier-emitted canonical call-site entries (`site_0`, `site_1`, ...) directly from
/// a consumer-parsed `ScalarCallStmt` in deterministic left-to-right source order (R23 P1 #1).
pub fn collect_verified_linked_call_sites(
    stmt: &ScalarCallStmt,
    verified_callees: &[VerifiedLinkedCalleeInfo],
) -> Result<Vec<VerifiedCallSiteInfo>, PccElfError> {
    fn visit(
        stmt: &ScalarCallStmt,
        verified_callees: &[VerifiedLinkedCalleeInfo],
        out: &mut Vec<VerifiedCallSiteInfo>,
    ) -> Result<(), PccElfError> {
        match stmt {
            ScalarCallStmt::Nop
            | ScalarCallStmt::SetConst { .. }
            | ScalarCallStmt::Copy { .. }
            | ScalarCallStmt::BinOp { .. }
            | ScalarCallStmt::Load { .. } => Ok(()),
            ScalarCallStmt::Call { callee_idx, .. } => {
                let callee = verified_callees.get(*callee_idx).ok_or_else(|| {
                    PccElfError::new(
                        "E_PCC_LINKED_WITNESS_MISMATCH",
                        format!(
                            "call site {} references callee_idx {} out of bounds (callees.len() = {})",
                            out.len(),
                            callee_idx,
                            verified_callees.len()
                        ),
                    )
                })?;
                if callee.callee_idx != *callee_idx {
                    return Err(PccElfError::new(
                        "E_PCC_LINKED_WITNESS_MISMATCH",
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
                    callee_contract_blake3: callee.contract_blake3.clone(),
                });
                Ok(())
            }
            ScalarCallStmt::IfNz {
                then_body,
                else_body,
                ..
            } => {
                visit(then_body, verified_callees, out)?;
                visit(else_body, verified_callees, out)
            }
            ScalarCallStmt::ForLoop { body, .. } => visit(body, verified_callees, out),
            ScalarCallStmt::Pair(a, b) => {
                visit(a, verified_callees, out)?;
                visit(b, verified_callees, out)
            }
        }
    }

    let mut sites = Vec::new();
    visit(stmt, verified_callees, &mut sites)?;
    Ok(sites)
}

/// Independent `nanoda_bin` (strict 8 MB stack) + `leanchecker-paranoid --fresh` recheck report
/// for linked PCC verification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LinkedNanodaReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    #[serde(default)]
    pub leanchecker_paranoid_passed: bool,
    #[serde(default)]
    pub leanchecker_paranoid_ms: u64,
    #[serde(default)]
    pub leanchecker_paranoid_sha256: String,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    /// Exact BLAKE3 digest of the `leanexport` NDJSON payload for this verification run (`R35 P2-3`).
    ///
    /// When `--register-store` is used, `CalleeRecord.export_blake3` pins this exact lifted
    /// registration export digest; strict coverage reports therefore require the matching
    /// registration receipt's `export_blake3` (ordinary unlifted verification runs intentionally
    /// produce a distinct export digest).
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
    /// Verifier-emitted canonical call-site-to-callee map in deterministic source order
    /// (`site_0`, `site_1`, ...) for exact 1-to-1 site-level linkset closure (R23 P1 #1).
    #[serde(default)]
    pub call_sites: Vec<VerifiedCallSiteInfo>,
    /// Complete sorted deduplicated transitive ISA feature set union across caller and ALL
    /// direct & transitive callees (preserving orthogonal features such as `avx2`, `popcnt`,
    /// `bmi1`, `bmi2`, `avx512bw`, `avx512f` without `.max()` loss, R19 P1 #2).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub transitive_isa_required: Vec<String>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    /// Honest disclosure of whether `_inclusive_resource_sound` (`validateLinkedBinary_inclusive_sound`)
    /// was generated, axiom-audited, and verified (`true` for built-in leaf callees and lifted
    /// `CertifiedCaller` callees exporting `caller_to_callee_contract_resource_sound`).
    #[serde(default)]
    pub inclusive_resource_verified: bool,
    /// Honest disclosure of whether `_entry_pre_nonvacuous` (`checkEntryExtentPreSat_sound_full`)
    /// was generated, axiom-audited, and dual-kernel verified, proving the caller's entry
    /// precondition + stack alignment/disjointness is constructively satisfiable (non-vacuous).
    #[serde(default)]
    pub entry_pre_nonvacuous_verified: bool,
    /// Observed per-module BLAKE3 digests of the base semantics `.olean`s used in this run.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub base_olean_pins: BTreeMap<String, String>,
    /// Authenticated per-module BLAKE3 digests of the base semantics `.olean`s, populated ONLY
    /// when `base_oleans_authenticated == true`, `semantics_pinned && !allow_unpinned_semantics`,
    /// AND strict pinned release Lean 4.35 trust hold (R11 P1 #2/#3).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub authenticated_base_olean_pins: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<LinkedNanodaReport>,
    pub registered_in_store: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub registered_lean_module: Option<String>,
    /// Canonical BLAKE3 digest of the persisted store index JSON after `--register-store` commit (R12 P1 #1/#3).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub store_index_blake3: Option<String>,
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
    #[serde(default)]
    pub independent_kernel_verified: bool,
    #[serde(default)]
    pub trust_model: String,
    pub binding_blake3: String,
}

/// Authenticated in-memory `.olean` bytes with a private constructor so staging and
/// `--register-store` publication can ONLY consume bytes that were either freshly compiled in a
/// private sandbox or authenticated against a cryptographic BLAKE3 pin (making destination re-read
/// a Rust compile error).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOleanBytes {
    bytes: Vec<u8>,
    blake3: String,
}

impl VerifiedOleanBytes {
    /// Read and hash an `.olean` produced inside a private sandbox directory.
    pub(crate) fn from_private_sandbox_build(path: &Path) -> Result<Self, PccElfError> {
        let bytes = fs::read(path).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!(
                    "failed reading private sandbox olean `{}`: {e}",
                    path.display()
                ),
            )
        })?;
        let blake3 = blake3::hash(&bytes).to_hex().to_string();
        Ok(Self { bytes, blake3 })
    }

    /// Authenticate `.olean` bytes against an expected BLAKE3 digest fail-closed.
    pub(crate) fn from_authenticated_bytes(
        bytes: Vec<u8>,
        expected_blake3: &str,
        err_code: &'static str,
        context: &str,
    ) -> Result<Self, PccElfError> {
        let actual = blake3::hash(&bytes).to_hex().to_string();
        if actual != expected_blake3 {
            return Err(PccElfError::new(
                err_code,
                format!(
                    "{context}: expected BLAKE3 {expected_blake3}, actual BLAKE3 is {actual}"
                ),
            ));
        }
        Ok(Self {
            bytes,
            blake3: actual,
        })
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn blake3(&self) -> &str {
        &self.blake3
    }
}

/// Consumer-derived canonical Lean identifiers for a `CalleeOrigin::CertifiedCaller`.
///
/// Constructible ONLY from a validated `lean_module` (and checked against disk records via
/// `derive_and_validate`), NEVER directly from untrusted disk strings. The Lean renderer accepts
/// `&CanonicalCalleeIdentifiers` so unvalidated/swapped `lean_linked_callee_fn`,
/// `lean_frame_theorem`, or `lean_resource_theorem` identifiers are a Rust compile error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalCalleeIdentifiers {
    lean_module: String,
    lean_linked_callee_fn: String,
    lean_frame_theorem: String,
    lean_resource_theorem: String,
}

impl CanonicalCalleeIdentifiers {
    /// Derive canonical lifted Lean identifiers strictly from a validated `lean_module`.
    pub fn from_validated_module(lean_module: &str) -> Result<Self, PccElfError> {
        validate_carrier_fn_name(lean_module)?;
        Ok(Self {
            lean_module: lean_module.to_string(),
            lean_linked_callee_fn: format!("{lean_module}_as_linked_callee"),
            lean_frame_theorem: format!("{lean_module}_lifted_frame_preserving"),
            lean_resource_theorem: format!("{lean_module}_lifted_resource_sound"),
        })
    }

    /// Derive canonical identifiers from `lean_module` and fail-closed with
    /// `E_PCC_CALLEE_BINDING_MISMATCH` if any persisted record field deviates or omits
    /// `lean_resource_theorem`.
    pub fn derive_and_validate(
        lean_module: &str,
        record_linked_callee_fn: &str,
        record_frame_theorem: &str,
        record_resource_theorem: Option<&str>,
    ) -> Result<Self, PccElfError> {
        let canon = Self::from_validated_module(lean_module).map_err(|e| {
            PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!("invalid certified callee lean_module `{lean_module}`: {}", e.message),
            )
        })?;
        if record_linked_callee_fn != canon.lean_linked_callee_fn {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` lean_linked_callee_fn `{record_linked_callee_fn}` disagrees with canonical `{}`",
                    canon.lean_linked_callee_fn
                ),
            ));
        }
        if record_frame_theorem != canon.lean_frame_theorem {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` lean_frame_theorem `{record_frame_theorem}` disagrees with canonical `{}`",
                    canon.lean_frame_theorem
                ),
            ));
        }
        match record_resource_theorem {
            Some(res) if res == canon.lean_resource_theorem => Ok(canon),
            Some(res) => Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` lean_resource_theorem `{res}` disagrees with canonical `{}`",
                    canon.lean_resource_theorem
                ),
            )),
            None => Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!(
                    "certified callee `{lean_module}` missing required lean_resource_theorem `{}`",
                    canon.lean_resource_theorem
                ),
            )),
        }
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn lean_linked_callee_fn(&self) -> &str {
        &self.lean_linked_callee_fn
    }

    pub fn lean_frame_theorem(&self) -> &str {
        &self.lean_frame_theorem
    }

    pub fn lean_resource_theorem(&self) -> &str {
        &self.lean_resource_theorem
    }
}

/// Domain tag for non-colliding linked `.olean` module identity (`NoblePccLinked_<16hex>`).
/// Commits to the full semantic contract + linked text digest + semantics closure digest so
/// two distinct contracts for identical machine bytes NEVER share a `.olean` filename!
pub const PCC_LINKED_MODULE_IDENTITY_DOMAIN: &str = "noble-linked-module/v1";

/// Exhaustively append every field of `ParsedScalarCallFn` (ZERO `..` wildcard) into `buf`
/// so adding any field to `ParsedScalarCallFn` is an immediate Rust compile error.
fn append_parsed_scalar_call_fn_canonical(
    buf: &mut Vec<u8>,
    parsed_fn: &ParsedScalarCallFn,
) -> Result<(), PccElfError> {
    let ParsedScalarCallFn {
        fn_name,
        params,
        entry_pre,
        prog,
        callees,
        depth,
        canonical_ssa_blake3,
    } = parsed_fn;

    buf.extend_from_slice(fn_name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(*depth as u64).to_le_bytes());
    buf.extend_from_slice(canonical_ssa_blake3.as_bytes());
    buf.push(0);

    for (label, bytes) in [
        (
            "params",
            serde_json::to_vec(params).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee params for contract digest: {e}"),
                )
            })?,
        ),
        (
            "entry_pre",
            serde_json::to_vec(entry_pre).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee entry_pre for contract digest: {e}"),
                )
            })?,
        ),
        (
            "prog",
            serde_json::to_vec(prog).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee prog for contract digest: {e}"),
                )
            })?,
        ),
        (
            "callees",
            serde_json::to_vec(callees).map_err(|e| {
                PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!("failed serializing callee dependency graph for contract digest: {e}"),
                )
            })?,
        ),
    ] {
        buf.extend_from_slice(label.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(&bytes);
        buf.push(0);
    }
    Ok(())
}

/// Compute the deterministic, non-colliding Lean module name `NoblePccLinked_<16hex>` keyed on
/// `blake3("noble-linked-module/v1", semantic_contract_digest || linked_text_blake3 || semantics_blake3)[..16]`.
///
/// Never keys on `blake3(linked_bytes)[..16]` alone: two distinct contracts (e.g. different
/// `entry_pre` bounds, stack ceilings, or callees) for identical machine bytes produce distinct
/// module names and coexist cleanly in the same callee store without overwriting each other.
pub fn compute_linked_module_name(
    parsed_fn: &ParsedScalarCallFn,
    arity: usize,
    static_stack_bytes: usize,
    memory_effect: CalleeMemoryEffect,
    isa_required: IsaRequirement,
    linked_text_blake3: &str,
    semantics_blake3: &str,
) -> Result<String, PccElfError> {
    let mut sem_buf = Vec::new();
    sem_buf.extend_from_slice(&(arity as u64).to_le_bytes());
    sem_buf.extend_from_slice(&(static_stack_bytes as u64).to_le_bytes());
    sem_buf.push(memory_effect.canonical_tag());
    sem_buf.push(0);
    sem_buf.extend_from_slice(isa_required.as_str().as_bytes());
    sem_buf.push(0);
    append_parsed_scalar_call_fn_canonical(&mut sem_buf, parsed_fn)?;
    let semantic_contract_digest = blake3_domain(PCC_CALLEE_CONTRACT_DOMAIN, &sem_buf);

    let mut mod_buf = Vec::new();
    mod_buf.extend_from_slice(semantic_contract_digest.as_bytes());
    mod_buf.push(0);
    mod_buf.extend_from_slice(linked_text_blake3.as_bytes());
    mod_buf.push(0);
    mod_buf.extend_from_slice(semantics_blake3.as_bytes());
    let mod_hash = blake3_domain(PCC_LINKED_MODULE_IDENTITY_DOMAIN, &mod_buf);
    Ok(format!("NoblePccLinked_{}", &mod_hash[..16]))
}

/// Recompute the expected non-colliding `NoblePccLinked_<16hex>` module name for a persisted
/// `CalleeOrigin::CertifiedCaller` record under `semantics_blake3`.
pub fn compute_linked_module_name_for_record(
    rec: &CalleeRecord,
    semantics_blake3: &str,
) -> Result<String, PccElfError> {
    let CalleeOrigin::CertifiedCaller { parsed_fn, .. } = &rec.origin else {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            "compute_linked_module_name_for_record called on non-CertifiedCaller",
        ));
    };
    compute_linked_module_name(
        parsed_fn,
        rec.arity,
        rec.static_stack_bytes,
        rec.memory_effect,
        rec.isa_required,
        &rec.text_blake3,
        semantics_blake3,
    )
}

/// Compute a canonical domain-separated BLAKE3 digest of a certified callee's exported contract.
///
/// Exhaustively destructures EVERY field of outer `CalleeRecord`, `CalleeOrigin`, AND nested
/// `ParsedScalarCallFn` (ZERO `..` wildcards) so adding ANY new field to any of these structs
/// is an immediate Rust compile error until explicitly handled.
pub fn compute_callee_contract_digest(rec: &CalleeRecord) -> Result<String, PccElfError> {
    let CalleeRecord {
        origin,
        canonical_name,
        depth,
        ssa_blake3,
        stmt_blake3,
        semantics_blake3,
        raw_text_blake3,
        lean_contract_ident,
        lean_theorem,
        canonical_ssa_source,
        text_bytes,
        text_hex,
        text_blake3,
        body_subranges,
        arity,
        static_stack_bytes,
        memory_effect,
        precond_summary,
        isa_required,
        independent_kernel_verified,
        trust_model,
        export_blake3,
    } = rec;

    // `text_bytes`/`text_hex` are cryptographically bound via `raw_text_blake3`/`text_blake3`
    // (verified by `verify_record_integrity`), `canonical_ssa_source` is bound via `ssa_blake3` +
    // `parsed_fn.prog`, and `precond_summary` embeds the resulting `binding_blake3` after this
    // digest is computed; explicitly bind them here with ZERO `..` wildcard.
    let _ = (canonical_ssa_source, text_bytes, text_hex, precond_summary);

    let mut buf = Vec::new();
    buf.extend_from_slice(canonical_name.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(*depth as u64).to_le_bytes());
    buf.extend_from_slice(&(*arity as u64).to_le_bytes());
    buf.extend_from_slice(&(*static_stack_bytes as u64).to_le_bytes());
    buf.push(memory_effect.canonical_tag());
    buf.push(0);
    buf.extend_from_slice(isa_required.as_str().as_bytes());
    buf.push(0);
    buf.extend_from_slice(ssa_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(stmt_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(semantics_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(raw_text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(text_blake3.as_bytes());
    buf.push(0);
    buf.extend_from_slice(&(body_subranges.len() as u64).to_le_bytes());
    for sub in body_subranges {
        let CodeBodySubrange {
            start_offset,
            end_offset,
        } = *sub;
        buf.extend_from_slice(&start_offset.to_le_bytes());
        buf.extend_from_slice(&end_offset.to_le_bytes());
    }
    buf.extend_from_slice(lean_contract_ident.as_bytes());
    buf.push(0);
    buf.extend_from_slice(lean_theorem.as_bytes());
    buf.push(0);
    buf.push(if *independent_kernel_verified { 1 } else { 0 });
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
    match origin {
        CalleeOrigin::Builtin { kind } => {
            buf.push(0);
            buf.extend_from_slice(format!("{kind:?}").as_bytes());
        }
        CalleeOrigin::CertifiedCaller {
            depth: origin_depth,
            lean_module,
            lean_linked_callee_fn,
            lean_frame_theorem,
            lean_resource_theorem,
            olean_dir,
            olean_blake3,
            parsed_fn,
        } => {
            buf.push(1);
            buf.extend_from_slice(&(*origin_depth as u64).to_le_bytes());
            buf.extend_from_slice(lean_module.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_linked_callee_fn.as_bytes());
            buf.push(0);
            buf.extend_from_slice(lean_frame_theorem.as_bytes());
            buf.push(0);
            match lean_resource_theorem {
                Some(res_thm) => {
                    buf.push(1);
                    buf.extend_from_slice(res_thm.as_bytes());
                }
                None => {
                    buf.push(0);
                }
            }
            buf.push(0);
            // `olean_dir` is a host-local path and `olean_blake3` is separately bound by
            // `compute_callee_olean_binding_blake3`; explicitly bind them with ZERO `..` wildcard.
            let _ = (olean_dir, olean_blake3);

            append_parsed_scalar_call_fn_canonical(&mut buf, parsed_fn)?;
        }
    }
    Ok(blake3_domain(PCC_CALLEE_CONTRACT_DOMAIN, &buf))
}

fn combine_memory_effects(a: CalleeMemoryEffect, b: CalleeMemoryEffect) -> CalleeMemoryEffect {
    match (a, b) {
        (CalleeMemoryEffect::ReadOnly, other) | (other, CalleeMemoryEffect::ReadOnly) => other,
        (CalleeMemoryEffect::WritesOutOffsetsU64, _)
        | (_, CalleeMemoryEffect::WritesOutOffsetsU64) => CalleeMemoryEffect::WritesOutOffsetsU64,
        (CalleeMemoryEffect::WritesOutStatsU64, CalleeMemoryEffect::WritesOutStatsU64) => {
            CalleeMemoryEffect::WritesOutStatsU64
        }
    }
}

fn derive_resolved_callee_memory_effect(
    callee: &noble_ssa::nssa_call_ir::ResolvedCallee,
    registry: Option<&CalleeRegistry>,
) -> CalleeMemoryEffect {
    if let Some(reg) = registry {
        if let Some(rec) = reg.all().iter().find(|r| {
            r.ssa_blake3 == callee.ssa_blake3 && r.raw_text_blake3 == callee.raw_text_blake3
        }) {
            return rec.memory_effect;
        }
    }
    match &callee.origin {
        CalleeOrigin::Builtin { kind } => match kind {
            BuiltinCalleeKind::Fnv1aHashU8
            | BuiltinCalleeKind::BytesEqAvx512
            | BuiltinCalleeKind::Rfc1071CksumU8 => CalleeMemoryEffect::ReadOnly,
            BuiltinCalleeKind::RespIndexLfAvx512 => CalleeMemoryEffect::WritesOutOffsetsU64,
            BuiltinCalleeKind::K1BaseScalar
            | BuiltinCalleeKind::K1FastBitmask
            | BuiltinCalleeKind::K1Avx2Lut => CalleeMemoryEffect::WritesOutStatsU64,
        },
        CalleeOrigin::CertifiedCaller {
            depth: _,
            lean_module: _,
            lean_linked_callee_fn: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            parsed_fn,
        } => {
            derive_caller_memory_effect_opt(parsed_fn, registry)
        }
    }
}

fn derive_caller_memory_effect_opt(
    parsed: &ParsedScalarCallFn,
    registry: Option<&CalleeRegistry>,
) -> CalleeMemoryEffect {
    let mut effect = CalleeMemoryEffect::ReadOnly;
    for callee in &parsed.callees {
        effect = combine_memory_effects(
            effect,
            derive_resolved_callee_memory_effect(callee, registry),
        );
    }
    effect
}

/// Transitively derive a lifted caller's `CalleeMemoryEffect` from all callees it invokes.
/// Never hardcodes `ReadOnly` when any transitive callee performs memory writes.
pub fn derive_caller_memory_effect(
    parsed: &ParsedScalarCallFn,
    registry: &CalleeRegistry,
) -> CalleeMemoryEffect {
    derive_caller_memory_effect_opt(parsed, Some(registry))
}

/// Compute the composite cryptographic binding digest tying a persisted `.olean` file to
/// `(ssa_blake3, text_blake3, contract_digest, semantics_closure_blake3, lean_module,
/// independent_kernel_verified, trust_model)`.
pub struct CalleeOleanBindingDigestInput<'a> {
    pub olean_blake3: &'a str,
    pub ssa_blake3: &'a str,
    pub text_blake3: &'a str,
    pub contract_digest: &'a str,
    pub semantics_closure_blake3: &'a str,
    pub lean_module: &'a str,
    pub independent_kernel_verified: bool,
    pub trust_model: &'a str,
}

pub fn compute_callee_olean_binding_blake3(input: CalleeOleanBindingDigestInput<'_>) -> String {
    let CalleeOleanBindingDigestInput {
        olean_blake3,
        ssa_blake3,
        text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
        independent_kernel_verified,
        trust_model,
    } = input;
    let ind_flag = if independent_kernel_verified { "1" } else { "0" };
    let mut buf = Vec::new();
    for part in [
        olean_blake3,
        ssa_blake3,
        text_blake3,
        contract_digest,
        semantics_closure_blake3,
        lean_module,
        ind_flag,
        trust_model,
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
    if !rec.independent_kernel_verified {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            format!(
                "cannot persist callee `{}` without independent_kernel_verified=true",
                rec.canonical_name
            ),
        ));
    }
    if rec.trust_model.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "cannot persist callee `{}` with empty trust_model",
                rec.canonical_name
            ),
        ));
    }
    let contract_digest = compute_callee_contract_digest(rec)?;
    let binding_blake3 = compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
        olean_blake3,
        ssa_blake3: &rec.ssa_blake3,
        text_blake3: &rec.text_blake3,
        contract_digest: &contract_digest,
        semantics_closure_blake3,
        lean_module,
        independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: &rec.trust_model,
    });
    let binding = CalleeOleanBinding {
        schema: CALLEE_OLEAN_BINDING_SCHEMA.to_string(),
        lean_module: lean_module.clone(),
        olean_blake3: olean_blake3.to_string(),
        ssa_blake3: rec.ssa_blake3.clone(),
        text_blake3: rec.text_blake3.clone(),
        raw_text_blake3: rec.raw_text_blake3.clone(),
        contract_digest,
        semantics_closure_blake3: semantics_closure_blake3.to_string(),
        independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: rec.trust_model.clone(),
        binding_blake3,
    };
    let binding_path = olean_dir.join(format!("{lean_module}.olean.binding.json"));
    let json = serde_json::to_string_pretty(&binding).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed serializing callee olean binding: {e}"),
        )
    })?;
    let payload = format!("{json}\n");
    let tmp_binding_path = write_unique_exclusive_tmp(
        olean_dir,
        &format!("{lean_module}.olean.binding.json"),
        payload.as_bytes(),
    )?;
    fs::rename(&tmp_binding_path, &binding_path).map_err(|e| {
        let _ = fs::remove_file(&tmp_binding_path);
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed atomically publishing {}: {e}", binding_path.display()),
        )
    })?;
    Ok(binding)
}

/// Publish BOTH `<lean_module>.olean` and `<lean_module>.olean.binding.json` into
/// `store_olean_dir` with atomic no-replace semantics (`write_unique_exclusive_tmp` + `hard_link`),
/// never overwriting an existing differing object (R12 P1 #2/#3).
pub fn publish_verified_callee_olean_and_binding_atomic(
    store_olean_dir: &Path,
    canon_ids: &CanonicalCalleeIdentifiers,
    rec: &CalleeRecord,
    verified_olean: &VerifiedOleanBytes,
    semantics_closure_blake3: &str,
) -> Result<CalleeOleanBinding, PccElfError> {
    let lean_module = canon_ids.lean_module();
    if !rec.independent_kernel_verified {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            format!(
                "cannot persist callee `{}` without independent_kernel_verified=true",
                rec.canonical_name
            ),
        ));
    }
    if rec.trust_model.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "cannot persist callee `{}` with empty trust_model",
                rec.canonical_name
            ),
        ));
    }
    let contract_digest = compute_callee_contract_digest(rec)?;
    let binding_blake3 = compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(),
        ssa_blake3: &rec.ssa_blake3,
        text_blake3: &rec.text_blake3,
        contract_digest: &contract_digest,
        semantics_closure_blake3,
        lean_module,
        independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: &rec.trust_model,
    });
    let binding = CalleeOleanBinding {
        schema: CALLEE_OLEAN_BINDING_SCHEMA.to_string(),
        lean_module: lean_module.to_string(),
        olean_blake3: verified_olean.blake3().to_string(),
        ssa_blake3: rec.ssa_blake3.clone(),
        text_blake3: rec.text_blake3.clone(),
        raw_text_blake3: rec.raw_text_blake3.clone(),
        contract_digest,
        semantics_closure_blake3: semantics_closure_blake3.to_string(),
        independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: rec.trust_model.clone(),
        binding_blake3,
    };
    let binding_json = format!(
        "{}\n",
        serde_json::to_string_pretty(&binding).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed serializing callee olean binding: {e}"),
            )
        })?
    );

    let dest_olean = store_olean_dir.join(format!("{lean_module}.olean"));
    let dest_binding = store_olean_dir.join(format!("{lean_module}.olean.binding.json"));

    // Publish immutable `.olean` and `.olean.binding.json` via exclusive `create_new(true)` temp
    // file + `sync_all()` + `hard_link` no-replace (never overwriting existing differing objects).
    publish_immutable_no_replace(
        store_olean_dir,
        &dest_olean,
        &format!("{lean_module}.olean"),
        verified_olean.as_bytes(),
        "scalar callee .olean",
    )?;
    publish_immutable_no_replace(
        store_olean_dir,
        &dest_binding,
        &format!("{lean_module}.olean.binding.json"),
        binding_json.as_bytes(),
        "scalar callee .olean.binding.json",
    )?;
    Ok(binding)
}

/// Atomically publish an already-verified private-sandbox `.olean` into `store_olean_dir`
/// with no-replace `hard_link` semantics (`write_unique_exclusive_tmp` + `hard_link`).
///
/// Accepts `&VerifiedOleanBytes` and `&CanonicalCalleeIdentifiers` so callers can NEVER publish
/// unverified bytes or re-read the destination directory after writing.
pub fn publish_verified_callee_olean(
    store_olean_dir: &Path,
    canon_ids: &CanonicalCalleeIdentifiers,
    verified_olean: &VerifiedOleanBytes,
) -> Result<(), PccElfError> {
    let dest_olean = store_olean_dir.join(format!("{}.olean", canon_ids.lean_module()));
    publish_immutable_no_replace(
        store_olean_dir,
        &dest_olean,
        &format!("{}.olean", canon_ids.lean_module()),
        verified_olean.as_bytes(),
        "scalar callee .olean",
    )
}

/// Authenticated in-memory `.olean` payload for an explicitly admitted `CertifiedCaller`
/// ready to be staged into the private read-only sandbox `staged_base/` directory (zero TOCTOU).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedCalleeOlean {
    pub lean_module: String,
    olean: VerifiedOleanBytes,
}

impl AdmittedCalleeOlean {
    pub fn from_verified(lean_module: String, olean: VerifiedOleanBytes) -> Self {
        Self { lean_module, olean }
    }

    pub fn olean(&self) -> &VerifiedOleanBytes {
        &self.olean
    }

    pub fn olean_blake3(&self) -> &str {
        self.olean.blake3()
    }

    pub fn olean_bytes(&self) -> &[u8] {
        self.olean.as_bytes()
    }
}

/// Strictly verify a persisted `CertifiedCaller`'s `.olean` file BEFORE staging it into the
/// private read-only sandbox directory.
///
/// Enforces fail-closed (`E_PCC_LINKED_OLEAN_HASH_MISMATCH`):
/// - `olean_dir` and `olean_blake3` MUST be present (never skipped)
/// - `CalleeRegistry::verify_record_integrity(rec)` holds and `parsed_fn.canonical_ssa_blake3 == rec.ssa_blake3`
/// - `lean_module` matches `NoblePccLinked_<raw_text_blake3[..16]>`
/// - Actual `.olean` and `.olean.binding.json` are regular non-symlink files
/// - Actual `.olean` file bytes match `olean_blake3`
/// - Persisted `<lean_module>.olean.binding.json` matches `(olean_blake3, ssa_blake3, text_blake3,
///   raw_text_blake3, contract_digest, semantics_closure_blake3, binding_blake3)`
///
/// Enforces strict default `LeanTrustOptions` (`trust_model == "lean4.35+nanoda-8MB+leanchecker-paranoid"`).
pub fn verify_certified_callee_olean_binding(
    rec: &CalleeRecord,
    expected_semantics_blake3: &str,
) -> Result<PathBuf, PccElfError> {
    verify_certified_callee_olean_binding_with_trust(
        rec,
        expected_semantics_blake3,
        &LeanTrustOptions::default(),
    )
}

/// Verify a certified callee's `.olean` file and cryptographic binding sidecar, enforcing
/// `trust_model == "lean4.35+nanoda-8MB+leanchecker-paranoid"` unless
/// `trust.allow_unpinned_semantics || trust.allow_unpinned_lean` is explicitly enabled
/// (`E_PCC_UNPINNED_CALLEE_STORE_ENTRY`).
pub fn verify_certified_callee_olean_binding_with_trust(
    rec: &CalleeRecord,
    expected_semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<PathBuf, PccElfError> {
    verify_and_read_certified_callee_olean_binding_with_trust(
        rec,
        expected_semantics_blake3,
        trust,
    )
    .map(|(dir, _)| dir)
}

/// Verify a certified callee's `.olean` file and cryptographic binding sidecar, returning both its
/// source directory and the already-authenticated in-memory `.olean` bytes for zero-TOCTOU staging.
pub fn verify_and_read_certified_callee_olean_binding_with_trust(
    rec: &CalleeRecord,
    expected_semantics_blake3: &str,
    trust: &LeanTrustOptions,
) -> Result<(PathBuf, AdmittedCalleeOlean), PccElfError> {
    let CalleeOrigin::CertifiedCaller {
        depth,
        lean_module,
        lean_linked_callee_fn,
        lean_frame_theorem,
        lean_resource_theorem,
        olean_dir,
        olean_blake3,
        parsed_fn,
    } = &rec.origin
    else {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            "verify_certified_callee_olean_binding called on non-CertifiedCaller",
        ));
    };
    let _ = depth;

    // Enforce consumer-derived canonical identifiers fail-closed (`E_PCC_CALLEE_BINDING_MISMATCH`)
    // BEFORE trusting any persisted theorem/callee names from disk!
    let _canon_ids = CanonicalCalleeIdentifiers::derive_and_validate(
        lean_module,
        lean_linked_callee_fn,
        lean_frame_theorem,
        lean_resource_theorem.as_deref(),
    )?;

    if rec.body_subranges.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_MISSING_BODY_SUBRANGES",
            format!(
                "certified callee `{}` has empty body_subranges (silent full-span fallback is forbidden)",
                rec.canonical_name
            ),
        ));
    }
    validate_code_body_subranges(
        &rec.body_subranges,
        rec.text_bytes.len() as u64,
        &format!("certified callee `{}`", rec.canonical_name),
    )
    .map_err(|e| PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", e.message))?;

    CalleeRegistry::verify_record_integrity(rec).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!("certified callee `{}` record integrity failed: {e}", rec.canonical_name),
        )
    })?;

    if rec.semantics_blake3 != expected_semantics_blake3 {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` record semantics_blake3 ({}) disagrees with expected semantics closure ({expected_semantics_blake3})",
                rec.canonical_name, rec.semantics_blake3
            ),
        ));
    }

    if parsed_fn.canonical_ssa_blake3 != rec.ssa_blake3 {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` parsed_fn SSA hash ({}) disagrees with record ssa_blake3 ({})",
                rec.canonical_name, parsed_fn.canonical_ssa_blake3, rec.ssa_blake3
            ),
        ));
    }

    // Fail closed if serialized `isa_required` or `memory_effect` was downgraded/tampered
    // relative to the callees transitively invoked by `parsed_fn`.
    let expected_isa = parsed_fn
        .callees
        .iter()
        .map(|c| c.isa_required)
        .max()
        .unwrap_or(IsaRequirement::BaselineX86_64);
    if rec.isa_required != expected_isa {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` serialized isa_required (`{}`) disagrees with derived callee ISA requirement (`{}`)",
                rec.canonical_name,
                rec.isa_required.as_str(),
                expected_isa.as_str()
            ),
        ));
    }
    let expected_mem_effect = derive_caller_memory_effect_opt(parsed_fn, None);
    if rec.memory_effect != expected_mem_effect {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` serialized memory_effect ({:?}) disagrees with derived transitive memory effect ({:?})",
                rec.canonical_name, rec.memory_effect, expected_mem_effect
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
    let expected_mod =
        compute_linked_module_name_for_record(rec, expected_semantics_blake3)?;
    if *lean_module != expected_mod {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` lean_module `{lean_module}` disagrees with contract+impl hash-bound `{expected_mod}`",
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
    let olean_meta = fs::symlink_metadata(&olean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "missing certified callee olean {}: {e}",
                olean_path.display()
            ),
        )
    })?;
    if olean_meta.file_type().is_symlink() || !olean_meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee olean {} must be a regular non-symlink file",
                olean_path.display()
            ),
        ));
    }
    let olean_bytes = fs::read(&olean_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "missing certified callee olean {}: {e}",
                olean_path.display()
            ),
        )
    })?;
    let verified_olean = VerifiedOleanBytes::from_authenticated_bytes(
        olean_bytes,
        expected_olean_hash,
        "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
        &format!("forged or tampered callee olean `{lean_module}.olean`"),
    )?;
    let actual_olean_hash = verified_olean.blake3().to_string();

    let binding_path = Path::new(dir).join(format!("{lean_module}.olean.binding.json"));
    let binding_meta = fs::symlink_metadata(&binding_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "missing callee olean cryptographic binding sidecar {}: {e}",
                binding_path.display()
            ),
        )
    })?;
    if binding_meta.file_type().is_symlink() || !binding_meta.is_file() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "callee olean cryptographic binding sidecar {} must be a regular non-symlink file",
                binding_path.display()
            ),
        ));
    }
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

    if !rec.independent_kernel_verified || !binding.independent_kernel_verified {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            format!(
                "certified callee `{}` lacks independent_kernel_verified=true provenance (record={}, binding={})",
                rec.canonical_name,
                rec.independent_kernel_verified,
                binding.independent_kernel_verified
            ),
        ));
    }
    if rec.trust_model.is_empty() || binding.trust_model != rec.trust_model {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "certified callee `{}` trust_model mismatch (record=`{}`, binding=`{}`)",
                rec.canonical_name, rec.trust_model, binding.trust_model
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
                "certified callee `{}` has non-pinned trust_model `{}` (strict mode requires `{RELEASE_TRUST_MODEL}` or historical `{LEGACY_DUAL_KERNEL_TRUST_MODEL}`; pass --allow-unpinned-semantics/--allow-unpinned-lean only for unpinned-dev runs)",
                rec.canonical_name, rec.trust_model
            ),
        ));
    }

    let expected_contract_digest = compute_callee_contract_digest(rec)?;
    let expected_binding_blake3 =
        compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
            olean_blake3: &actual_olean_hash,
            ssa_blake3: &rec.ssa_blake3,
            text_blake3: &rec.text_blake3,
            contract_digest: &expected_contract_digest,
            semantics_closure_blake3: expected_semantics_blake3,
            lean_module,
            independent_kernel_verified: rec.independent_kernel_verified,
            trust_model: &rec.trust_model,
        });

    if binding.schema != CALLEE_OLEAN_BINDING_SCHEMA
        || binding.lean_module != *lean_module
        || binding.olean_blake3 != actual_olean_hash
        || binding.ssa_blake3 != rec.ssa_blake3
        || binding.text_blake3 != rec.text_blake3
        || binding.raw_text_blake3 != rec.raw_text_blake3
        || binding.contract_digest != expected_contract_digest
        || binding.semantics_closure_blake3 != expected_semantics_blake3
        || !binding.independent_kernel_verified
        || binding.trust_model != rec.trust_model
        || binding.binding_blake3 != expected_binding_blake3
    {
        return Err(PccElfError::new(
            "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
            format!(
                "callee olean `{lean_module}.olean` cryptographic binding mismatch (ssa/text/contract/semantics/provenance disagreement)"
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

    Ok((
        PathBuf::from(dir),
        AdmittedCalleeOlean::from_verified(lean_module.clone(), verified_olean),
    ))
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
        if consumer_callee.body_subranges.is_empty() {
            return Err(PccElfError::new(
                "E_PCC_LINKED_MISSING_BODY_SUBRANGES",
                format!(
                    "resolved linked callee[{idx}] (`{}`) has empty body_subranges (silent full-span fallback is forbidden)",
                    consumer_callee.canonical_name
                ),
            ));
        }
        validate_code_body_subranges(
            &consumer_callee.body_subranges,
            consumer_callee.text_bytes.len() as u64,
            &format!("linked callee[{idx}] (`{}`)", consumer_callee.canonical_name),
        )
        .map_err(|e| PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", e.message))?;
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
            body_subranges: consumer_callee.body_subranges.clone(),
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

fn expand_linked_isa_requirement(dst: &mut BTreeSet<String>, req: IsaRequirement) {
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

fn expand_linked_builtin_kind_isa(dst: &mut BTreeSet<String>, kind: BuiltinCalleeKind) {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8
        | BuiltinCalleeKind::Rfc1071CksumU8
        | BuiltinCalleeKind::K1BaseScalar
        | BuiltinCalleeKind::K1FastBitmask => {}
        BuiltinCalleeKind::K1Avx2Lut => {
            expand_linked_isa_requirement(dst, IsaRequirement::Avx2YmmXcr0);
        }
        BuiltinCalleeKind::BytesEqAvx512 => {
            expand_linked_isa_requirement(dst, IsaRequirement::Avx512BwZmmXcr0);
        }
        BuiltinCalleeKind::RespIndexLfAvx512 => {
            expand_linked_isa_requirement(dst, IsaRequirement::Avx512BwZmmXcr0);
            dst.insert("bmi1".to_string());
            dst.insert("bmi2".to_string());
        }
    }
}

fn expand_linked_known_name_isa(dst: &mut BTreeSet<String>, name: &str) {
    match name {
        "bytes_eq_avx512" => expand_linked_builtin_kind_isa(dst, BuiltinCalleeKind::BytesEqAvx512),
        "resp_index_lf_avx512" => {
            expand_linked_builtin_kind_isa(dst, BuiltinCalleeKind::RespIndexLfAvx512)
        }
        "k1_avx2_lut" => expand_linked_builtin_kind_isa(dst, BuiltinCalleeKind::K1Avx2Lut),
        _ => {}
    }
}

fn collect_linked_callee_origin_isa(
    dst: &mut BTreeSet<String>,
    origin: &CalleeOrigin,
    isa_req: IsaRequirement,
    name: &str,
) {
    expand_linked_isa_requirement(dst, isa_req);
    expand_linked_known_name_isa(dst, name);
    match origin {
        CalleeOrigin::Builtin { kind } => {
            expand_linked_builtin_kind_isa(dst, *kind);
        }
        CalleeOrigin::CertifiedCaller {
            depth: _,
            lean_module: _,
            lean_linked_callee_fn: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            parsed_fn,
        } => {
            for child in &parsed_fn.callees {
                collect_linked_callee_origin_isa(
                    dst,
                    &child.origin,
                    child.isa_required,
                    &child.canonical_name,
                );
            }
        }
    }
}

/// Compute the complete sorted deduplicated transitive ISA feature set union across a parsed
/// scalar caller and ALL direct & transitive callees (preserving orthogonal features instead of
/// collapsing them via `.max()`, R19 P1 #2).
pub fn compute_linked_transitive_isa_required(parsed: &ParsedScalarCallFn) -> Vec<String> {
    let mut isa = BTreeSet::new();
    expand_linked_known_name_isa(&mut isa, &parsed.fn_name);
    for callee in &parsed.callees {
        collect_linked_callee_origin_isa(
            &mut isa,
            &callee.origin,
            callee.isa_required,
            &callee.canonical_name,
        );
    }
    isa.into_iter().collect()
}

/// Compute a sound static upper bound on caller steps when loop-free (matches `X86_64CallLinkSem.stepBound`).
pub fn compute_static_step_bound_opt(prog: &ScalarCallProg) -> Option<u64> {
    let body = static_stmt_step_bound_opt(&prog.body)?;
    6u64.checked_add(body)?.checked_add(4)
}

// ============================================================================
// Consumer-Owned Hash-Pinned Lean 4.35 Statement Generator
// ============================================================================

/// Read and hash the complete `CALL_LINK_LEAN_MODULES` Lean semantics source closure in memory
/// ONCE (`BTreeMap<mod_name, source_bytes>`), returning `(semantics_blake3, source_snapshot)`.
///
/// Cold `.olean` builds materialize these exact pinned in-memory bytes into a private read-only
/// sandbox `src_snapshot/` directory (`0o400` files inside `0o500` dir) so zero TOCTOU can occur
/// between hashing `proof_dir` and compiling `.olean`s.
pub fn read_and_hash_call_link_semantics_snapshot(
    proof_dir: &Path,
) -> Result<(String, BTreeMap<String, Vec<u8>>), PccElfError> {
    let mut buf = Vec::new();
    let mut snapshot = BTreeMap::new();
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
        snapshot.insert(mod_name.to_string(), bytes);
    }
    Ok((blake3_domain(PCC_LINKED_SEMANTICS_DOMAIN, &buf), snapshot))
}

/// Compute BLAKE3 over the complete `X86_64CallLinkSem` Lean semantics source closure.
pub fn compute_call_link_semantics_blake3(proof_dir: &Path) -> Result<String, PccElfError> {
    read_and_hash_call_link_semantics_snapshot(proof_dir).map(|(hash, _)| hash)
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

/// Returns `true` when every callee in `parsed.callees` carries a proved `CalleeResourceSound`
/// theorem (either a built-in proved leaf kernel or a lifted `CertifiedCaller` exporting
/// `caller_to_callee_contract_resource_sound`), allowing consumer statement generation to emit
/// the companion `_inclusive_resource_sound` theorem invoking `validateLinkedBinary_inclusive_sound`
/// (`totalSteps ≤ inclusiveStepBound`).
pub fn all_callees_support_inclusive_resource_sound(parsed: &ParsedScalarCallFn) -> bool {
    parsed.callees.iter().all(|c| {
        matches!(
            &c.origin,
            CalleeOrigin::Builtin {
                kind: BuiltinCalleeKind::Fnv1aHashU8
                    | BuiltinCalleeKind::BytesEqAvx512
                    | BuiltinCalleeKind::Rfc1071CksumU8
                    | BuiltinCalleeKind::K1BaseScalar
                    | BuiltinCalleeKind::K1FastBitmask
                    | BuiltinCalleeKind::K1Avx2Lut
            } | CalleeOrigin::CertifiedCaller {
                lean_resource_theorem: Some(_),
                ..
            }
        )
    })
}

/// Returns `true` iff `trust` (and, when resolved, `resolved_lean_binary_sha256`) uses the
/// compiled-in release Lean 4.35.0 toolchain (`PINNED_LEAN_435_BINARY_SHA256` /
/// `PINNED_LIBLEANSHARED_435_SHA256`) with zero `--allow-unpinned-lean` or custom non-release
/// `--expected-lean-sha256` / `--expected-libleanshared-sha256` override.
pub fn is_pinned_release_lean_trust(
    trust: &LeanTrustOptions,
    resolved_lean_binary_sha256: Option<&str>,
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
    if let Some(actual_sha) = resolved_lean_binary_sha256 {
        if actual_sha != PINNED_LEAN_435_BINARY_SHA256 {
            return false;
        }
    }
    true
}

/// Fail-closed gate for `--register-store`: registering a caller into a persistent callee store
/// ALWAYS requires BOTH `--independent-kernel` (`nanoda_bin` 8 MB + `leanchecker-paranoid --fresh`)
/// AND strict pinned release trust (`!allow_unpinned_semantics`, `!allow_unpinned_lean`,
/// `!allow_unpinned_base_cache`, `!allow_unpinned_callee_store`, and no non-release
/// `--expected-lean-sha256`/`--expected-libleanshared-sha256` override), so ONLY strict
/// `lean4.35+nanoda-8MB+leanchecker-paranoid` callers can enter a persistent callee store (R12 P1 #1/#3).
pub fn validate_register_store_gate(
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
    if !independent_kernel {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
            "--register-store ALWAYS requires --independent-kernel (nanoda_bin 8 MB + leanchecker-paranoid --fresh) before admitting a caller into a persistent callee store (cannot be bypassed by --allow-unpinned-semantics)",
        ));
    }
    if trust.allow_unpinned_semantics
        || trust.allow_unpinned_base_cache
        || !is_pinned_release_lean_trust(trust, None)
    {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
            "--register-store requires strict pinned release trust (`lean4.35+nanoda-8MB+leanchecker-paranoid` with PINNED_LEAN_435_BINARY_SHA256); --allow-unpinned-semantics, --allow-unpinned-lean, --allow-unpinned-base-cache, --allow-unpinned-callee-store, and non-release --expected-lean-sha256/--expected-libleanshared-sha256 overrides are forbidden when admitting a caller into a persistent callee store",
        ));
    }
    Ok(parsed_dest_pin)
}

/// Resolve whether scalar `callee_store` and `register_store` target the exact same store JSON file.
fn same_linked_store_json_path(a: &Path, b: &Path) -> bool {
    let (a_json, a_dir) = CalleeRegistry::resolve_store_paths(a);
    let (b_json, b_dir) = CalleeRegistry::resolve_store_paths(b);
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

/// Enforce R12 P1 #3 destination store provenance rules against the observed on-disk digest
/// `prior_index_blake3` (`None` if destination index is absent, `Some(hex)` if nonempty),
/// mirroring `pcc_store_world::resolve_dest_store_prior_pin` 1-to-1:
/// - Absent destination: allows `ExpectedDestStorePin::Absent` or omitted pin (unless a same-path
///   callee digest was supplied, in which case absence MUST fail with `E_PCC_DEST_STORE_PIN_MISMATCH`);
///   rejects any hex pin with `E_PCC_DEST_STORE_PIN_MISMATCH`.
/// - Nonempty destination: REQUIRES an explicit matching prior digest (either
///   `--expected-dest-store-blake3 <HEX>` or `--expected-callee-store-blake3 <HEX>` when input
///   and destination canonicalize to the exact same store path); rejects unpinned nonempty
///   destinations with `E_PCC_DEST_STORE_PIN_REQUIRED` and mismatched digests (including
///   `--expected-dest-store-blake3 absent`) with `E_PCC_DEST_STORE_PIN_MISMATCH`.
fn resolve_linked_dest_store_prior_pin(
    prior_index_blake3: Option<&str>,
    expected_dest_pin: Option<&ExpectedDestStorePin>,
    same_path_callee_pin: Option<&str>,
) -> Result<CalleeStorePriorPin, PccElfError> {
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
                    "destination scalar callee store index is absent, but --expected-dest-store-blake3 `{}` was supplied",
                    exp.as_str()
                ),
            )),
            Some(ExpectedDestStorePin::Absent) => Ok(CalleeStorePriorPin::Absent),
            None => {
                if let Some(callee_hex) = parsed_same_path_callee_pin {
                    Err(PccElfError::new(
                        "E_PCC_DEST_STORE_PIN_MISMATCH",
                        format!(
                            "destination scalar callee store index is absent, disagreeing with same-path --expected-callee-store-blake3 `{}`",
                            callee_hex.as_str()
                        ),
                    ))
                } else {
                    Ok(CalleeStorePriorPin::Absent)
                }
            }
        },
        Some(actual) => match expected_dest_pin {
            Some(ExpectedDestStorePin::Absent) => Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination scalar callee store index already exists (BLAKE3 `{actual}`), violating --expected-dest-store-blake3 absent"
                ),
            )),
            Some(ExpectedDestStorePin::Exact(exp)) => {
                if actual != exp.as_str() {
                    return Err(PccElfError::new(
                        "E_PCC_DEST_STORE_PIN_MISMATCH",
                        format!(
                            "destination scalar callee store index BLAKE3 (`{actual}`) disagrees with --expected-dest-store-blake3 (`{}`)",
                            exp.as_str()
                        ),
                    ));
                }
                Ok(CalleeStorePriorPin::Exact(exp.clone()))
            }
            None => {
                if let Some(callee_hex) = parsed_same_path_callee_pin {
                    if actual != callee_hex.as_str() {
                        return Err(PccElfError::new(
                            "E_PCC_DEST_STORE_PIN_MISMATCH",
                            format!(
                                "destination scalar callee store index BLAKE3 (`{actual}`) disagrees with same-path --expected-callee-store-blake3 (`{}`)",
                                callee_hex.as_str()
                            ),
                        ));
                    }
                    Ok(CalleeStorePriorPin::Exact(callee_hex))
                } else {
                    Err(PccElfError::new(
                        "E_PCC_DEST_STORE_PIN_REQUIRED",
                        format!(
                            "destination scalar callee store index already exists (BLAKE3 `{actual}`); --register-store requires --expected-dest-store-blake3 <HEX> (or matching same-path --expected-callee-store-blake3 <HEX>)"
                        ),
                    ))
                }
            }
        },
    }
}

/// Serialized, CAS-checked transactional publication of a newly dual-kernel-verified scalar
/// callee's `.olean`, cryptographic binding sidecar, and updated store index (R12 P1 #3):
/// 1. Acquires an exclusive `CalleeStoreLock` in the canonical destination store directory.
/// 2. Under lock, loads the **destination** store (NOT `args.callee_store`!) and enforces the
///    exact immutable `prior_pin` resolved at preflight (`E_PCC_DEST_STORE_PIN_MISMATCH` on
///    concurrent appearance, disappearance, or modification).
/// 3. Dry-runs `dest_registry.register_record(rec)` BEFORE publishing any `.olean` or sidecar.
/// 4. Publishes immutable `.olean` + `.olean.binding.json` via `create_new(true)` + `hard_link`
///    no-replace (`publish_verified_callee_olean_and_binding_atomic`).
/// 5. Commits the merged destination registry via `commit_atomic_cas_with_lock`, returning
///    `(rec, store_index_blake3)`.
fn publish_verified_linked_callee_to_store(
    register_store_path: &Path,
    canon_ids: &CanonicalCalleeIdentifiers,
    verified_olean: &VerifiedOleanBytes,
    mut rec: CalleeRecord,
    semantics_blake3: &str,
    prior_pin: &CalleeStorePriorPin,
) -> Result<(CalleeRecord, String), PccElfError> {
    let (store_json_rel, store_root_dir) = CalleeRegistry::resolve_store_paths(register_store_path);
    fs::create_dir_all(&store_root_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed creating scalar register-store dir {}: {e}",
                store_root_dir.display()
            ),
        )
    })?;
    let canon_store_dir = fs::canonicalize(&store_root_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed canonicalizing scalar register-store dir {}: {e}",
                store_root_dir.display()
            ),
        )
    })?;
    let store_json_name = store_json_rel
        .file_name()
        .ok_or_else(|| PccElfError::new("E_CALL_STORE_INVALID", "invalid store JSON filename"))?;
    let canon_store_json = canon_store_dir.join(store_json_name);
    let olean_sub_dir = canon_store_dir.join("oleans");
    fs::create_dir_all(&olean_sub_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!(
                "failed creating scalar store oleans dir {}: {e}",
                olean_sub_dir.display()
            ),
        )
    })?;

    // Acquire exclusive cross-publisher store publication lockfile on exact canonical destination
    // JSON (R13 #1; released unconditionally on drop).
    let lock = CalleeStoreLock::acquire(&canon_store_json, 100, Duration::from_millis(20))
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    // Update record's `olean_dir` to canonical `olean_sub_dir` and precompute binding digest.
    if let CalleeOrigin::CertifiedCaller {
        ref mut olean_dir, ..
    } = rec.origin
    {
        *olean_dir = Some(olean_sub_dir.display().to_string());
    }
    if rec.body_subranges.is_empty() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_MISSING_BODY_SUBRANGES",
            format!(
                "scalar callee `{}` registration requires non-empty body_subranges",
                rec.canonical_name
            ),
        ));
    }
    validate_code_body_subranges(
        &rec.body_subranges,
        rec.text_bytes.len() as u64,
        &format!("scalar callee `{}`", rec.canonical_name),
    )
    .map_err(|e| PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", e.message))?;
    CalleeRegistry::verify_record_integrity(&rec)
        .map_err(|e| PccElfError::new("E_PCC_CALLEE_BINDING_MISMATCH", e.message))?;

    let contract_digest = compute_callee_contract_digest(&rec)?;
    let binding_blake3 = compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(),
        ssa_blake3: &rec.ssa_blake3,
        text_blake3: &rec.text_blake3,
        contract_digest: &contract_digest,
        semantics_closure_blake3: semantics_blake3,
        lean_module: canon_ids.lean_module(),
        independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: &rec.trust_model,
    });
    rec.precond_summary = format!(
        "EntryExtentPre(depth={};binding={binding_blake3})",
        rec.depth
    );

    // Step 1: Under lock, load the DESTINATION store (NOT `args.callee_store`!) and enforce the
    // exact immutable `prior_pin` resolved at preflight.
    let (mut dest_registry, prior_index_blake3) = if fs::symlink_metadata(&canon_store_json).is_ok()
    {
        let (reg, b3) = CalleeRegistry::with_builtin_and_store_with_blake3(Some(&canon_store_json))
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        (reg, b3)
    } else {
        (CalleeRegistry::with_builtin_proved_kernels(), None)
    };
    match (prior_pin, prior_index_blake3.as_deref()) {
        (CalleeStorePriorPin::Absent, None) => {}
        (CalleeStorePriorPin::Absent, Some(actual)) => {
            return Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination scalar callee store index appeared concurrently (BLAKE3 `{actual}`), violating preflight Absent pin"
                ),
            ));
        }
        (CalleeStorePriorPin::Exact(exp), Some(actual)) if actual == exp.as_str() => {}
        (CalleeStorePriorPin::Exact(exp), Some(actual)) => {
            return Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination scalar callee store index BLAKE3 (`{actual}`) disagrees with preflight pin (`{}`)",
                    exp.as_str()
                ),
            ));
        }
        (CalleeStorePriorPin::Exact(exp), None) => {
            return Err(PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                format!(
                    "destination scalar callee store index disappeared since preflight pin (`{}`)",
                    exp.as_str()
                ),
            ));
        }
    }

    // Dry-run merge into destination registry + recursive dependency closure check BEFORE touching
    // any object files (R13 #2 + R13 #3)!
    let existing_committed: Option<CalleeRecord> = match dest_registry
        .register_record(rec.clone())
        .map_err(|e| PccElfError::new(e.code, e.message))?
    {
        CalleeRegistrationOutcome::AlreadyPresent(existing) => Some(existing.clone()),
        CalleeRegistrationOutcome::Inserted(_) => None,
    };
    dest_registry
        .verify_recursive_dependencies()
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    if let Some(committed_rec) = existing_committed {
        // Semantically equivalent record already committed in destination index: skip redundant
        // candidate object publication and return the exact committed record & existing index hash!
        let existing_index_blake3 = prior_index_blake3.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_DEST_STORE_PIN_MISMATCH",
                "destination store reported already-present record without an existing index digest",
            )
        })?;
        return Ok((committed_rec, existing_index_blake3));
    }

    // Step 2: Publish immutable `.olean` and `.olean.binding.json` with atomic no-replace semantics.
    let binding = publish_verified_callee_olean_and_binding_atomic(
        &olean_sub_dir,
        canon_ids,
        &rec,
        verified_olean,
        semantics_blake3,
    )?;
    if binding.binding_blake3 != binding_blake3 {
        return Err(PccElfError::new(
            "E_PCC_CALLEE_BINDING_MISMATCH",
            "published scalar callee binding digest disagrees with precomputed binding_blake3",
        ));
    }

    // Step 3: Commit merged destination registry atomically under `CalleeStoreLock` with CAS check.
    let store_index_blake3 = dest_registry
        .commit_atomic_cas_with_lock(&canon_store_json, &lock, prior_pin)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    Ok((rec, store_index_blake3))
}

/// Emit a single lifted `CertifiedCaller` entry strictly from consumer-derived
/// `&CanonicalCalleeIdentifiers` (NEVER raw untrusted disk strings).
fn render_certified_callee_lean_entry(
    canon: &CanonicalCalleeIdentifiers,
    target_off: usize,
    comma: &str,
    out: &mut String,
    frame_proofs: &mut Vec<String>,
    resource_proofs: &mut Option<Vec<String>>,
) {
    out.push_str(&format!(
        "  {} {target_off} ymmInit zmmHiInit kInit{comma}\n",
        canon.lean_linked_callee_fn()
    ));
    frame_proofs.push(format!(
        "{} ymmInit zmmHiInit kInit",
        canon.lean_frame_theorem()
    ));
    if let Some(ref mut rp) = resource_proofs {
        rp.push(format!(
            "{} {target_off} ymmInit zmmHiInit kInit",
            canon.lean_resource_theorem()
        ));
    }
}

/// Consumer-owned Lean 4.35 verification module renderer (EXCLUSIVE to `noble-pcc`!).
///
/// Binds the consumer-parsed `ScalarCallProg` + `EntryExtentPre` directly against the
/// loader-view `PT_LOAD` bytes extracted from the ELF64 binary, proving:
/// - `validateLinkedBinary_sound` (`ExecLinkedBinary` on the real extracted linked image!)
/// - Companion `validateLinkedBinary_inclusive_sound` (`ExecLinkedBinaryResource` +
///   `totalSteps ≤ inclusiveStepBound`) whenever every callee is a built-in proved leaf kernel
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
    out.push_str("open NobleMemSem X86_64MemSem X86_64Avx2Sem X86_64CallLinkSem\n\n");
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

    // 4. LinkedCallees (parameterized universally over arbitrary incoming SIMD/opmask state
    //    `(ymmInit, zmmHiInit, kInit)`, bound strictly to trusted leaf proofs or imported
    //    certified caller `.olean`s!)
    let mut frame_proofs: Vec<String> = Vec::with_capacity(parsed.callees.len());
    let mut resource_proofs: Option<Vec<String>> = Some(Vec::with_capacity(parsed.callees.len()));
    out.push_str(&format!(
        "noncomputable def {mod_prefix}LinkedCallees\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20List LinkedCallee := [\n"
    ));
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
                        let (entry_expr, res_proof) = match kind {
                            BuiltinCalleeKind::K1BaseScalar => (
                                format!(
                                    "X86_64ContractSwapSem.k1BaseLinkedCallee {target_off} \"{link_hash}\""
                                ),
                                format!(
                                    "X86_64ContractSwapSem.k1_base_resource_sound \"{link_hash}\""
                                ),
                            ),
                            BuiltinCalleeKind::K1FastBitmask => (
                                format!(
                                    "X86_64ContractSwapSem.k1FastLinkedCallee {target_off} \"{link_hash}\""
                                ),
                                format!(
                                    "X86_64ContractSwapSem.k1_fast_resource_sound \"{link_hash}\""
                                ),
                            ),
                            BuiltinCalleeKind::K1Avx2Lut => (
                                format!(
                                    "X86_64ContractSwapSem.k1Avx2LinkedCallee {target_off} \"{link_hash}\" ymmInit zmmHiInit kInit"
                                ),
                                format!(
                                    "X86_64ContractSwapSem.k1_avx2_resource_sound \"{link_hash}\" ymmInit zmmHiInit kInit"
                                ),
                            ),
                            _ => unreachable!(),
                        };
                        out.push_str(&format!("  {entry_expr}{comma}\n"));
                        frame_proofs.push(format!(
                            "X86_64ContractSwapSem.byteClassScanner_frame_preserving \"{link_hash}\""
                        ));
                        if let Some(ref mut rp) = resource_proofs {
                            rp.push(res_proof);
                        }
                    }
                    BuiltinCalleeKind::BytesEqAvx512 => {
                        out.push_str(&format!(
                            "  {{ targetOff := {target_off},\n    contract := bytesEqAvx512Contract (fnHash := \"{link_hash}\"),\n    calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,\n    execFn := execBytesEqCalleeWithVec ymmInit zmmHiInit kInit,\n    peakStackFn := execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit,\n    sound := bytes_eq_avx512_callee_sound_any_vec \"{link_hash}\" ymmInit zmmHiInit kInit }}{comma}\n"
                        ));
                        frame_proofs.push(format!("bytesEq_frame_preserving \"{link_hash}\""));
                        if let Some(ref mut rp) = resource_proofs {
                            rp.push(format!(
                                "bytes_eq_avx512_resource_sound_any_vec \"{link_hash}\" ymmInit zmmHiInit kInit"
                            ));
                        }
                    }
                    _ => {
                        let (contract_fn, bytes_ident, exec_ident, peak_ident, sound_fn, frame_fn, res_fn) =
                            match kind {
                                BuiltinCalleeKind::Fnv1aHashU8 => (
                                    "fnv1aHashU8Contract",
                                    "X86_64Fnv1aSem.fnv1aHashU8Bytes",
                                    "execFnv1aCallee",
                                    "execFnv1aPeakStack",
                                    "fnv1a_hash_u8_callee_sound",
                                    "fnv1a_frame_preserving",
                                    "fnv1a_hash_u8_resource_sound",
                                ),
                                BuiltinCalleeKind::Rfc1071CksumU8 => (
                                    "rfc1071CksumU8Contract",
                                    "X86_64CksumSem.rfc1071CksumBytes",
                                    "execCksumCallee",
                                    "execCksumPeakStack",
                                    "rfc1071_cksum_u8_callee_sound",
                                    "rfc1071_frame_preserving",
                                    "rfc1071_cksum_u8_resource_sound",
                                ),
                                BuiltinCalleeKind::RespIndexLfAvx512 => {
                                    return Err(PccElfError::new(
                                        "E_PCC_LINKED_UNSUPPORTED_CALLEE",
                                        "resp_index_lf_avx512 writes memory and requires explicit writable-frame lifting",
                                    ));
                                }
                                BuiltinCalleeKind::BytesEqAvx512
                                | BuiltinCalleeKind::K1BaseScalar
                                | BuiltinCalleeKind::K1FastBitmask
                                | BuiltinCalleeKind::K1Avx2Lut => unreachable!(),
                            };
                        out.push_str(&format!(
                            "  {{ targetOff := {target_off},\n    contract := {contract_fn} (fnHash := \"{link_hash}\"),\n    calleeBytes := {bytes_ident},\n    execFn := {exec_ident},\n    peakStackFn := {peak_ident},\n    sound := {sound_fn} (fnHash := \"{link_hash}\") }}{comma}\n"
                        ));
                        frame_proofs.push(format!("{frame_fn} \"{link_hash}\""));
                        if let Some(ref mut rp) = resource_proofs {
                            rp.push(format!("{res_fn} \"{link_hash}\""));
                        }
                    }
                }
            }
            CalleeOrigin::CertifiedCaller {
                depth: _,
                lean_module,
                lean_linked_callee_fn,
                lean_frame_theorem,
                lean_resource_theorem,
                olean_dir: _,
                olean_blake3: _,
                parsed_fn: _,
            } => {
                let canon_ids = CanonicalCalleeIdentifiers::derive_and_validate(
                    lean_module,
                    lean_linked_callee_fn,
                    lean_frame_theorem,
                    lean_resource_theorem.as_deref(),
                )?;
                render_certified_callee_lean_entry(
                    &canon_ids,
                    target_off,
                    comma,
                    &mut out,
                    &mut frame_proofs,
                    &mut resource_proofs,
                );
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

    // 5. Reflective validations via closed-term `rfl` + O(1) congruence over `(ymmInit, zmmHiInit, kInit)`
    //    (ZERO per-function tactics; stays strictly O(N) for arbitrary-size callers under 8 MB `nanoda_bin`!)
    out.push_str(&format!(
        "theorem {mod_prefix}_link_table_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry =\n\
         \x20\x20({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)).map LinkedCallee.toLinkEntry := rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_callees_stream_eq\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n\
         \x20\x20(cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n\
         \x20\x20validateCalleesStream ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) cur rest pc =\n\
         \x20\x20validateCalleesStream ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) cur rest pc := rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_validated_closed :\n\
         \x20\x20validateLinkedBinary {mod_prefix}Prog ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks = true := rfl\n\n"
    ));
    out.push_str(&format!(
        "private theorem {mod_prefix}_validate_congr\n\
         \x20\x20(prog : ScalarCallProg) (c1 c2 : List LinkedCallee)\n\
         \x20\x20(callerChunks linkedImageChunks : List (List UInt8))\n\
         \x20\x20(hmap : c1.map LinkedCallee.toLinkEntry = c2.map LinkedCallee.toLinkEntry)\n\
         \x20\x20(hstream : ∀ cur rest pc, validateCalleesStream c1 cur rest pc = validateCalleesStream c2 cur rest pc) :\n\
         \x20\x20validateLinkedBinary prog c1 callerChunks linkedImageChunks =\n\
         \x20\x20validateLinkedBinary prog c2 callerChunks linkedImageChunks := by\n\
         \x20\x20unfold validateLinkedBinary\n\
         \x20\x20dsimp only\n\
         \x20\x20rw [hmap]\n\
         \x20\x20cases validateScalarCallProg prog (c2.map LinkedCallee.toLinkEntry) callerChunks with\n\
         \x20\x20| false => rfl\n\
         \x20\x20| true =>\n\
         \x20\x20\x20\x20cases validateCallerPrefix prog (c2.map LinkedCallee.toLinkEntry) linkedImageChunks with\n\
         \x20\x20\x20\x20| err => rfl\n\
         \x20\x20\x20\x20| ok cur3 rest3 pc3 => exact hstream cur3 rest3 pc3\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_validated\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20validateLinkedBinary {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks = true :=\n\
         \x20\x20({mod_prefix}_validate_congr {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks ({mod_prefix}_link_table_eq ymmInit zmmHiInit kInit) ({mod_prefix}_callees_stream_eq ymmInit zmmHiInit kInit)).trans {mod_prefix}_linked_validated_closed\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_prog_safe\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20checkProgSafe {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre = true := by\n\
         \x20\x20rw [{mod_prefix}_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20rfl\n\n"
    ));
    out.push_str(&format!(
        "theorem {mod_prefix}_static_stack_bound\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) = {static_stack} := by\n\
         \x20\x20rw [{mod_prefix}_link_table_eq ymmInit zmmHiInit kInit]\n\
         \x20\x20rfl\n\n"
    ));

    // 6. Callee frame-preservation discharge
    out.push_str(&format!(
        "theorem {mod_prefix}_callees_frame_preserving\n\
         \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
         \x20\x20∀ lc ∈ {mod_prefix}LinkedCallees ymmInit zmmHiInit kInit, CalleeFramePreserving lc.contract := by\n"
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

    // 7. Top-level ExecLinkedBinary + EntryPre->ProgSafe + stepBound + StackMemDisjoint theorem
    //    quantified UNIVERSALLY over arbitrary incoming vector & opmask state `(ymmInit, zmmHiInit, kInit)`!
    out.push_str(&format!(
        "theorem {mod_prefix}_linked_binary_sound\n\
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
         \x20\x20(hpre : EntryPreSat {mod_prefix}EntryPre init writable) :\n\
         \x20\x20let linkTable := ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
         \x20\x20let spec := evalScalarCallProg {mod_prefix}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
         \x20\x20\x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20ExecLinkedBinary {mod_prefix}LinkedImageChunks.flatten ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) havoc steps\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20steps ≤ stepBound {mod_prefix}Prog linkTable init ∧\n\
         \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
         \x20\x20have hstack' : staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
         \x20\x20have hsafe := checkProgSafe_sound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre\n\
         \x20\x20\x20\x20({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) init writable hpre\n\
         \x20\x20have hres := validateLinkedBinary_sound {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks\n\
         \x20\x20\x20\x20({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only at hres\n\
         \x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
         \x20\x20exact hres\n\n"
    ));

    // 7B. Companion inclusive resource-soundness theorem (`validateLinkedBinary_inclusive_sound`)
    //     with non-vacuous concrete `lc.peakStackFn` and truly-inclusive Depth-3+ nested fuel!
    if let Some(ref res_proofs) = resource_proofs {
        out.push_str(&format!(
            "theorem {mod_prefix}_callees_resource_sound\n\
             \x20\x20(ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n\
             \x20\x20∀ lc ∈ {mod_prefix}LinkedCallees ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n"
        ));
        if res_proofs.is_empty() {
            out.push_str("  intro lc hlc\n  cases hlc\n\n");
        } else if res_proofs.len() == 1 {
            out.push_str(&format!(
                "  intro lc hlc\n  simp only [{mod_prefix}LinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  subst hlc\n  exact {}\n\n",
                res_proofs[0]
            ));
        } else {
            let disj_pattern = vec!["rfl"; res_proofs.len()].join(" | ");
            out.push_str(&format!(
                "  intro lc hlc\n  simp only [{mod_prefix}LinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc\n  rcases hlc with {disj_pattern}\n"
            ));
            for rp in res_proofs {
                out.push_str(&format!("  · exact {rp}\n"));
            }
            out.push('\n');
        }

        out.push_str(&format!(
            "theorem {mod_prefix}_inclusive_resource_sound\n\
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
             \x20\x20(hpre : EntryPreSat {mod_prefix}EntryPre init writable) :\n\
             \x20\x20let linkTable := ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n\
             \x20\x20let spec := evalScalarCallProg {mod_prefix}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n\
             \x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20∃ (steps totalSteps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20ExecLinkedBinaryResource {mod_prefix}LinkedImageChunks.flatten ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20steps ≤ callerStepBound {mod_prefix}Prog linkTable init ∧\n\
             \x20\x20\x20\x20\x20\x20totalSteps ≤ inclusiveStepBound {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) init ∧\n\
             \x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
             \x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
             \x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {static_stack} := by\n\
             \x20\x20have hstack' : staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n\
             \x20\x20\x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n\
             \x20\x20have hsafe := checkProgSafe_sound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre\n\
             \x20\x20\x20\x20({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) init writable hpre\n\
             \x20\x20have hres := validateLinkedBinary_inclusive_sound {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks\n\
             \x20\x20\x20\x20({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit) init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
             \x20\x20dsimp only at hres\n\
             \x20\x20rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit] at hres\n\
             \x20\x20exact hres\n\n"
        ));
    }

    // 8. Optional multi-level lifting (`caller_to_callee_inclusive_contract`) for Depth-3+ composition!
    if export_lifted_callee {
        if resource_proofs.is_none() {
            return Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                "exporting a lifted callee requires all callees to provide inclusive CalleeResourceSound",
            ));
        }
        let arity = parsed.params.len();
        out.push_str(&format!(
            "theorem {mod_prefix}_arity_ok :\n  arityOkB {arity} {mod_prefix}Prog {mod_prefix}EntryPre = true := rfl\n\n"
        ));
        out.push_str(&format!(
            "theorem {mod_prefix}_lifted_frame_preserving\n\
             \x20\x20(ymmInit : YmmReg → Ymm := fun _ => 0#256)\n\
             \x20\x20(zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n\
             \x20\x20(kInit : KReg → BitVec 64 := fun _ => 0#64) :\n\
             \x20\x20CalleeFramePreserving\n\
             \x20\x20\x20\x20(callerToCalleeContract \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n\
             \x20\x20\x20\x20\x20\x20(({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre {mod_prefix}_arity_ok) :=\n\
             \x20\x20callerToCalleeContract_frame_preserving \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n\
             \x20\x20\x20\x20({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}EntryPre {mod_prefix}_arity_ok ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit)\n\n"
        ));
        out.push_str(&format!(
            "noncomputable def {mod_prefix}_as_linked_callee (targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm := fun _ => 0#256)\n\
             \x20\x20(zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n\
             \x20\x20(kInit : KReg → BitVec 64 := fun _ => 0#64) : LinkedCallee :=\n\
             \x20\x20caller_to_callee_inclusive_contract \"{raw_linked_blake3}\" {arity} targetOff\n\
             \x20\x20\x20\x20{mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks {mod_prefix}EntryPre\n\
             \x20\x20\x20\x20{mod_prefix}_arity_ok ({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit)\n\n"
        ));
        out.push_str(&format!(
            "theorem {mod_prefix}_lifted_resource_sound (targetOff : Nat)\n\
             \x20\x20(ymmInit : YmmReg → Ymm := fun _ => 0#256)\n\
             \x20\x20(zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n\
             \x20\x20(kInit : KReg → BitVec 64 := fun _ => 0#64) :\n\
             \x20\x20CalleeResourceSound\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).execFn)\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).peakStackFn)\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).calleeBytes)\n\
             \x20\x20\x20\x20(({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).contract) :=\n\
             \x20\x20caller_to_callee_inclusive_contract_resource_sound \"{raw_linked_blake3}\" {arity} targetOff\n\
             \x20\x20\x20\x20{mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks {mod_prefix}EntryPre\n\
             \x20\x20\x20\x20{mod_prefix}_arity_ok ({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit)\n\n"
        ));
    }

    // 9. Constructive non-vacuity witness: proves `EntryPreSat` + stack alignment/disjointness
    //    is actually inhabited (`∃ init writable, ...`) so the soundness theorem cannot hold vacuously!
    out.push_str(&format!(
        "theorem {mod_prefix}_entry_pre_nonvacuous :\n\
         \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n\
         \x20\x20\x20\x20EntryPreSat {mod_prefix}EntryPre init writable :=\n\
         \x20\x20checkEntryExtentPreSat_sound_full {mod_prefix}EntryPre {static_stack} (by decide) rfl\n\n"
    ));

    out.push_str(&format!("#print axioms {mod_prefix}_linked_binary_sound\n"));
    out.push_str(&format!("#print axioms {mod_prefix}_entry_pre_nonvacuous\n"));
    if resource_proofs.is_some() {
        out.push_str(&format!(
            "#print axioms {mod_prefix}_inclusive_resource_sound\n"
        ));
    }
    if export_lifted_callee {
        out.push_str(&format!(
            "#print axioms {mod_prefix}_lifted_frame_preserving\n"
        ));
        out.push_str(&format!(
            "#print axioms {mod_prefix}_lifted_resource_sound\n"
        ));
    }
    Ok((out, static_stack))
}

/// Render the consumer-owned Lean verification module AND compute the canonical `stmt_blake3`
/// strictly over the base proposition (`export_lifted = false`, `R34 P2-5`) so an ordinary
/// `verify-linked-pcc` receipt and a `--register-store` `CalleeRecord` for the exact same source
/// and bytes ALWAYS share the exact same `stmt_blake3`.
pub(crate) fn render_linked_pcc_lean_and_canonical_stmt(
    mod_prefix: &str,
    parsed: &ParsedScalarCallFn,
    callee_offsets: &[usize],
    caller_bytes: &[u8],
    linked_image_bytes: &[u8],
    raw_linked_blake3: &str,
    export_lifted_callee: bool,
) -> Result<(String, String, usize), PccElfError> {
    let (base_stmt, base_stack) = render_consumer_linked_pcc_lean(
        mod_prefix,
        parsed,
        callee_offsets,
        caller_bytes,
        linked_image_bytes,
        raw_linked_blake3,
        false,
    )?;
    let stmt_blake3 = blake3_domain(PCC_LINKED_STMT_DOMAIN, base_stmt.as_bytes());
    let (lean_stmt, static_stack) = if export_lifted_callee {
        render_consumer_linked_pcc_lean(
            mod_prefix,
            parsed,
            callee_offsets,
            caller_bytes,
            linked_image_bytes,
            raw_linked_blake3,
            true,
        )?
    } else {
        (base_stmt, base_stack)
    };
    Ok((lean_stmt, stmt_blake3, static_stack))
}

// ============================================================================
// Subprocess Sandbox, Olean Cache, Axiom Audit & Strict 8 MB `nanoda_bin` Runner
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

struct LinkedSandbox {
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

impl LinkedSandbox {
    fn create(tag: &str) -> Result<Self, PccElfError> {
        let pid = std::process::id();
        let seq = LINKED_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root = std::env::temp_dir().join(format!("noble_pcc_linked_{tag}_{pid}_{seq}"));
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

impl Drop for LinkedSandbox {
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
pub fn canonicalize_linked_proof_dir(proof_dir: &Path) -> Result<PathBuf, PccElfError> {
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

/// Build the strict `LEAN_PATH` search order for linked verification: freshly compiled consumer
/// module output directory (`out_olean`) FIRST, followed ONLY by the private read-only admitted
/// staging directory (`staged_base`). Raw `--olean-dir` and raw callee-store `oleans/` directories
/// NEVER enter `LEAN_PATH`.
pub fn build_linked_lean_paths<'a>(out_olean: &'a Path, staged_base: &'a Path) -> [&'a Path; 2] {
    [out_olean, staged_base]
}

/// Write the pinned in-memory `CALL_LINK_LEAN_MODULES` source snapshot into a private read-only
/// sandbox `src_snapshot/` directory (`0o400` files inside `0o500` dir) for zero-TOCTOU cold builds.
pub fn materialize_readonly_call_link_source_snapshot(
    source_snapshot: &BTreeMap<String, Vec<u8>>,
    snapshot_dir: &Path,
) -> Result<(), PccElfError> {
    set_mode_checked(snapshot_dir, 0o700)?;
    for &mod_name in CALL_LINK_LEAN_MODULES {
        let bytes = source_snapshot.get(mod_name).ok_or_else(|| {
            PccElfError::new(
                "E_PCC_PROOF_LIB_MISSING",
                format!("pinned in-memory call-link source snapshot missing `{mod_name}.lean`"),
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
/// `CALL_LINK_LEAN_MODULES` `.olean` in a cache directory against `semantics_blake3` and
/// `lean_binary_sha256`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BaseOleansManifest {
    pub schema: String,
    pub semantics_blake3: String,
    pub lean_binary_sha256: String,
    pub modules: BTreeMap<String, String>,
    pub manifest_blake3: String,
}

/// Compute canonical domain-separated BLAKE3 over `BaseOleansManifest` fields.
pub fn compute_base_oleans_manifest_blake3(
    semantics_blake3: &str,
    lean_binary_sha256: &str,
    modules: &BTreeMap<String, String>,
) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(BASE_OLEANS_MANIFEST_SCHEMA.as_bytes());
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
    blake3_domain(BASE_OLEANS_MANIFEST_DOMAIN, &buf)
}

/// Verify compiled-in `PINNED_CALL_LINK_SEMANTICS_BLAKE3` (and optional `--expected-source-closure`).
///
/// Rejects any `--proof-dir` whose semantics closure hash disagrees fail-closed with
/// `E_PCC_SEMANTICS_PIN_MISMATCH` unless `trust.allow_unpinned_semantics == true`.
/// Returns `Ok(true)` when `semantics_blake3 == PINNED_CALL_LINK_SEMANTICS_BLAKE3`, or
/// `Ok(false)` when explicitly opted into `--allow-unpinned-semantics` on a non-pinned closure.
pub fn verify_call_link_semantics_pin(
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

    let matches_pin = semantics_blake3 == PINNED_CALL_LINK_SEMANTICS_BLAKE3;
    if !matches_pin && !trust.allow_unpinned_semantics {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "proof-dir semantics_blake3 ({semantics_blake3}) disagrees with compiled-in PINNED_CALL_LINK_SEMANTICS_BLAKE3 ({PINNED_CALL_LINK_SEMANTICS_BLAKE3}); pass --allow-unpinned-semantics only for unpinned-dev runs"
            ),
        ));
    }
    Ok(matches_pin)
}

/// Compute honest `trust_model` label for `VerifyLinkedPccReceipt`.
///
/// Requires strict pinned release Lean 4.35 (`lean_binary_sha256 == PINNED_LEAN_435_BINARY_SHA256`,
/// zero `--allow-unpinned-semantics`, zero `--allow-unpinned-lean`, and zero non-release
/// `--expected-lean-sha256` / `--expected-libleanshared-sha256` override) to classify as
/// `"lean4.35+nanoda-8MB+leanchecker-paranoid"` or `"lean4.35-only"`; otherwise downgrades
/// honestly to `"unpinned-dev"`.
pub fn compute_linked_trust_model_with_pins(
    independent_kernel: bool,
    semantics_pinned: bool,
    base_oleans_authenticated: bool,
    callee_store_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    classify_trust_model(
        independent_kernel,
        semantics_pinned,
        base_oleans_authenticated,
        callee_store_pinned,
        trust,
        lean_binary_sha256,
    )
}

pub fn compute_linked_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    compute_linked_trust_model_with_pins(
        independent_kernel,
        semantics_pinned,
        true,
        true,
        trust,
        lean_binary_sha256,
    )
}

pub fn compute_linked_authenticated_base_olean_pins(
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

fn check_pinned_olean_expectations(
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
                format!(
                    "expected_olean_blake3 pin table missing module `{mod_name}`"
                ),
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

/// Verify `base-oleans-manifest.json` and EVERY base `.olean` file in `olean_dir` fail-closed.
///
/// Rejects bare `.olean`s, symlinked `.olean`/manifest files, corrupt JSON, mismatched
/// `semantics_blake3` / `lean_binary_sha256` / `manifest_blake3`, or any byte mismatch with
/// Verify `base-oleans-manifest.json` and read each base `.olean` ONCE into `VerifiedOleanBytes`.
fn verify_and_read_base_oleans_manifest(
    olean_dir: &Path,
    expected_semantics_blake3: &str,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
) -> Result<(BaseOleansManifest, BTreeMap<String, VerifiedOleanBytes>), PccElfError> {
    let manifest_path = olean_dir.join(BASE_OLEANS_MANIFEST_FILENAME);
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
    let manifest: BaseOleansManifest = serde_json::from_str(&raw).map_err(|e| {
        PccElfError::new(
            "E_PCC_OLEAN_CACHE_TAMPERED",
            format!("malformed base `.olean` manifest {}: {e}", manifest_path.display()),
        )
    })?;

    let expected_manifest_hash = compute_base_oleans_manifest_blake3(
        &manifest.semantics_blake3,
        &manifest.lean_binary_sha256,
        &manifest.modules,
    );
    if manifest.schema != BASE_OLEANS_MANIFEST_SCHEMA
        || manifest.semantics_blake3 != expected_semantics_blake3
        || manifest.lean_binary_sha256 != expected_lean_binary_sha256
        || manifest.manifest_blake3 != expected_manifest_hash
        || manifest.modules.len() != CALL_LINK_LEAN_MODULES.len()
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
    for &mod_name in CALL_LINK_LEAN_MODULES {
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
                format!(
                    "base `.olean` cache missing `{mod_name}.olean` listed in manifest"
                ),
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
        check_pinned_olean_expectations(mod_name, verified.blake3(), trust)?;
        verified_map.insert(mod_name.to_string(), verified);
    }

    Ok((manifest, verified_map))
}

/// `E_PCC_OLEAN_CACHE_TAMPERED` (and enforces `trust.expected_olean_blake3` /
/// `trust.require_pinned_oleans` with `E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED`).
pub fn verify_base_oleans_manifest(
    olean_dir: &Path,
    expected_semantics_blake3: &str,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
) -> Result<BaseOleansManifest, PccElfError> {
    verify_and_read_base_oleans_manifest(
        olean_dir,
        expected_semantics_blake3,
        expected_lean_binary_sha256,
        trust,
    )
    .map(|(manifest, _)| manifest)
}

/// Stage ONLY already-verified in-memory `VerifiedOleanBytes` for `CALL_LINK_LEAN_MODULES` and
/// explicitly admitted `CertifiedCaller`s into private read-only `staged_base_dir` (`0o400` files
/// inside `0o500` dir). Never touches or re-reads any external cache directory!
pub fn stage_admitted_linked_oleans_from_verified(
    base_oleans: &BTreeMap<String, VerifiedOleanBytes>,
    admitted_callees: &[AdmittedCalleeOlean],
    exclude_mod_name: Option<&str>,
    staged_base_dir: &Path,
) -> Result<(), PccElfError> {
    set_mode_checked(staged_base_dir, 0o700)?;

    for &mod_name in CALL_LINK_LEAN_MODULES {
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

    let mut staged_callees: BTreeMap<String, String> = BTreeMap::new();
    for callee in admitted_callees {
        if exclude_mod_name.is_some_and(|ex| ex == callee.lean_module) {
            continue;
        }
        if CALL_LINK_LEAN_MODULES.contains(&callee.lean_module.as_str()) {
            return Err(PccElfError::new(
                "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                format!(
                    "certified callee module `{}` collides with reserved base semantics module",
                    callee.lean_module
                ),
            ));
        }
        let verified = callee.olean();
        if let Some(prev_hash) = staged_callees.get(&callee.lean_module) {
            if prev_hash != verified.blake3() {
                return Err(PccElfError::new(
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    format!(
                        "conflicting admitted callee `.olean` hashes for `{}` ({prev_hash} vs {})",
                        callee.lean_module,
                        verified.blake3()
                    ),
                ));
            }
            continue;
        }
        let staged_path = staged_base_dir.join(format!("{}.olean", callee.lean_module));
        fs::write(&staged_path, verified.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed staging certified callee `{}.olean`: {e}", callee.lean_module),
            )
        })?;
        set_mode_checked(&staged_path, 0o400)?;
        staged_callees.insert(callee.lean_module.clone(), verified.blake3().to_string());
    }

    set_mode_checked(staged_base_dir, 0o500)?;
    Ok(())
}

/// Authenticate and stage ONLY:
/// 1. The explicitly admitted `CALL_LINK_LEAN_MODULES` `.olean`s from `base_olean_dir`
///    (verified against `base-oleans-manifest.json` + optional `--expected-olean-blake3` pins), and
/// 2. Each explicitly admitted `CertifiedCaller`'s already-hashed in-memory `.olean` bytes
///    (skipping `exclude_mod_name`, if any, so a stale registered copy of the module currently
///    being compiled is never staged).
///
/// Chmods every staged `.olean` file to `0o400` and locks `staged_base_dir` to `0o500`.
/// Any rogue or stale `NoblePccLinked_*.olean` sitting in `--olean-dir` or a callee-store
/// `oleans/` directory is NEVER copied and NEVER placed on `LEAN_PATH`.
pub fn stage_admitted_linked_oleans(
    base_olean_dir: &Path,
    expected_semantics_blake3: &str,
    expected_lean_binary_sha256: &str,
    trust: &LeanTrustOptions,
    admitted_callees: &[AdmittedCalleeOlean],
    exclude_mod_name: Option<&str>,
    staged_base_dir: &Path,
) -> Result<(), PccElfError> {
    let (_manifest, verified_base) = verify_and_read_base_oleans_manifest(
        base_olean_dir,
        expected_semantics_blake3,
        expected_lean_binary_sha256,
        trust,
    )?;
    stage_admitted_linked_oleans_from_verified(
        &verified_base,
        admitted_callees,
        exclude_mod_name,
        staged_base_dir,
    )
}

struct EnsureCallLinkOleansParams<'a> {
    source_snapshot: &'a BTreeMap<String, Vec<u8>>,
    lean_bin: &'a Path,
    lean_binary_sha256: &'a str,
    semantics_blake3: &'a str,
    explicit_olean_dir: Option<&'a Path>,
    is_registering: bool,
    sandbox: &'a LinkedSandbox,
    trust: &'a LeanTrustOptions,
}

fn ensure_call_link_oleans(
    params: EnsureCallLinkOleansParams<'_>,
) -> Result<(BTreeMap<String, VerifiedOleanBytes>, bool), PccElfError> {
    let EnsureCallLinkOleansParams {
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
            let dir = root.join(format!("calllink_v2_{}_{lean_tag}", &semantics_blake3[..16]));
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

    let manifest_path = olean_dir.join(BASE_OLEANS_MANIFEST_FILENAME);
    let has_any_existing_olean = CALL_LINK_LEAN_MODULES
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
            let (_manifest, verified_map) = verify_and_read_base_oleans_manifest(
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
            let (_manifest, verified_map) = verify_and_read_base_oleans_manifest(
                &olean_dir,
                semantics_blake3,
                lean_binary_sha256,
                trust,
            )?;
            return Ok((verified_map, false));
        } else if trust.allow_unpinned_base_cache {
            let (_manifest, verified_map) = verify_and_read_base_oleans_manifest(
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
    materialize_readonly_call_link_source_snapshot(source_snapshot, &sandbox.src_snapshot)?;

    let mut modules: BTreeMap<String, String> = BTreeMap::new();
    let mut verified_map: BTreeMap<String, VerifiedOleanBytes> = BTreeMap::new();
    for &mod_name in CALL_LINK_LEAN_MODULES {
        let olean_path = olean_dir.join(format!("{mod_name}.olean"));
        let src_path = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
        let build_stage_olean = sandbox.build_stage.join(format!("{mod_name}.olean"));
        let private_tmp_olean = sandbox.build_stage.join(format!(
            ".{mod_name}.olean.compile.{}.{}",
            std::process::id(),
            LINKED_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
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
            LINKED_OLEAN_BUILD_TIMEOUT_MS,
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
        if let Err(err) = check_pinned_olean_expectations(mod_name, verified.blake3(), trust) {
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

        // Atomically publish the already-verified private bytes to external `olean_dir`
        // via exclusive `create_new(true)` temp file + `sync_all()` + rename (R12 P1 #2).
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

    let manifest_blake3 =
        compute_base_oleans_manifest_blake3(semantics_blake3, lean_binary_sha256, &modules);
    let manifest = BaseOleansManifest {
        schema: BASE_OLEANS_MANIFEST_SCHEMA.to_string(),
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
        BASE_OLEANS_MANIFEST_FILENAME,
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
    for &required_theorem in required_theorems {
        if !found_theorems.contains(required_theorem) {
            return Err(PccElfError::new(
                "E_PCC_INDEPENDENT_KERNEL_FAILED",
                format!("export closure omits required theorem `{required_theorem}`"),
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

pub(crate) fn validate_leanchecker_paranoid_output(
    mod_name: &str,
    stdout: &str,
    stderr: &str,
) -> Result<(), String> {
    let expected_sentinel = format!("replaying {mod_name} with --fresh");
    if !stdout.contains(&expected_sentinel) {
        return Err(format!(
            "missing expected leanchecker-paranoid sentinel `{expected_sentinel}`"
        ));
    }
    let combined_lower = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for forbidden in [
        "error:",
        "unknown module",
        "unknown constant",
        "unknown declaration",
        "panic",
    ] {
        if combined_lower.contains(forbidden) {
            return Err(format!(
                "leanchecker-paranoid output contained unexpected diagnostic `{forbidden}`"
            ));
        }
    }
    Ok(())
}

/// Run `leanchecker-paranoid --fresh` AND `leanexport` + `nanoda_bin` under **strict 8 MB stack
/// (`stack_size_bytes: 8_388_608`)** and `unpermitted_axiom_hard_error: true`!
fn run_independent_nanoda_strict_8mb(
    lean_bin: &Path,
    olean_paths: &[&Path],
    mod_name: &str,
    required_theorems: &[&str],
    sandbox: &LinkedSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<LinkedNanodaReport, PccElfError> {
    let ind_tools = resolve_and_verify_independent_kernel_tools(lean_bin, trust)?;

    let ind_timeout = timeout_ms.max(LINKED_INDEPENDENT_KERNEL_TIMEOUT_MS);

    // Step 1: Run pinned `leanchecker-paranoid --fresh --verbose <mod_name>` (matching pcc_leaf.rs & AGENTS.md §5.1).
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
    let lc_out = run_cmd_timeout(lc_cmd, ind_timeout, "leanchecker-paranoid --fresh")?;
    let leanchecker_paranoid_ms = lc_out.elapsed_ms;
    let lc_combined = format!("{}\n{}", lc_out.stdout, lc_out.stderr);
    if !lc_out.success || lc_out.exit_code != Some(0) {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "pinned `leanchecker-paranoid --fresh` rejected `{mod_name}` (exit {:?})",
                lc_out.exit_code
            ),
        )
        .with_lean_details(leanchecker_paranoid_ms, Vec::new(), Some(lc_combined)));
    }
    if let Err(reason) =
        validate_leanchecker_paranoid_output(mod_name, &lc_out.stdout, &lc_out.stderr)
    {
        return Err(PccElfError::new(
            "E_PCC_INDEPENDENT_KERNEL_FAILED",
            format!(
                "pinned `leanchecker-paranoid --fresh` sentinel/diagnostic check failed for `{mod_name}`: {reason}"
            ),
        )
        .with_lean_details(leanchecker_paranoid_ms, Vec::new(), Some(lc_combined)));
    }

    // Step 2: Run pinned `leanexport <mod_name> -- <required_theorems...>` -> `nanoda_bin` (strict 8 MB stack).
    let export_path = sandbox.root.join(format!("{mod_name}.export.ndjson"));

    let mut exp_cmd = Command::new(&ind_tools.leanexport_bin);
    exp_cmd.arg(mod_name).arg("--");
    for &thm in required_theorems {
        exp_cmd.arg(thm);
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
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms,
        leanchecker_paranoid_sha256: ind_tools.leanchecker_paranoid_sha256,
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
    // Step 0: Enforce `--register-store` independent-kernel + strict-pin gate fail-closed before invoking Lean!
    let expected_dest_pin = validate_register_store_gate(
        args.register_store.as_deref(),
        args.independent_kernel,
        args.allow_unpinned_callee_store,
        args.expected_dest_store_blake3.as_deref(),
        &args.trust,
    )?;

    // Step 1: Canonicalize `proof_dir` BEFORE spawning Lean in sandbox cwd, read and hash the
    // `CALL_LINK_LEAN_MODULES` semantics source closure ONCE in memory (zero TOCTOU), enforce
    // compiled-in `PINNED_CALL_LINK_SEMANTICS_BLAKE3` fail-closed (`E_PCC_SEMANTICS_PIN_MISMATCH`),
    // load trusted callee store (7 built-in leaf kernels + any certified callers) in ONE read with
    // exact index BLAKE3, enforce `--expected-callee-store-blake3` PRE-ELABORATION (R12 P1 #1),
    // resolve ONE immutable destination prior pin at preflight (R12 P1 #3), and authenticate EVERY
    // imported certified caller's `.olean` bytes + cryptographic binding in memory BEFORE staging
    // ONLY admitted `.olean`s into a private read-only sandbox directory!
    let canonical_proof_dir = canonicalize_linked_proof_dir(&args.proof_dir)?;
    let (semantics_blake3, source_snapshot) =
        read_and_hash_call_link_semantics_snapshot(&canonical_proof_dir)?;
    let semantics_pinned = verify_call_link_semantics_pin(&semantics_blake3, &args.trust)?;
    let (registry, callee_store_blake3) =
        CalleeRegistry::with_builtin_and_store_with_blake3(args.callee_store.as_deref())
            .map_err(|e| PccElfError::new(e.code, e.message))?;
    validate_callee_store_pin(
        callee_store_blake3.as_deref(),
        args.expected_callee_store_blake3.as_deref(),
        args.require_pinned_store || args.register_store.is_some(),
        args.allow_unpinned_callee_store,
    )?;
    let callee_store_pinned = !args.allow_unpinned_callee_store
        && (callee_store_blake3.is_none() || args.expected_callee_store_blake3.is_some());

    let same_path_callee_pin: Option<String> = match (
        args.register_store.as_deref(),
        args.callee_store.as_deref(),
        args.expected_callee_store_blake3.as_deref(),
    ) {
        (Some(rs_path), Some(cs_path), Some(exp_pin))
            if same_linked_store_json_path(cs_path, rs_path) =>
        {
            Some(exp_pin.trim().to_ascii_lowercase())
        }
        _ => None,
    };
    let required_dest_prior_pin: Option<CalleeStorePriorPin> =
        if let Some(ref reg_store_path) = args.register_store {
            let (dest_json, _) = CalleeRegistry::resolve_store_paths(reg_store_path);
            let dest_current_b3 = CalleeRegistry::read_index_blake3_if_exists(&dest_json)
                .map_err(|e| PccElfError::new(e.code, e.message))?;
            Some(resolve_linked_dest_store_prior_pin(
                dest_current_b3.as_deref(),
                expected_dest_pin.as_ref(),
                same_path_callee_pin.as_deref(),
            )?)
        } else {
            None
        };

    let mut admitted_callees: Vec<AdmittedCalleeOlean> = Vec::new();
    for rec in registry.all() {
        if matches!(rec.origin, CalleeOrigin::CertifiedCaller { .. }) {
            let (_dir_buf, admitted) = verify_and_read_certified_callee_olean_binding_with_trust(
                rec,
                &semantics_blake3,
                &args.trust,
            )?;
            admitted_callees.push(admitted);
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
    let extracted = match extract_elf_dynamic_symbol_text_loader_view_only(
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
    // Module name is keyed on full contract + linked text + semantics identity
    // (`blake3("noble-linked-module/v1", semantic_contract_digest || linked_text_blake3 || semantics_blake3)[..16]`)
    // so two distinct contracts for identical machine bytes NEVER collide or overwrite each other!
    let caller_memory_effect = derive_caller_memory_effect(&parsed, &registry);
    let caller_isa_required = parsed
        .callees
        .iter()
        .map(|c| c.isa_required)
        .max()
        .unwrap_or(IsaRequirement::BaselineX86_64);
    let transitive_isa_required = compute_linked_transitive_isa_required(&parsed);
    let mod_name = compute_linked_module_name(
        &parsed,
        parsed.params.len(),
        expected_stack,
        caller_memory_effect,
        caller_isa_required,
        &linked_text_blake3,
        &semantics_blake3,
    )?;
    let export_lifted = args.register_store.is_some();
    let verified_tc = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;
    let inclusive_theorem_name = all_callees_support_inclusive_resource_sound(&parsed)
        .then(|| format!("{mod_name}_inclusive_resource_sound"));
    let lifted_canon = export_lifted
        .then(|| CanonicalCalleeIdentifiers::from_validated_module(&mod_name))
        .transpose()?;
    let theorem_name = format!("{mod_name}_linked_binary_sound");

    // Step 6-8: Execute verification FIRST (ZERO `--register-store` writes until AFTER
    // `ReleaseChecker::certify` succeeds!).
    let (
        trust_model,
        stmt_blake3,
        static_stack_bound_bytes,
        lean_ms,
        axioms,
        base_olean_pins,
        authenticated_base_olean_pins,
        independent_kernel_recheck,
        release_receipt_blake3,
        release_receipt,
        compiled_release_olean,
    ) = if args.independent_kernel && semantics_pinned && callee_store_pinned {
        if let CustodyMode::PinnedRelease(pinned_tc) =
            PinnedToolchain::classify(&verified_tc.lean_bin, &args.trust)?
        {
            if !args.trust.expected_olean_blake3.is_empty() {
                let compiled_pin =
                    ReleaseBasePin::for_approved_closure(ApprovedSourceClosure::Linked)
                        .ok_or_else(|| {
                            PccElfError::new(
                                "E_RELEASE_BASE_UNAUTHENTICATED",
                                "missing compiled-in ReleaseBasePin for Linked closure",
                            )
                        })?;
                compiled_pin.reject_conflicting_cli_pins(&args.trust.expected_olean_blake3)?;
            }

            let obligation = BoundObligation::for_linked(LinkedObligationInput {
                parsed: &parsed,
                resolved_offsets: &resolved_offsets,
                caller_len: caller_bytes.len(),
                linked_image_bytes,
                verified_callees_count: verified_callees.len(),
                caller_memory_effect,
                caller_isa_required,
                expected_static_stack_bytes: expected_stack,
                export_lifted,
                admitted_callees: &admitted_callees,
                proof_dir: &canonical_proof_dir,
            })?;
            let checker =
                ReleaseChecker::new(pinned_tc, args.timeout_ms, args.olean_dir.clone());
            let evidence = checker.certify(obligation)?;
            let release_receipt = ReleaseReceipt::from_evidence(&evidence);

            let pins = evidence.base_olean_pins().clone();
            let ind_report = LinkedNanodaReport {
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
            };
            let compiled_olean = evidence.compiled_module_olean().clone();
            let release_trust_model = release_receipt.trust_model().to_string();
            let release_receipt_b3 = release_receipt.receipt_blake3().to_string();
            (
                release_trust_model,
                evidence.stmt_blake3().to_string(),
                expected_stack,
                evidence.lean_ms(),
                evidence.axioms().to_vec(),
                pins.clone(),
                Some(pins),
                Some(ind_report),
                Some(release_receipt_b3),
                Some(release_receipt),
                Some(compiled_olean),
            )
        } else {
            let (lean_stmt, stmt_blake3, static_stack_bound_bytes) =
                render_linked_pcc_lean_and_canonical_stmt(
                    &mod_name,
                    &parsed,
                    &resolved_offsets,
                    caller_bytes,
                    linked_image_bytes,
                    &raw_linked_blake3,
                    export_lifted,
                )?;
            if static_stack_bound_bytes != expected_stack {
                return Err(PccElfError::new(
                    "E_PCC_LINKED_STACK_BOUND_MISMATCH",
                    format!(
                        "rendered static stack bound ({static_stack_bound_bytes} B) disagrees with expected stack bound ({expected_stack} B)"
                    ),
                ));
            }
            let sandbox = LinkedSandbox::create("verify")?;
            let (verified_base_oleans, base_oleans_authenticated) =
                ensure_call_link_oleans(EnsureCallLinkOleansParams {
                    source_snapshot: &source_snapshot,
                    lean_bin: &verified_tc.lean_bin,
                    lean_binary_sha256: &verified_tc.lean_binary_sha256,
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
            let authenticated_base_olean_pins = compute_linked_authenticated_base_olean_pins(
                &base_olean_pins,
                base_oleans_authenticated,
                semantics_pinned,
                callee_store_pinned,
                &args.trust,
                &verified_tc.lean_binary_sha256,
            );
            let parsed_imports_self = parsed.callees.iter().any(|c| {
                matches!(
                    &c.origin,
                    CalleeOrigin::CertifiedCaller { lean_module, .. } if lean_module == &mod_name
                )
            });
            let exclude_self = (!parsed_imports_self).then_some(mod_name.as_str());
            stage_admitted_linked_oleans_from_verified(
                &verified_base_oleans,
                &admitted_callees,
                exclude_self,
                &sandbox.staged_base,
            )?;

            let lean_file = sandbox.src.join(format!("{mod_name}.lean"));
            fs::write(&lean_file, lean_stmt.as_bytes()).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed writing consumer Lean file: {e}"),
                )
            })?;
            set_mode_checked(&lean_file, 0o400)?;
            let compiled_olean = sandbox.out_olean.join(format!("{mod_name}.olean"));
            let lean_paths = build_linked_lean_paths(&sandbox.out_olean, &sandbox.staged_base);

            let mut lean_cmd = Command::new(&verified_tc.lean_bin);
            lean_cmd
                .arg("-R")
                .arg(&sandbox.src)
                .arg("-o")
                .arg(&compiled_olean)
                .arg(&lean_file);
            apply_scrubbed_lean_env_with_paths(
                &mut lean_cmd,
                &verified_tc.lean_bin,
                &sandbox.cwd,
                &sandbox.home,
                &sandbox.tmp,
                &lean_paths,
            );
            let lean_out = run_cmd_timeout(lean_cmd, args.timeout_ms, "lean (linked PCC)")?;
            set_mode_checked(&lean_file, 0o600)?;
            let lean_ms = lean_out.elapsed_ms;
            let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr);
            if !lean_out.success || lean_out.exit_code != Some(0) {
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

            let nonvac_theorem_name = format!("{mod_name}_entry_pre_nonvacuous");
            let mut axiom_set: BTreeSet<String> =
                parse_and_validate_pure_kernel_axioms(&lean_out.stdout, &theorem_name)?
                    .into_iter()
                    .collect();
            for ax in parse_and_validate_pure_kernel_axioms(&lean_out.stdout, &nonvac_theorem_name)?
            {
                axiom_set.insert(ax);
            }
            if let Some(ref inc_thm) = inclusive_theorem_name {
                for ax in parse_and_validate_pure_kernel_axioms(&lean_out.stdout, inc_thm)? {
                    axiom_set.insert(ax);
                }
            }
            if let Some(ref canon) = lifted_canon {
                for ax in parse_and_validate_pure_kernel_axioms(
                    &lean_out.stdout,
                    canon.lean_frame_theorem(),
                )? {
                    axiom_set.insert(ax);
                }
                for ax in parse_and_validate_pure_kernel_axioms(
                    &lean_out.stdout,
                    canon.lean_resource_theorem(),
                )? {
                    axiom_set.insert(ax);
                }
            }
            let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
                .iter()
                .filter(|a| axiom_set.contains(**a))
                .map(|a| (*a).to_string())
                .collect();

            let mut required_theorems: Vec<&str> =
                vec![theorem_name.as_str(), nonvac_theorem_name.as_str()];
            if let Some(ref inc_thm) = inclusive_theorem_name {
                required_theorems.push(inc_thm.as_str());
            }
            if let Some(ref canon) = lifted_canon {
                required_theorems.push(canon.lean_frame_theorem());
                required_theorems.push(canon.lean_resource_theorem());
            }
            let ind_report = run_independent_nanoda_strict_8mb(
                &verified_tc.lean_bin,
                &lean_paths,
                &mod_name,
                &required_theorems,
                &sandbox,
                args.timeout_ms,
                &args.trust,
            )?;
            let raw_trust = compute_linked_trust_model_with_pins(
                true,
                semantics_pinned,
                base_oleans_authenticated,
                callee_store_pinned,
                &args.trust,
                &verified_tc.lean_binary_sha256,
            );
            let honest_trust = if raw_trust == RELEASE_TRUST_MODEL {
                "unpinned-dev".to_string()
            } else {
                raw_trust
            };
            let diag = DevDiagnostic::new(
                honest_trust,
                "non-release custody run",
                "linked",
                verified_tc.lean_binary_sha256.clone(),
            );
            (
                diag.trust_model,
                stmt_blake3,
                static_stack_bound_bytes,
                lean_ms,
                axioms,
                base_olean_pins,
                authenticated_base_olean_pins,
                Some(ind_report),
                None,
                None,
                None,
            )
        }
    } else {
        let (lean_stmt, stmt_blake3, static_stack_bound_bytes) =
            render_linked_pcc_lean_and_canonical_stmt(
                &mod_name,
                &parsed,
                &resolved_offsets,
                caller_bytes,
                linked_image_bytes,
                &raw_linked_blake3,
                export_lifted,
            )?;
        if static_stack_bound_bytes != expected_stack {
            return Err(PccElfError::new(
                "E_PCC_LINKED_STACK_BOUND_MISMATCH",
                format!(
                    "rendered static stack bound ({static_stack_bound_bytes} B) disagrees with expected stack bound ({expected_stack} B)"
                ),
            ));
        }

        let sandbox = LinkedSandbox::create("verify")?;
        let (verified_base_oleans, base_oleans_authenticated) =
            ensure_call_link_oleans(EnsureCallLinkOleansParams {
                source_snapshot: &source_snapshot,
                lean_bin: &verified_tc.lean_bin,
                lean_binary_sha256: &verified_tc.lean_binary_sha256,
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
        let authenticated_base_olean_pins = compute_linked_authenticated_base_olean_pins(
            &base_olean_pins,
            base_oleans_authenticated,
            semantics_pinned,
            callee_store_pinned,
            &args.trust,
            &verified_tc.lean_binary_sha256,
        );
        let parsed_imports_self = parsed.callees.iter().any(|c| {
            matches!(
                &c.origin,
                CalleeOrigin::CertifiedCaller { lean_module, .. } if lean_module == &mod_name
            )
        });
        let exclude_self = (!parsed_imports_self).then_some(mod_name.as_str());
        stage_admitted_linked_oleans_from_verified(
            &verified_base_oleans,
            &admitted_callees,
            exclude_self,
            &sandbox.staged_base,
        )?;

        let lean_file = sandbox.src.join(format!("{mod_name}.lean"));
        fs::write(&lean_file, lean_stmt.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing consumer Lean file: {e}"),
            )
        })?;
        set_mode_checked(&lean_file, 0o400)?;
        let compiled_olean = sandbox.out_olean.join(format!("{mod_name}.olean"));
        let lean_paths = build_linked_lean_paths(&sandbox.out_olean, &sandbox.staged_base);

        let mut lean_cmd = Command::new(&verified_tc.lean_bin);
        lean_cmd.arg("-R").arg(&sandbox.src);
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
        set_mode_checked(&lean_file, 0o600)?;
        let lean_ms = lean_out.elapsed_ms;
        let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr);
        if !lean_out.success || lean_out.exit_code != Some(0) {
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

        let nonvac_theorem_name = format!("{mod_name}_entry_pre_nonvacuous");
        let mut axiom_set: BTreeSet<String> =
            parse_and_validate_pure_kernel_axioms(&lean_out.stdout, &theorem_name)?
                .into_iter()
                .collect();
        for ax in parse_and_validate_pure_kernel_axioms(&lean_out.stdout, &nonvac_theorem_name)? {
            axiom_set.insert(ax);
        }
        if let Some(ref inc_thm) = inclusive_theorem_name {
            for ax in parse_and_validate_pure_kernel_axioms(&lean_out.stdout, inc_thm)? {
                axiom_set.insert(ax);
            }
        }
        if let Some(ref canon) = lifted_canon {
            for ax in parse_and_validate_pure_kernel_axioms(
                &lean_out.stdout,
                canon.lean_frame_theorem(),
            )? {
                axiom_set.insert(ax);
            }
            for ax in parse_and_validate_pure_kernel_axioms(
                &lean_out.stdout,
                canon.lean_resource_theorem(),
            )? {
                axiom_set.insert(ax);
            }
        }
        let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
            .iter()
            .filter(|a| axiom_set.contains(**a))
            .map(|a| (*a).to_string())
            .collect();

        let independent_kernel_recheck = if args.independent_kernel {
            let mut required_theorems: Vec<&str> =
                vec![theorem_name.as_str(), nonvac_theorem_name.as_str()];
            if let Some(ref inc_thm) = inclusive_theorem_name {
                required_theorems.push(inc_thm.as_str());
            }
            if let Some(ref canon) = lifted_canon {
                required_theorems.push(canon.lean_frame_theorem());
                required_theorems.push(canon.lean_resource_theorem());
            }
            let report = run_independent_nanoda_strict_8mb(
                &verified_tc.lean_bin,
                &lean_paths,
                &mod_name,
                &required_theorems,
                &sandbox,
                args.timeout_ms,
                &args.trust,
            )?;
            Some(report)
        } else {
            None
        };
        let raw_trust = compute_linked_trust_model_with_pins(
            args.independent_kernel,
            semantics_pinned,
            base_oleans_authenticated,
            callee_store_pinned,
            &args.trust,
            &verified_tc.lean_binary_sha256,
        );
        let honest_trust = if raw_trust == RELEASE_TRUST_MODEL {
            "unpinned-dev".to_string()
        } else {
            raw_trust
        };
        let diag = DevDiagnostic::new(
            honest_trust,
            "non-release custody or single-kernel run",
            "linked",
            verified_tc.lean_binary_sha256.clone(),
        );
        (
            diag.trust_model,
            stmt_blake3,
            static_stack_bound_bytes,
            lean_ms,
            axioms,
            base_olean_pins,
            authenticated_base_olean_pins,
            independent_kernel_recheck,
            None,
            None,
            None,
        )
    };

    // Step 9: Optional registration into trusted callee store happens STRICTLY AFTER
    // `ReleaseChecker::certify` succeeds and returns `ReleaseEvidence` + `compiled_release_olean`!
    validate_register_store_gate(
        args.register_store.as_deref(),
        args.independent_kernel && independent_kernel_recheck.is_some(),
        args.allow_unpinned_callee_store,
        args.expected_dest_store_blake3.as_deref(),
        &args.trust,
    )?;
    if args.register_store.is_some()
        && (trust_model != RELEASE_TRUST_MODEL
            || release_receipt_blake3.is_none()
            || release_receipt.is_none()
            || !is_pinned_release_lean_trust(&args.trust, Some(&verified_tc.lean_binary_sha256)))
    {
        return Err(PccElfError::new(
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
            format!(
                "--register-store requires verified release evidence with trust_model `{RELEASE_TRUST_MODEL}` and pinned release Lean 4.35 SHA-256 (`{PINNED_LEAN_435_BINARY_SHA256}`), got trust_model=`{trust_model}` and lean_binary_sha256=`{}`",
                verified_tc.lean_binary_sha256
            ),
        ));
    }
    let linked_body_subranges = compute_linked_body_subranges(
        caller_bytes.len(),
        linked_image_bytes.len(),
        &verified_callees,
    )?;
    let mut registered_in_store = false;
    let mut registered_lean_module = None;
    let mut store_index_blake3 = None;
    if let Some(ref store_path) = args.register_store {
        let canon_ids = lifted_canon.as_ref().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                "missing consumer-derived CanonicalCalleeIdentifiers for --register-store",
            )
        })?;
        let prior_pin = required_dest_prior_pin.as_ref().ok_or_else(|| {
            PccElfError::new(
                "E_PCC_DEST_STORE_PIN_REQUIRED",
                "missing preflight CalleeStorePriorPin for --register-store",
            )
        })?;
        let verified_olean = compiled_release_olean.ok_or_else(|| {
            PccElfError::new(
                "E_PCC_REGISTER_REQUIRES_PINNED_TRUST",
                "--register-store requires compiled VerifiedOleanBytes minted by ReleaseChecker::certify",
            )
        })?;
        let olean_blake3 = verified_olean.blake3().to_string();
        let ind_export_blake3 = independent_kernel_recheck
            .as_ref()
            .map(|r| r.export_blake3.clone())
            .ok_or_else(|| {
                PccElfError::new(
                    "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL",
                    "--register-store requires independent_kernel_recheck.export_blake3",
                )
            })?;

        let rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: canon_ids.lean_module().to_string(),
                lean_linked_callee_fn: canon_ids.lean_linked_callee_fn().to_string(),
                lean_frame_theorem: canon_ids.lean_frame_theorem().to_string(),
                lean_resource_theorem: Some(canon_ids.lean_resource_theorem().to_string()),
                olean_dir: None,
                olean_blake3: Some(olean_blake3),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: stmt_blake3.clone(),
            semantics_blake3: semantics_blake3.clone(),
            raw_text_blake3: raw_linked_blake3.clone(),
            lean_contract_ident: format!(
                "{}.{}",
                canon_ids.lean_module(),
                canon_ids.lean_linked_callee_fn()
            ),
            lean_theorem: format!("{}.{theorem_name}", canon_ids.lean_module()),
            canonical_ssa_source: ssa_source,
            text_bytes: linked_image_bytes.to_vec(),
            text_hex: bytes_to_hex(linked_image_bytes),
            text_blake3: linked_text_blake3.clone(),
            body_subranges: linked_body_subranges,
            arity: parsed.params.len(),
            static_stack_bytes: static_stack_bound_bytes,
            memory_effect: caller_memory_effect,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: caller_isa_required,
            independent_kernel_verified: true,
            trust_model: trust_model.clone(),
            export_blake3: Some(ind_export_blake3),
        };
        let (published_rec, new_store_index_blake3) = publish_verified_linked_callee_to_store(
            store_path,
            canon_ids,
            &verified_olean,
            rec,
            &semantics_blake3,
            prior_pin,
        )?;
        let committed_lean_module = match &published_rec.origin {
            CalleeOrigin::CertifiedCaller { lean_module, .. } => lean_module.clone(),
            CalleeOrigin::Builtin { .. } => {
                return Err(PccElfError::new(
                    "E_CALL_STORE_BUILTIN_FORBIDDEN",
                    "published scalar callee record unexpectedly has CalleeOrigin::Builtin",
                ));
            }
        };
        registered_in_store = true;
        registered_lean_module = Some(committed_lean_module);
        store_index_blake3 = Some(new_store_index_blake3);
    }

    let inclusive_resource_verified = inclusive_theorem_name.is_some();
    let verified_call_sites =
        collect_verified_linked_call_sites(&parsed.prog.body, &verified_callees)?;

    Ok(VerifyLinkedPccReceipt {
        schema: PCC_LINKED_RECEIPT_SCHEMA.to_string(),
        status: "verified".to_string(),
        verified: true,
        trust_model,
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
        call_sites: verified_call_sites,
        transitive_isa_required,
        lean_binary_sha256: verified_tc.lean_binary_sha256,
        lean_ms,
        axioms,
        inclusive_resource_verified,
        entry_pre_nonvacuous_verified: true,
        base_olean_pins,
        authenticated_base_olean_pins,
        independent_kernel_recheck,
        registered_in_store,
        registered_lean_module,
        store_index_blake3,
        release_receipt_blake3,
        release_receipt,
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
        assert!(lean.contains("validateLinkedBinary_inclusive_sound"));
        assert!(lean.contains("NoblePccLinked_0123456789abcdef_inclusive_resource_sound"));
        assert!(lean.contains("inclusiveStepBound"));
        assert!(lean.contains("#print axioms NoblePccLinked_0123456789abcdef_linked_binary_sound"));
        assert!(lean.contains("#print axioms NoblePccLinked_0123456789abcdef_inclusive_resource_sound"));
        assert!(!lean.contains("leafZeroPeakStack"));
        assert!(lean.contains("checkProgSafe_sound"));
        assert!(lean.contains("caller_to_callee_inclusive_contract"));
        assert!(lean.contains("StackMemDisjoint"));
        assert!(lean.contains("stepBound"));
        assert!(!lean.contains("import Lean"));
    }

    #[test]
    fn register_store_always_requires_independent_kernel_even_with_allow_unpinned_semantics() {
        let store = Path::new("/tmp/test-callee-store.json");
        let strict = LeanTrustOptions::default();

        // Fail closed when --register-store is requested without --independent-kernel!
        let err = validate_register_store_gate(Some(store), false, false, None, &strict)
            .expect_err("register-store without --independent-kernel MUST fail closed");
        assert_eq!(err.code, "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL");

        // Passes when --independent-kernel is enabled.
        validate_register_store_gate(Some(store), true, false, None, &strict)
            .expect("register-store with --independent-kernel passes");

        // MUST STILL fail closed when --allow-unpinned-semantics is passed WITHOUT --independent-kernel!
        let dev_sem = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        let err_dev = validate_register_store_gate(Some(store), false, false, None, &dev_sem)
            .expect_err("register-store + --allow-unpinned-semantics without --independent-kernel MUST fail closed");
        assert_eq!(err_dev.code, "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL");

        // MUST ALSO fail closed with E_PCC_REGISTER_REQUIRES_PINNED_TRUST when
        // --allow-unpinned-semantics OR --allow-unpinned-lean is passed WITH --independent-kernel!
        let err_unpinned_sem =
            validate_register_store_gate(Some(store), true, false, None, &dev_sem)
                .expect_err("register-store with --allow-unpinned-semantics MUST fail closed");
        assert_eq!(
            err_unpinned_sem.code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );

        let dev_lean = LeanTrustOptions {
            allow_unpinned_lean: true,
            ..LeanTrustOptions::default()
        };
        let err_unpinned_lean =
            validate_register_store_gate(Some(store), true, false, None, &dev_lean)
                .expect_err("register-store with --allow-unpinned-lean MUST fail closed");
        assert_eq!(
            err_unpinned_lean.code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );

        // Passes when --register-store is not requested.
        validate_register_store_gate(None, false, false, None, &strict)
            .expect("no register-store passes without independent-kernel");
        validate_register_store_gate(None, true, false, None, &dev_sem)
            .expect("no register-store passes under unpinned-dev");
    }

    #[test]
    fn universal_simd_init_quantified_for_bytes_eq_avx512_and_k1_avx2_lut() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let bytes_eq_rec = reg.get_builtin(BuiltinCalleeKind::BytesEqAvx512);
        let src_eq = format!(
            "@pre readable_slice 0 2 1024\n\
             @pre readable_slice 1 2 1024\n\
             fn eq_caller(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {{\n\
               %r = call @bytes_eq_avx512#{} (%a, %b, %n)\n\
               ret %r\n\
             }}\n",
            &bytes_eq_rec.ssa_blake3[..16]
        );
        let parsed_eq = parse_nssa_call_fn(&src_eq, &reg).expect("parse eq_caller");
        let (lean_eq, _) = render_consumer_linked_pcc_lean(
            "TestUniversalEq",
            &parsed_eq,
            &[256],
            &[0x90u8; 32],
            &[0x90u8; 64],
            &"33".repeat(32),
            false,
        )
        .expect("render eq_caller");
        assert!(lean_eq.contains("execBytesEqCalleeWithVec ymmInit zmmHiInit kInit"));
        assert!(lean_eq.contains("bytes_eq_avx512_callee_sound_any_vec"));
        assert!(lean_eq.contains("bytes_eq_avx512_resource_sound_any_vec"));
        assert!(!lean_eq.contains("execBytesEqCallee,"));
        assert!(!lean_eq.contains("bytes_eq_avx512_callee_sound ("));
        assert!(lean_eq.contains("theorem TestUniversalEq_linked_binary_sound\n  (ymmInit : YmmReg → Ymm)"));
        assert!(lean_eq.contains("theorem TestUniversalEq_inclusive_resource_sound\n  (ymmInit : YmmReg → Ymm)"));

        let bcs_hash = noble_ssa::nssa_call_ir::BYTE_CLASS_SCANNER_CONTRACT_BLAKE3;
        let src_k1 = format!(
            "@pre readable_slice 0 2 1048576\n\
             @pre writable_const 1 8\n\
             fn scan_avx2(buf.u8 %buf, buf %out_stats, %n: i64) -> i64 {{\n\
               %cnt = call @contract#{} (%buf, %out_stats, %n)\n\
               ret %cnt\n\
             }}\n",
            bcs_hash
        );
        let mut overrides = BTreeMap::new();
        overrides.insert(bcs_hash.to_string(), "k1_avx2_lut".to_string());
        let parsed_k1 =
            parse_nssa_call_fn_with_contract_impls(&src_k1, &reg, &overrides).expect("parse k1");
        let (lean_k1, _) = render_consumer_linked_pcc_lean(
            "TestUniversalK1",
            &parsed_k1,
            &[256],
            &[0x90u8; 32],
            &[0x90u8; 64],
            &"44".repeat(32),
            false,
        )
        .expect("render k1");
        assert!(lean_k1.contains(&format!(
            "X86_64ContractSwapSem.k1Avx2LinkedCallee 256 \"{bcs_hash}\" ymmInit zmmHiInit kInit"
        )));
        assert!(lean_k1.contains(&format!(
            "X86_64ContractSwapSem.k1_avx2_resource_sound \"{bcs_hash}\" ymmInit zmmHiInit kInit"
        )));
        assert!(!lean_k1.contains(&format!(
            "k1_avx2_resource_sound \"{bcs_hash}\" (fun"
        )));
        assert!(lean_k1.contains("theorem TestUniversalK1_linked_binary_sound\n  (ymmInit : YmmReg → Ymm)"));
        assert!(lean_k1.contains("theorem TestUniversalK1_inclusive_resource_sound\n  (ymmInit : YmmReg → Ymm)"));
    }

    #[test]
    fn inclusive_resource_sound_emitted_for_builtin_leaves_and_omitted_for_lifted_callers() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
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
        for (impl_name, expected_thm) in [
            ("k1_base_scalar", "X86_64ContractSwapSem.k1_base_resource_sound"),
            ("k1_fast_bitmask", "X86_64ContractSwapSem.k1_fast_resource_sound"),
            ("k1_avx2_lut", "X86_64ContractSwapSem.k1_avx2_resource_sound"),
        ] {
            let mut overrides = BTreeMap::new();
            overrides.insert(bcs_hash.to_string(), impl_name.to_string());
            let parsed =
                parse_nssa_call_fn_with_contract_impls(&src, &reg, &overrides).expect("parse");
            assert!(all_callees_support_inclusive_resource_sound(&parsed));
            let (lean, _) = render_consumer_linked_pcc_lean(
                "TestIncLeaf",
                &parsed,
                &[256],
                &[0x90u8; 32],
                &[0x90u8; 64],
                &"11".repeat(32),
                false,
            )
            .expect("render");
            assert!(lean.contains("theorem TestIncLeaf_inclusive_resource_sound"));
            assert!(lean.contains("validateLinkedBinary_inclusive_sound"));
            assert!(lean.contains(expected_thm));
            assert!(lean.contains("#print axioms TestIncLeaf_inclusive_resource_sound"));
            assert!(!lean.contains("leafZeroPeakStack"));
        }

        // Strict NSSA-2B+: CertifiedCaller callee missing `lean_resource_theorem` MUST reject fail-closed!
        let mut lifted = parse_nssa_call_fn(
            "@pre readable_const 0 16\n@pre readable_slice 0 1 1024\n\
             fn mid_demo(buf.u8 %buf, %n: i64) -> i64 {\n\
               %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)\n\
               ret %h\n\
             }\n",
            &reg,
        )
        .expect("parse");
        let inner = lifted.clone();
        lifted.callees[0].origin = CalleeOrigin::CertifiedCaller {
            depth: 2,
            lean_module: "NoblePccLinked_deadbeef01234567".to_string(),
            lean_linked_callee_fn: "NoblePccLinked_deadbeef01234567_as_linked_callee".to_string(),
            lean_frame_theorem: "NoblePccLinked_deadbeef01234567_lifted_frame_preserving"
                .to_string(),
            lean_resource_theorem: None,
            olean_dir: None,
            olean_blake3: None,
            parsed_fn: Box::new(inner),
        };
        assert!(!all_callees_support_inclusive_resource_sound(&lifted));
        let err_missing_res = render_consumer_linked_pcc_lean(
            "TestDepth3",
            &lifted,
            &[256],
            &[0x90u8; 32],
            &[0x90u8; 64],
            &"22".repeat(32),
            false,
        )
        .expect_err("CertifiedCaller with lean_resource_theorem: None must reject fail-closed");
        assert_eq!(err_missing_res.code, "E_PCC_CALLEE_BINDING_MISMATCH");

        // NSSA-2B lifted CertifiedCaller callee (canonical `lean_resource_theorem: Some`) ->
        // emits `_inclusive_resource_sound` AND `#print axioms` for both lifted roots when exporting!
        if let CalleeOrigin::CertifiedCaller {
            ref mut lean_resource_theorem,
            ..
        } = lifted.callees[0].origin
        {
            *lean_resource_theorem =
                Some("NoblePccLinked_deadbeef01234567_lifted_resource_sound".to_string());
        }
        assert!(all_callees_support_inclusive_resource_sound(&lifted));
        let (lean_lifted_inc, _) = render_consumer_linked_pcc_lean(
            "TestDepth3Inc",
            &lifted,
            &[256],
            &[0x90u8; 32],
            &[0x90u8; 64],
            &"22".repeat(32),
            true,
        )
        .expect("render depth3 inclusive");
        assert!(lean_lifted_inc.contains("theorem TestDepth3Inc_inclusive_resource_sound"));
        assert!(lean_lifted_inc.contains("theorem TestDepth3Inc_lifted_resource_sound"));
        assert!(lean_lifted_inc.contains("caller_to_callee_inclusive_contract_resource_sound"));
        assert!(lean_lifted_inc.contains("#print axioms TestDepth3Inc_inclusive_resource_sound"));
        assert!(lean_lifted_inc.contains("#print axioms TestDepth3Inc_entry_pre_nonvacuous"));
        assert!(lean_lifted_inc.contains("#print axioms TestDepth3Inc_lifted_frame_preserving"));
        assert!(lean_lifted_inc.contains("#print axioms TestDepth3Inc_lifted_resource_sound"));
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
        let semantics_blake3 = "12".repeat(32);
        let mod_name = compute_linked_module_name(
            &parsed,
            parsed.params.len(),
            8 + parsed.prog.frame_bytes + 8,
            CalleeMemoryEffect::ReadOnly,
            IsaRequirement::BaselineX86_64,
            &text_blake3,
            &semantics_blake3,
        )
        .expect("compute module name");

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
                lean_resource_theorem: Some(format!("{mod_name}_lifted_resource_sound")),
                olean_dir: Some(sandbox.cwd.display().to_string()),
                olean_blake3: Some(legit_olean_hash.clone()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"test-stmt-forged-olean").to_hex().to_string(),
            semantics_blake3: semantics_blake3.clone(),
            raw_text_blake3: raw_text_blake3.clone(),
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{mod_name}_linked_binary_sound"),
            canonical_ssa_source: src.to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: text_bytes.len() as u64,
            }],
            text_bytes,
            text_hex: bytes_to_hex(&[0x90u8; 64]),
            text_blake3,
            arity: parsed.params.len(),
            static_stack_bytes: 8 + parsed.prog.frame_bytes + 8,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-linked-export").to_hex().to_string()),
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

        // Negative control 1D: Entry lacking independent_kernel_verified=true MUST fail closed!
        // First, inconsistent (`independent_kernel_verified=false` with `export_blake3=Some`)
        // fails record integrity; second, valid non-independent record (`export_blake3=None`)
        // fails with `E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL`!
        let mut rec_inconsistent = rec.clone();
        rec_inconsistent.independent_kernel_verified = false;
        let err_inconsistent =
            verify_certified_callee_olean_binding(&rec_inconsistent, &semantics_blake3)
                .expect_err("must reject independent_kernel_verified=false with Some(export_blake3)");
        assert_eq!(err_inconsistent.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");

        let mut rec_no_ind = rec.clone();
        rec_no_ind.independent_kernel_verified = false;
        rec_no_ind.export_blake3 = None;
        let err_no_ind = verify_certified_callee_olean_binding(&rec_no_ind, &semantics_blake3)
            .expect_err("must reject callee without independent_kernel_verified");
        assert_eq!(err_no_ind.code, "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL");

        // Negative control 1E: `unpinned-dev` callee-store entry (even with matching sidecar
        // binding!) MUST fail closed under strict trust with `E_PCC_UNPINNED_CALLEE_STORE_ENTRY`,
        // while being allowed only when `allow_unpinned_semantics || allow_unpinned_lean` is set!
        let mut rec_unpinned_dev = rec.clone();
        rec_unpinned_dev.trust_model = "unpinned-dev".to_string();
        let dev_binding = write_callee_olean_binding(
            &sandbox.cwd,
            &rec_unpinned_dev,
            &legit_olean_hash,
            &semantics_blake3,
        )
        .expect("write unpinned-dev binding");
        rec_unpinned_dev.precond_summary = format!(
            "EntryExtentPre(depth={};binding={})",
            parsed.depth, dev_binding.binding_blake3
        );
        let err_strict_unpinned =
            verify_certified_callee_olean_binding(&rec_unpinned_dev, &semantics_blake3)
                .expect_err("strict load MUST reject unpinned-dev callee-store entry");
        assert_eq!(
            err_strict_unpinned.code,
            "E_PCC_UNPINNED_CALLEE_STORE_ENTRY"
        );
        let dev_trust = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        verify_certified_callee_olean_binding_with_trust(
            &rec_unpinned_dev,
            &semantics_blake3,
            &dev_trust,
        )
        .expect("explicit unpinned-dev trust allows loading unpinned-dev entry");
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

    #[test]
    fn pinned_call_link_semantics_blake3_matches_head_and_rejects_mismatch_fail_closed() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let computed = compute_call_link_semantics_blake3(&proof_dir)
            .expect("compute call-link semantics closure");
        assert_eq!(
            computed, PINNED_CALL_LINK_SEMANTICS_BLAKE3,
            "PINNED_CALL_LINK_SEMANTICS_BLAKE3 must match HEAD verification/gpu-lower/proofs/"
        );

        // Positive: pinned hash passes under strict default trust options.
        let strict = LeanTrustOptions::default();
        assert!(verify_call_link_semantics_pin(&computed, &strict).expect("pinned passes"));

        // Negative: tampered/mismatched semantics hash rejected fail-closed with E_PCC_SEMANTICS_PIN_MISMATCH!
        let fake_sem = blake3::hash(b"tampered-lean-semantics").to_hex().to_string();
        let err = verify_call_link_semantics_pin(&fake_sem, &strict)
            .expect_err("must reject unpinned/mismatched semantics closure");
        assert_eq!(err.code, "E_PCC_SEMANTICS_PIN_MISMATCH");

        // Explicit opt-in `--allow-unpinned-semantics` permits dev run and marks trust_model="unpinned-dev"!
        let dev_opt = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        let pinned = verify_call_link_semantics_pin(&fake_sem, &dev_opt)
            .expect("explicit --allow-unpinned-semantics opts into dev mode");
        assert!(!pinned);
        assert_eq!(
            compute_linked_trust_model(true, pinned, &dev_opt, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
    }

    #[test]
    fn trust_model_is_honest_across_lean_only_independent_and_unpinned_dev() {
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
            compute_linked_trust_model(false, true, &strict, PINNED_LEAN_435_BINARY_SHA256),
            "lean4.35-only"
        );
        assert!(
            !compute_linked_trust_model(false, true, &strict, PINNED_LEAN_435_BINARY_SHA256)
                .contains("nanoda"),
            "lean4.35-only trust_model MUST NEVER claim nanoda!"
        );
        assert_eq!(
            compute_linked_trust_model(true, true, &strict, PINNED_LEAN_435_BINARY_SHA256),
            RELEASE_TRUST_MODEL
        );
        assert_eq!(
            compute_linked_trust_model(true, false, &dev_sem, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
        assert_eq!(
            compute_linked_trust_model(true, true, &dev_sem, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
        assert_eq!(
            compute_linked_trust_model(true, true, &dev_lean, PINNED_LEAN_435_BINARY_SHA256),
            "unpinned-dev"
        );
    }

    #[test]
    fn custom_expected_lean_sha256_downgrades_trust_model_and_rejects_register_store() {
        let custom_lean_sha = "ab".repeat(32);
        assert_ne!(custom_lean_sha, PINNED_LEAN_435_BINARY_SHA256);

        let custom_trust = LeanTrustOptions {
            expected_lean_sha256: Some(custom_lean_sha.clone()),
            ..LeanTrustOptions::default()
        };

        // 1. Custom non-release `--expected-lean-sha256` MUST downgrade trust_model to "unpinned-dev"
        //    (even when independent_kernel=true and semantics_pinned=true)!
        assert_eq!(
            compute_linked_trust_model(true, true, &custom_trust, &custom_lean_sha),
            "unpinned-dev"
        );
        assert_eq!(
            compute_linked_trust_model(false, true, &custom_trust, &custom_lean_sha),
            "unpinned-dev"
        );
        assert_eq!(
            compute_linked_trust_model(true, true, &LeanTrustOptions::default(), &custom_lean_sha),
            "unpinned-dev"
        );

        // 2. Custom non-release `--expected-lean-sha256` MUST fail `--register-store` gate
        //    with `E_PCC_REGISTER_REQUIRES_PINNED_TRUST` BEFORE spawning Lean!
        let store = Path::new("/tmp/test-custom-lean-store.json");
        let err = validate_register_store_gate(Some(store), true, false, None, &custom_trust)
            .expect_err("custom --expected-lean-sha256 MUST fail --register-store");
        assert_eq!(err.code, "E_PCC_REGISTER_REQUIRES_PINNED_TRUST");

        // 3. Explicit `--expected-lean-sha256` override (even equal to default) is disqualified from
        //    pinned release trust to stay unified with `PinnedToolchain::verify`!
        let release_explicit = LeanTrustOptions {
            expected_lean_sha256: Some(PINNED_LEAN_435_BINARY_SHA256.to_string()),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_linked_trust_model(
                true,
                true,
                &release_explicit,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert_eq!(
            compute_linked_trust_model(
                true,
                true,
                &LeanTrustOptions::default(),
                PINNED_LEAN_435_BINARY_SHA256
            ),
            RELEASE_TRUST_MODEL
        );
        validate_register_store_gate(Some(store), true, false, None, &LeanTrustOptions::default())
            .expect("default pinned trust passes register gate");
    }

    #[test]
    fn base_olean_cache_rejects_bare_tampered_stale_source_and_unpinned_oleans() {
        let sandbox = LinkedSandbox::create("base_olean_manifest_test").expect("sandbox");
        let olean_dir = sandbox.cwd.join("oleans");
        fs::create_dir_all(&olean_dir).expect("mkdir oleans");
        let canon_olean_dir = fs::canonicalize(&olean_dir).expect("canonicalize oleans");
        let proof_dir = sandbox.cwd.join("proofs");
        fs::create_dir_all(&proof_dir).expect("mkdir proofs");

        // Synthesize a fake proof_dir with all CALL_LINK_LEAN_MODULES source files.
        for &m in CALL_LINK_LEAN_MODULES {
            fs::write(proof_dir.join(format!("{m}.lean")), format!("-- {m} v1\n"))
                .expect("write lean src");
        }
        let (sem_v1, snap_v1) =
            read_and_hash_call_link_semantics_snapshot(&proof_dir).expect("sem v1");
        let lean_sha = blake3::hash(b"lean-4.35-binary-digest").to_hex().to_string();

        let diag_warm_trust = LeanTrustOptions {
            allow_unpinned_base_cache: true,
            ..LeanTrustOptions::default()
        };

        // 1a. Warm unpinned `--olean-dir` rejected PRE-ELABORATION by default (R11 P1 #3)!
        fs::write(olean_dir.join("NobleMemSem.olean"), b"BARE_FORGED_OLEAN")
            .expect("write bare olean");
        let err_unpinned_default = ensure_call_link_oleans(EnsureCallLinkOleansParams {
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

        // 1b. Warm unpinned `--olean-dir` on `--register-store` -> E_PCC_REGISTER_UNPINNED_BASE_CACHE!
        let err_unpinned_reg = ensure_call_link_oleans(EnsureCallLinkOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: true,
            sandbox: &sandbox,
            trust: &LeanTrustOptions::default(),
        })
        .expect_err("must reject unpinned warm --olean-dir on --register-store");
        assert_eq!(err_unpinned_reg.code, "E_PCC_REGISTER_UNPINNED_BASE_CACHE");

        // 1c. Bare `.olean` without `base-oleans-manifest.json` under diagnostic opt-in -> E_PCC_OLEAN_CACHE_TAMPERED!
        let err_bare = ensure_call_link_oleans(EnsureCallLinkOleansParams {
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
        for &m in CALL_LINK_LEAN_MODULES {
            let payload = format!("VALID_OLEAN_{m}_V1");
            let p = olean_dir.join(format!("{m}.olean"));
            fs::write(&p, payload.as_bytes()).expect("write olean");
            modules.insert(
                m.to_string(),
                blake3::hash(payload.as_bytes()).to_hex().to_string(),
            );
        }
        let manifest_blake3 = compute_base_oleans_manifest_blake3(&sem_v1, &lean_sha, &modules);
        let manifest = BaseOleansManifest {
            schema: BASE_OLEANS_MANIFEST_SCHEMA.to_string(),
            semantics_blake3: sem_v1.clone(),
            lean_binary_sha256: lean_sha.clone(),
            modules: modules.clone(),
            manifest_blake3,
        };
        fs::write(
            olean_dir.join(BASE_OLEANS_MANIFEST_FILENAME),
            serde_json::to_string_pretty(&manifest).unwrap(),
        )
        .expect("write manifest");

        let err_warm_strict = ensure_call_link_oleans(EnsureCallLinkOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &LeanTrustOptions::default(),
        })
        .expect_err("unpinned warm --olean-dir MUST fail closed pre-elaboration by default");
        assert_eq!(err_warm_strict.code, "E_PCC_UNPINNED_BASE_CACHE_FORBIDDEN");

        let (hit_oleans, hit_auth) = ensure_call_link_oleans(EnsureCallLinkOleansParams {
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
            !hit_auth,
            "unpinned warm cache under --allow-unpinned-base-cache MUST report base_oleans_authenticated=false"
        );
        assert_eq!(
            compute_linked_trust_model_with_pins(
                true,
                true,
                hit_auth,
                true,
                &diag_warm_trust,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert!(
            compute_linked_authenticated_base_olean_pins(
                &modules,
                hit_auth,
                true,
                true,
                &diag_warm_trust,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none(),
            "unpinned warm cache MUST emit authenticated_base_olean_pins: None"
        );
        assert_eq!(
            validate_register_store_gate(
                Some(Path::new("/tmp/store.json")),
                true,
                false,
                None,
                &diag_warm_trust
            )
            .expect_err("--register-store MUST forbid --allow-unpinned-base-cache")
            .code,
            "E_PCC_REGISTER_REQUIRES_PINNED_TRUST"
        );
        let _ = &canon_olean_dir;
        assert_eq!(hit_oleans.len(), CALL_LINK_LEAN_MODULES.len());
        for (&m, h) in CALL_LINK_LEAN_MODULES.iter().zip(
            CALL_LINK_LEAN_MODULES
                .iter()
                .map(|m| modules.get(*m).expect("module hash")),
        ) {
            assert_eq!(hit_oleans.get(m).expect("verified olean").blake3(), h);
        }

        // 3. Mutate ONE `.lean` source file under the warm `--olean-dir` -> semantics_blake3 changes ->
        //    ensure_call_link_oleans MUST reject stale `.olean` fail-closed (NEVER import stale `.olean`)!
        fs::write(
            proof_dir.join("X86_64CallLinkSem.lean"),
            "-- X86_64CallLinkSem MUTATED v2\n",
        )
        .expect("mutate lean src");
        let (sem_v2, snap_v2) =
            read_and_hash_call_link_semantics_snapshot(&proof_dir).expect("sem v2");
        assert_ne!(sem_v1, sem_v2);
        let err_stale = ensure_call_link_oleans(EnsureCallLinkOleansParams {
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
        let req_pins_no_table = LeanTrustOptions {
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        let err_unauth = ensure_call_link_oleans(EnsureCallLinkOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &req_pins_no_table,
        })
        .expect_err("require_pinned_oleans without table must reject");
        assert_eq!(err_unauth.code, "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED");

        let mut wrong_pins = modules.clone();
        wrong_pins.insert(
            "X86_64CallLinkSem".to_string(),
            blake3::hash(b"wrong-pin").to_hex().to_string(),
        );
        let wrong_pin_trust = LeanTrustOptions {
            expected_olean_blake3: wrong_pins,
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        let err_pin_mismatch = ensure_call_link_oleans(EnsureCallLinkOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &wrong_pin_trust,
        })
        .expect_err("mismatched expected_olean_blake3 must reject");
        assert_eq!(err_pin_mismatch.code, "E_PCC_OLEAN_MANIFEST_UNAUTHENTICATED");

        // Matching expected_olean_blake3 passes with base_oleans_authenticated = true!
        let exact_pin_trust = LeanTrustOptions {
            expected_olean_blake3: modules,
            require_pinned_oleans: true,
            ..LeanTrustOptions::default()
        };
        let (_pinned_oleans, pinned_auth) = ensure_call_link_oleans(EnsureCallLinkOleansParams {
            source_snapshot: &snap_v1,
            lean_bin: Path::new("/nonexistent/lean"),
            lean_binary_sha256: &lean_sha,
            semantics_blake3: &sem_v1,
            explicit_olean_dir: Some(&olean_dir),
            is_registering: false,
            sandbox: &sandbox,
            trust: &exact_pin_trust,
        })
        .expect("exact pinned oleans pass");
        assert!(pinned_auth);

        // 5. Tamper 1 byte of a cached `.olean` -> E_PCC_OLEAN_CACHE_TAMPERED!
        fs::write(
            olean_dir.join("X86_64CallLinkSem.olean"),
            b"TAMPERED_OLEAN_BYTES",
        )
        .expect("tamper olean");
        let err_tamper = ensure_call_link_oleans(EnsureCallLinkOleansParams {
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
    fn staged_base_excludes_rogue_and_stale_oleans_and_lean_path_is_fresh_first() {
        let sandbox = LinkedSandbox::create("staged_base_isolation_test").expect("sandbox");
        let base_olean_dir = sandbox.cwd.join("raw_base_oleans");
        let callee_store_oleans = sandbox.cwd.join("callee_store_oleans");
        let proof_dir = sandbox.cwd.join("proofs");
        fs::create_dir_all(&base_olean_dir).expect("mkdir raw_base_oleans");
        fs::create_dir_all(&callee_store_oleans).expect("mkdir callee_store_oleans");
        fs::create_dir_all(&proof_dir).expect("mkdir proofs");

        for &m in CALL_LINK_LEAN_MODULES {
            fs::write(proof_dir.join(format!("{m}.lean")), format!("-- {m} v1\n"))
                .expect("write lean src");
        }
        let (sem_hash, snap) =
            read_and_hash_call_link_semantics_snapshot(&proof_dir).expect("snapshot");
        let lean_sha = PINNED_LEAN_435_BINARY_SHA256.to_string();

        // Populate authentic manifested base `.olean`s in `base_olean_dir`.
        let mut modules = BTreeMap::new();
        for &m in CALL_LINK_LEAN_MODULES {
            let payload = format!("AUTH_BASE_{m}");
            fs::write(base_olean_dir.join(format!("{m}.olean")), payload.as_bytes())
                .expect("write base olean");
            modules.insert(
                m.to_string(),
                blake3::hash(payload.as_bytes()).to_hex().to_string(),
            );
        }
        let manifest_blake3 = compute_base_oleans_manifest_blake3(&sem_hash, &lean_sha, &modules);
        let manifest = BaseOleansManifest {
            schema: BASE_OLEANS_MANIFEST_SCHEMA.to_string(),
            semantics_blake3: sem_hash.clone(),
            lean_binary_sha256: lean_sha.clone(),
            modules,
            manifest_blake3,
        };
        fs::write(
            base_olean_dir.join(BASE_OLEANS_MANIFEST_FILENAME),
            serde_json::to_string_pretty(&manifest).unwrap(),
        )
        .expect("write manifest");

        // Plant rogue/stale `NoblePccLinked_*.olean` files in BOTH `--olean-dir` AND callee-store `oleans/`!
        let rogue_in_base = "NoblePccLinked_deadbeef01234567";
        let rogue_in_store = "NoblePccLinked_cafebabe89abcdef";
        let stale_self = "NoblePccLinked_1111222233334444";
        let legit_callee = "NoblePccLinked_5555666677778888";
        fs::write(
            base_olean_dir.join(format!("{rogue_in_base}.olean")),
            b"ROGUE_SHADOW_IN_BASE_DIR",
        )
        .expect("plant rogue in base dir");
        fs::write(
            callee_store_oleans.join(format!("{rogue_in_store}.olean")),
            b"ROGUE_SHADOW_IN_CALLEE_STORE_DIR",
        )
        .expect("plant rogue in callee store dir");
        let legit_bytes = b"AUTHENTIC_CALLEE_OLEAN".to_vec();
        let legit_hash = blake3::hash(&legit_bytes).to_hex().to_string();
        let stale_self_bytes = b"STALE_SELF_REGISTERED_OLEAN".to_vec();
        let stale_self_hash = blake3::hash(&stale_self_bytes).to_hex().to_string();
        fs::write(
            callee_store_oleans.join(format!("{legit_callee}.olean")),
            &legit_bytes,
        )
        .expect("write legit callee olean");
        fs::write(
            callee_store_oleans.join(format!("{stale_self}.olean")),
            &stale_self_bytes,
        )
        .expect("write stale self olean");

        let admitted = vec![
            AdmittedCalleeOlean::from_verified(
                legit_callee.to_string(),
                VerifiedOleanBytes::from_authenticated_bytes(
                    legit_bytes.clone(),
                    &legit_hash,
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    "test legit callee",
                )
                .expect("verified legit callee"),
            ),
            AdmittedCalleeOlean::from_verified(
                stale_self.to_string(),
                VerifiedOleanBytes::from_authenticated_bytes(
                    stale_self_bytes,
                    &stale_self_hash,
                    "E_PCC_LINKED_OLEAN_HASH_MISMATCH",
                    "test stale self callee",
                )
                .expect("verified stale self"),
            ),
        ];

        stage_admitted_linked_oleans(
            &base_olean_dir,
            &sem_hash,
            &lean_sha,
            &LeanTrustOptions::default(),
            &admitted,
            Some(stale_self),
            &sandbox.staged_base,
        )
        .expect("stage admitted linked oleans");

        // (a) Verify ONLY CALL_LINK_LEAN_MODULES + legit_callee were staged; rogue & stale_self NEVER enter staged_base!
        for &m in CALL_LINK_LEAN_MODULES {
            assert!(
                sandbox.staged_base.join(format!("{m}.olean")).is_file(),
                "admitted base module `{m}.olean` must be staged"
            );
        }
        assert_eq!(
            fs::read(sandbox.staged_base.join(format!("{legit_callee}.olean")))
                .expect("read staged legit callee"),
            legit_bytes
        );
        assert!(
            !sandbox
                .staged_base
                .join(format!("{rogue_in_base}.olean"))
                .exists(),
            "rogue NoblePccLinked_*.olean in --olean-dir MUST NEVER be staged into staged_base"
        );
        assert!(
            !sandbox
                .staged_base
                .join(format!("{rogue_in_store}.olean"))
                .exists(),
            "rogue NoblePccLinked_*.olean in callee-store oleans/ MUST NEVER be staged into staged_base"
        );
        assert!(
            !sandbox
                .staged_base
                .join(format!("{stale_self}.olean"))
                .exists(),
            "stale registered copy of currently-verified module MUST NEVER be staged into staged_base"
        );

        #[cfg(unix)]
        {
            let dir_mode = fs::metadata(&sandbox.staged_base)
                .expect("staged_base meta")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(dir_mode, 0o500, "staged_base dir must be read-only 0o500");
            let file_mode = fs::metadata(sandbox.staged_base.join("X86_64CallLinkSem.olean"))
                .expect("staged file meta")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(file_mode, 0o400, "staged .olean files must be read-only 0o400");
        }

        // (b) Verify `build_linked_lean_paths` places `out_olean` STRICTLY BEFORE `staged_base`
        //     and NEVER includes raw `--olean-dir` or raw callee-store `oleans/`.
        let paths = build_linked_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
        assert_eq!(paths.len(), 2);
        assert_eq!(paths[0], sandbox.out_olean.as_path());
        assert_eq!(paths[1], sandbox.staged_base.as_path());
        assert_ne!(paths[0], base_olean_dir.as_path());
        assert_ne!(paths[1], base_olean_dir.as_path());
        assert_ne!(paths[1], callee_store_oleans.as_path());

        // (c) Verify zero-TOCTOU cold source snapshot preserves pinned in-memory bytes as 0o400/0o500
        //     even if `proof_dir` is mutated on disk after hashing!
        fs::write(
            proof_dir.join("X86_64CallLinkSem.lean"),
            "-- POST-HASH TOCTOU TAMPER\n",
        )
        .expect("mutate proof_dir after hash");
        materialize_readonly_call_link_source_snapshot(&snap, &sandbox.src_snapshot)
            .expect("materialize snapshot");
        assert_eq!(
            fs::read_to_string(sandbox.src_snapshot.join("X86_64CallLinkSem.lean"))
                .expect("read snap"),
            "-- X86_64CallLinkSem v1\n"
        );
        #[cfg(unix)]
        {
            let snap_dir_mode = fs::metadata(&sandbox.src_snapshot)
                .expect("src_snapshot meta")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(snap_dir_mode, 0o500);
            let snap_file_mode = fs::metadata(sandbox.src_snapshot.join("X86_64CallLinkSem.lean"))
                .expect("src_snapshot file meta")
                .permissions()
                .mode()
                & 0o777;
            assert_eq!(snap_file_mode, 0o400);
        }
    }

    #[test]
    fn lifted_caller_derives_transitive_memory_effect_and_digest_binds_isa_and_memory_effect() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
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
        let mut overrides = BTreeMap::new();
        overrides.insert(bcs_hash.to_string(), "k1_avx2_lut".to_string());
        let parsed = parse_nssa_call_fn_with_contract_impls(&src, &reg, &overrides).expect("parse");

        // 1. Transitive memory_effect MUST be WritesOutStatsU64 (NOT hardcoded ReadOnly!).
        let derived_effect = derive_caller_memory_effect(&parsed, &reg);
        assert_eq!(derived_effect, CalleeMemoryEffect::WritesOutStatsU64);

        let text_bytes = vec![0x90u8; 64];
        let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(&text_bytes);
        let semantics_blake3 = PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string();
        let mod_name = compute_linked_module_name(
            &parsed,
            parsed.params.len(),
            8 + parsed.prog.frame_bytes + 16,
            derived_effect,
            IsaRequirement::Avx2YmmXcr0,
            &text_blake3,
            &semantics_blake3,
        )
        .expect("compute module name");

        let sandbox = LinkedSandbox::create("isa_mem_effect_digest_test").expect("sandbox");
        let olean_path = sandbox.cwd.join(format!("{mod_name}.olean"));
        let olean_bytes = b"VALID_SCAN_WIRE_OLEAN";
        fs::write(&olean_path, olean_bytes).expect("write olean");
        let olean_hash = blake3::hash(olean_bytes).to_hex().to_string();

        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.clone(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: Some(format!("{mod_name}_lifted_resource_sound")),
                olean_dir: Some(sandbox.cwd.display().to_string()),
                olean_blake3: Some(olean_hash.clone()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"test-stmt-isa-mem").to_hex().to_string(),
            semantics_blake3: semantics_blake3.clone(),
            raw_text_blake3: raw_text_blake3.clone(),
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{mod_name}_linked_binary_sound"),
            canonical_ssa_source: src,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: text_bytes.len() as u64,
            }],
            text_bytes,
            text_hex: bytes_to_hex(&[0x90u8; 64]),
            text_blake3,
            arity: parsed.params.len(),
            static_stack_bytes: 8 + parsed.prog.frame_bytes + 16,
            memory_effect: derived_effect,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: IsaRequirement::Avx2YmmXcr0,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-linked-export").to_hex().to_string()),
        };
        let digest_orig = compute_callee_contract_digest(&rec).expect("digest orig");
        let binding =
            write_callee_olean_binding(&sandbox.cwd, &rec, &olean_hash, &semantics_blake3)
                .expect("write binding");
        rec.precond_summary = format!(
            "EntryExtentPre(depth={};binding={})",
            parsed.depth, binding.binding_blake3
        );
        verify_certified_callee_olean_binding(&rec, &semantics_blake3)
            .expect("authentic record passes");

        // 2. Downgrading `isa_required` changes contract digest AND fails closed!
        let mut rec_bad_isa = rec.clone();
        rec_bad_isa.isa_required = IsaRequirement::BaselineX86_64;
        let digest_bad_isa = compute_callee_contract_digest(&rec_bad_isa).expect("digest bad isa");
        assert_ne!(
            digest_orig, digest_bad_isa,
            "compute_callee_contract_digest MUST bind isa_required"
        );
        let err_isa = verify_certified_callee_olean_binding(&rec_bad_isa, &semantics_blake3)
            .expect_err("tampered isa_required must fail closed");
        assert_eq!(err_isa.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");

        // 3. Downgrading `memory_effect` to ReadOnly changes contract digest AND fails closed!
        let mut rec_bad_mem = rec.clone();
        rec_bad_mem.memory_effect = CalleeMemoryEffect::ReadOnly;
        let digest_bad_mem = compute_callee_contract_digest(&rec_bad_mem).expect("digest bad mem");
        assert_ne!(
            digest_orig, digest_bad_mem,
            "compute_callee_contract_digest MUST bind memory_effect"
        );
        let err_mem = verify_certified_callee_olean_binding(&rec_bad_mem, &semantics_blake3)
            .expect_err("tampered memory_effect must fail closed");
        assert_eq!(err_mem.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");
    }

    #[test]
    fn noble_ssa_source_tree_contains_zero_command_new_or_clang_invocations() {
        let ssa_src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../noble-ssa/src");
        let mut checked = 0usize;
        for entry in fs::read_dir(&ssa_src_dir).expect("read crates/noble-ssa/src") {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|s| s.to_str()) != Some("rs") {
                continue;
            }
            let src = fs::read_to_string(&path).expect("read noble-ssa .rs");
            assert!(
                !src.contains("Command::new"),
                "TCB VIOLATION: `{}` contains `Command::new`!",
                path.display()
            );
            assert!(
                !src.contains("std::process::Command"),
                "TCB VIOLATION: `{}` imports `std::process::Command`!",
                path.display()
            );
            assert!(
                !src.contains("clang-wrapper") && !src.contains("NOBLE_CLANG_BIN"),
                "TCB VIOLATION: `{}` contains clang invocation config!",
                path.display()
            );
            checked += 1;
        }
        assert!(checked >= 5, "expected to audit >= 5 noble-ssa source files");
    }

    #[test]
    fn mutated_certified_callee_identifiers_and_resource_theorem_reject_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn mid_p11(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  ret %h
}
"#;
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse");
        let text_bytes = vec![0x90u8; 64];
        let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(&text_bytes);
        let semantics_blake3 = "34".repeat(32);
        let mod_name = compute_linked_module_name(
            &parsed,
            parsed.params.len(),
            8 + parsed.prog.frame_bytes + 8,
            CalleeMemoryEffect::ReadOnly,
            IsaRequirement::BaselineX86_64,
            &text_blake3,
            &semantics_blake3,
        )
        .expect("compute module name");

        let sandbox = LinkedSandbox::create("p11_binding_test").expect("sandbox");
        let olean_path = sandbox.cwd.join(format!("{mod_name}.olean"));
        let olean_bytes = b"VALID_P11_OLEAN_BYTES";
        fs::write(&olean_path, olean_bytes).expect("write olean");
        let olean_hash = blake3::hash(olean_bytes).to_hex().to_string();

        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.clone(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: Some(format!("{mod_name}_lifted_resource_sound")),
                olean_dir: Some(sandbox.cwd.display().to_string()),
                olean_blake3: Some(olean_hash.clone()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"test-stmt-p11").to_hex().to_string(),
            semantics_blake3: semantics_blake3.clone(),
            raw_text_blake3: raw_text_blake3.clone(),
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{mod_name}_linked_binary_sound"),
            canonical_ssa_source: src.to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: text_bytes.len() as u64,
            }],
            text_bytes,
            text_hex: bytes_to_hex(&[0x90u8; 64]),
            text_blake3,
            arity: parsed.params.len(),
            static_stack_bytes: 8 + parsed.prog.frame_bytes + 8,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-linked-export").to_hex().to_string()),
        };
        let digest_orig = compute_callee_contract_digest(&rec).expect("digest orig");
        let mut bad_stmt_rec = rec.clone();
        bad_stmt_rec.stmt_blake3 = blake3::hash(b"test-stmt-p11-mutated").to_hex().to_string();
        assert_ne!(
            digest_orig,
            compute_callee_contract_digest(&bad_stmt_rec).expect("digest bad stmt"),
            "compute_callee_contract_digest MUST bind stmt_blake3 (R33 P1-2)"
        );
        let mut bad_sem_rec = rec.clone();
        bad_sem_rec.semantics_blake3 = blake3::hash(b"test-sem-p11-mutated").to_hex().to_string();
        assert_ne!(
            digest_orig,
            compute_callee_contract_digest(&bad_sem_rec).expect("digest bad sem"),
            "compute_callee_contract_digest MUST bind semantics_blake3 (R33 P1-2)"
        );
        let binding =
            write_callee_olean_binding(&sandbox.cwd, &rec, &olean_hash, &semantics_blake3)
                .expect("write binding");
        rec.precond_summary = format!(
            "EntryExtentPre(depth={};binding={})",
            parsed.depth, binding.binding_blake3
        );
        verify_certified_callee_olean_binding(&rec, &semantics_blake3)
            .expect("historical dual-kernel record passes preserving dual label");
        assert_eq!(rec.trust_model, LEGACY_DUAL_KERNEL_TRUST_MODEL);

        // Newly registered triple-kernel (`RELEASE_TRUST_MODEL`) record also passes strict loader!
        let triple_dir = sandbox.cwd.join("triple_rec");
        fs::create_dir_all(&triple_dir).expect("mkdir triple_rec");
        fs::write(triple_dir.join(format!("{mod_name}.olean")), olean_bytes)
            .expect("write triple olean");
        let mut triple_rec = rec.clone();
        triple_rec.trust_model = RELEASE_TRUST_MODEL.to_string();
        if let CalleeOrigin::CertifiedCaller {
            ref mut olean_dir, ..
        } = triple_rec.origin
        {
            *olean_dir = Some(triple_dir.display().to_string());
        }
        let triple_binding =
            write_callee_olean_binding(&triple_dir, &triple_rec, &olean_hash, &semantics_blake3)
                .expect("write triple binding");
        triple_rec.precond_summary = format!(
            "EntryExtentPre(depth={};binding={})",
            parsed.depth, triple_binding.binding_blake3
        );
        verify_certified_callee_olean_binding(&triple_rec, &semantics_blake3)
            .expect("triple-kernel RELEASE_TRUST_MODEL record passes strict loader");

        // 1. Mutating `lean_resource_theorem` changes contract digest AND rejects fail-closed!
        let mut bad_res = rec.clone();
        if let CalleeOrigin::CertifiedCaller {
            ref mut lean_resource_theorem,
            ..
        } = bad_res.origin
        {
            *lean_resource_theorem = Some("EvilTheorem_resource_sound".to_string());
        }
        assert_ne!(
            compute_callee_contract_digest(&bad_res).expect("digest bad_res"),
            digest_orig
        );
        let err_res = verify_certified_callee_olean_binding(&bad_res, &semantics_blake3)
            .expect_err("mutated lean_resource_theorem must reject");
        assert_eq!(err_res.code, "E_PCC_CALLEE_BINDING_MISMATCH");

        // 2. Setting `lean_resource_theorem` to None changes contract digest AND rejects fail-closed!
        let mut none_res = rec.clone();
        if let CalleeOrigin::CertifiedCaller {
            ref mut lean_resource_theorem,
            ..
        } = none_res.origin
        {
            *lean_resource_theorem = None;
        }
        assert_ne!(
            compute_callee_contract_digest(&none_res).expect("digest none_res"),
            digest_orig
        );
        let err_none = verify_certified_callee_olean_binding(&none_res, &semantics_blake3)
            .expect_err("None lean_resource_theorem must reject");
        assert_eq!(err_none.code, "E_PCC_CALLEE_BINDING_MISMATCH");

        // 3. Swapping `lean_frame_theorem` changes contract digest AND rejects fail-closed!
        let mut bad_frame = rec.clone();
        if let CalleeOrigin::CertifiedCaller {
            ref mut lean_frame_theorem,
            ..
        } = bad_frame.origin
        {
            *lean_frame_theorem = format!("{mod_name}_other_frame");
        }
        assert_ne!(
            compute_callee_contract_digest(&bad_frame).expect("digest bad_frame"),
            digest_orig
        );
        let err_frame = verify_certified_callee_olean_binding(&bad_frame, &semantics_blake3)
            .expect_err("swapped lean_frame_theorem must reject");
        assert_eq!(err_frame.code, "E_PCC_CALLEE_BINDING_MISMATCH");

        // 4. Paranoid output validator rejects stderr errors even when sentinel is present:
        validate_leanchecker_paranoid_output(
            &mod_name,
            &format!("replaying {mod_name} with --fresh\n"),
            "",
        )
        .expect("clean paranoid output passes");
        assert!(
            validate_leanchecker_paranoid_output(
                &mod_name,
                &format!("replaying {mod_name} with --fresh\n"),
                "error: kernel mismatch",
            )
            .is_err()
        );
    }

    #[test]
    fn two_distinct_contracts_for_identical_bytes_coexist_without_collision() {
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        // Two callers with IDENTICAL machine bytes & body, but DISTINCT entry preconditions!
        let src_a = r#"
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn shared_code_caller(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  ret %h
}
"#;
        let src_b = r#"
@pre readable_const 0 32
@pre readable_slice 0 1 2048
fn shared_code_caller(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  ret %h
}
"#;
        let parsed_a = parse_nssa_call_fn(src_a, &reg).expect("parse contract A");
        let parsed_b = parse_nssa_call_fn(src_b, &reg).expect("parse contract B");
        assert_ne!(parsed_a.canonical_ssa_blake3, parsed_b.canonical_ssa_blake3);

        let shared_bytes = vec![0x90u8; 64];
        let raw_text_blake3 = blake3::hash(&shared_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(&shared_bytes);
        let semantics_blake3 = PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string();

        let mod_a = compute_linked_module_name(
            &parsed_a,
            parsed_a.params.len(),
            8 + parsed_a.prog.frame_bytes + 8,
            CalleeMemoryEffect::ReadOnly,
            IsaRequirement::BaselineX86_64,
            &text_blake3,
            &semantics_blake3,
        )
        .expect("mod A");
        let mod_b = compute_linked_module_name(
            &parsed_b,
            parsed_b.params.len(),
            8 + parsed_b.prog.frame_bytes + 8,
            CalleeMemoryEffect::ReadOnly,
            IsaRequirement::BaselineX86_64,
            &text_blake3,
            &semantics_blake3,
        )
        .expect("mod B");
        assert_ne!(
            mod_a, mod_b,
            "two distinct contracts for identical machine bytes MUST NOT share a .olean module name"
        );

        let sandbox = LinkedSandbox::create("coexist_contracts").expect("sandbox");
        let store_olean_dir = sandbox.cwd.join("oleans");
        fs::create_dir_all(&store_olean_dir).expect("create oleans dir");
        let store_path = sandbox.cwd.join("callee-store.json");

        let mk_and_publish = |parsed: &ParsedScalarCallFn,
                              src: &str,
                              mod_name: &str,
                              olean_payload: &[u8]|
         -> CalleeRecord {
            let private_olean = sandbox.out_olean.join(format!("{mod_name}.olean"));
            fs::write(&private_olean, olean_payload).expect("write private olean");
            let verified_olean =
                VerifiedOleanBytes::from_private_sandbox_build(&private_olean)
                    .expect("verified olean");
            let canon_ids =
                CanonicalCalleeIdentifiers::from_validated_module(mod_name).expect("canon ids");
            let mut rec = CalleeRecord {
                origin: CalleeOrigin::CertifiedCaller {
                    depth: parsed.depth,
                    lean_module: canon_ids.lean_module().to_string(),
                    lean_linked_callee_fn: canon_ids.lean_linked_callee_fn().to_string(),
                    lean_frame_theorem: canon_ids.lean_frame_theorem().to_string(),
                    lean_resource_theorem: Some(canon_ids.lean_resource_theorem().to_string()),
                    olean_dir: Some(store_olean_dir.display().to_string()),
                    olean_blake3: Some(verified_olean.blake3().to_string()),
                    parsed_fn: Box::new(parsed.clone()),
                },
                canonical_name: parsed.fn_name.clone(),
                depth: parsed.depth,
                ssa_blake3: parsed.canonical_ssa_blake3.clone(),
                stmt_blake3: blake3::hash(format!("test-stmt-{mod_name}").as_bytes())
                    .to_hex()
                    .to_string(),
                semantics_blake3: semantics_blake3.clone(),
                raw_text_blake3: raw_text_blake3.clone(),
                lean_contract_ident: format!(
                    "{}.{}",
                    canon_ids.lean_module(),
                    canon_ids.lean_linked_callee_fn()
                ),
                lean_theorem: format!(
                    "{}.{}_linked_binary_sound",
                    canon_ids.lean_module(),
                    canon_ids.lean_module()
                ),
                canonical_ssa_source: src.to_string(),
                text_bytes: shared_bytes.clone(),
                text_hex: bytes_to_hex(&shared_bytes),
                text_blake3: text_blake3.clone(),
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: shared_bytes.len() as u64,
                }],
                arity: parsed.params.len(),
                static_stack_bytes: 8 + parsed.prog.frame_bytes + 8,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
                isa_required: IsaRequirement::BaselineX86_64,
                independent_kernel_verified: true,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
                export_blake3: Some(blake3::hash(b"test-linked-export").to_hex().to_string()),
            };
            let binding = publish_verified_callee_olean_and_binding_atomic(
                &store_olean_dir,
                &canon_ids,
                &rec,
                &verified_olean,
                &semantics_blake3,
            )
            .expect("atomic publish olean + binding");
            rec.precond_summary = format!(
                "EntryExtentPre(depth={};binding={})",
                parsed.depth, binding.binding_blake3
            );
            rec
        };

        let rec_a = mk_and_publish(&parsed_a, src_a, &mod_a, b"OLEAN_BYTES_FOR_CONTRACT_A");
        reg.register_record(rec_a.clone()).expect("register A");
        let pin_a = reg
            .commit_atomic_cas(&store_path, &CalleeStorePriorPin::Absent)
            .expect("save store A");

        let rec_b = mk_and_publish(&parsed_b, src_b, &mod_b, b"OLEAN_BYTES_FOR_CONTRACT_B");
        reg.register_record(rec_b.clone()).expect("register B");
        let pin_a_hex = Blake3Hex::parse(&pin_a).expect("valid pin_a hex");
        reg.commit_atomic_cas(&store_path, &CalleeStorePriorPin::Exact(pin_a_hex))
            .expect("save store A+B");

        // Reload from disk and verify BOTH contracts coexist and BOTH pass full binding verification!
        let reloaded = CalleeRegistry::with_builtin_and_store(Some(&store_path))
            .expect("reload store with both contracts");
        let loaded_a = reloaded
            .resolve_by_hash(&parsed_a.canonical_ssa_blake3, parsed_a.params.len())
            .expect("resolve contract A by ssa_blake3");
        let loaded_b = reloaded
            .resolve_by_hash(&parsed_b.canonical_ssa_blake3, parsed_b.params.len())
            .expect("resolve contract B by ssa_blake3");

        let (_, admitted_a) = verify_and_read_certified_callee_olean_binding_with_trust(
            loaded_a,
            &semantics_blake3,
            &LeanTrustOptions::default(),
        )
        .expect("contract A remains valid after publishing contract B");
        let (_, admitted_b) = verify_and_read_certified_callee_olean_binding_with_trust(
            loaded_b,
            &semantics_blake3,
            &LeanTrustOptions::default(),
        )
        .expect("contract B is valid alongside contract A");

        assert_eq!(admitted_a.lean_module, mod_a);
        assert_eq!(admitted_b.lean_module, mod_b);
        assert_eq!(admitted_a.olean_bytes(), b"OLEAN_BYTES_FOR_CONTRACT_A");
        assert_eq!(admitted_b.olean_bytes(), b"OLEAN_BYTES_FOR_CONTRACT_B");
    }

    #[test]
    fn r12_scalar_callee_store_pin_and_locked_destination_cas_parity() {
        let sandbox = LinkedSandbox::create("r12_scalar_store_parity").expect("sandbox");
        let store_dir = sandbox.cwd.join("store");
        let store_path = store_dir.join("callee-store.json");
        let proof_dir = sandbox.cwd.join("proofs");
        fs::create_dir_all(&proof_dir).expect("mkdir proofs");
        for &m in CALL_LINK_LEAN_MODULES {
            fs::write(proof_dir.join(format!("{m}.lean")), format!("-- {m}\n"))
                .expect("write lean src");
        }
        let (semantics_blake3, _) =
            read_and_hash_call_link_semantics_snapshot(&proof_dir).expect("sem hash");

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src_a = r#"
@pre readable_slice 0 1 64
fn callee_a(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  ret %h
}
"#;
        let src_b = r#"
@pre readable_slice 0 1 128
fn callee_b(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %x = i64.xor %h, 7
  ret %x
}
"#;
        let parsed_a = parse_nssa_call_fn(src_a, &reg).expect("parse A");
        let parsed_b = parse_nssa_call_fn(src_b, &reg).expect("parse B");
        let bytes_a = vec![0x90u8; 64];
        let bytes_b = vec![0x90u8; 80];

        let mk_rec = |parsed: &ParsedScalarCallFn, src: &str, bytes: &[u8], olean_payload: &[u8]| {
            let raw_text_blake3 = blake3::hash(bytes).to_hex().to_string();
            let text_blake3 = hash_pcc_text_bytes(bytes);
            let mod_name = compute_linked_module_name(
                parsed,
                parsed.params.len(),
                8 + parsed.prog.frame_bytes + 8,
                CalleeMemoryEffect::ReadOnly,
                IsaRequirement::BaselineX86_64,
                &text_blake3,
                &semantics_blake3,
            )
            .expect("mod_name");
            let private_olean = sandbox.out_olean.join(format!("{mod_name}.olean"));
            fs::write(&private_olean, olean_payload).expect("write private olean");
            let verified_olean =
                VerifiedOleanBytes::from_private_sandbox_build(&private_olean).expect("verified");
            let canon_ids =
                CanonicalCalleeIdentifiers::from_validated_module(&mod_name).expect("canon ids");
            let rec = CalleeRecord {
                origin: CalleeOrigin::CertifiedCaller {
                    depth: parsed.depth,
                    lean_module: canon_ids.lean_module().to_string(),
                    lean_linked_callee_fn: canon_ids.lean_linked_callee_fn().to_string(),
                    lean_frame_theorem: canon_ids.lean_frame_theorem().to_string(),
                    lean_resource_theorem: Some(canon_ids.lean_resource_theorem().to_string()),
                    olean_dir: None,
                    olean_blake3: Some(verified_olean.blake3().to_string()),
                    parsed_fn: Box::new(parsed.clone()),
                },
                canonical_name: parsed.fn_name.clone(),
                depth: parsed.depth,
                ssa_blake3: parsed.canonical_ssa_blake3.clone(),
                stmt_blake3: blake3::hash(format!("test-stmt-r12-{mod_name}").as_bytes())
                    .to_hex()
                    .to_string(),
                semantics_blake3: semantics_blake3.clone(),
                raw_text_blake3,
                lean_contract_ident: format!(
                    "{}.{}",
                    canon_ids.lean_module(),
                    canon_ids.lean_linked_callee_fn()
                ),
                lean_theorem: format!(
                    "{}.{}_linked_binary_sound",
                    canon_ids.lean_module(),
                    canon_ids.lean_module()
                ),
                canonical_ssa_source: src.to_string(),
                text_bytes: bytes.to_vec(),
                text_hex: bytes_to_hex(bytes),
                text_blake3,
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: bytes.len() as u64,
                }],
                arity: parsed.params.len(),
                static_stack_bytes: 8 + parsed.prog.frame_bytes + 8,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
                isa_required: IsaRequirement::BaselineX86_64,
                independent_kernel_verified: true,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
                export_blake3: Some(blake3::hash(b"test-linked-export").to_hex().to_string()),
            };
            (canon_ids, verified_olean, rec)
        };

        let (canon_a, olean_a, rec_a) = mk_rec(&parsed_a, src_a, &bytes_a, b"OLEAN_SCALAR_A");
        let (canon_b, olean_b, rec_b) = mk_rec(&parsed_b, src_b, &bytes_b, b"OLEAN_SCALAR_B");

        // Publish A into absent destination store -> yields `pin_a`.
        let (_pub_a, pin_a) = publish_verified_linked_callee_to_store(
            &store_path,
            &canon_a,
            &olean_a,
            rec_a,
            &semantics_blake3,
            &CalleeStorePriorPin::Absent,
        )
        .expect("publish A into absent store");

        // (a) Unpinned `--callee-store` is rejected PRE-ELABORATION with
        //     `E_PCC_CALLEE_STORE_PIN_REQUIRED` (even before touching Lean/ELF!).
        let fake_trust = LeanTrustOptions {
            allow_unpinned_semantics: true,
            ..LeanTrustOptions::default()
        };
        let unpinned_args = VerifyLinkedPccArgs {
            ssa_path: sandbox.cwd.join("nonexistent.nssa"),
            elf_path: sandbox.cwd.join("nonexistent.so"),
            witness_path: sandbox.cwd.join("nonexistent.witness.json"),
            elf_symbol: None,
            proof_dir: proof_dir.clone(),
            lean_bin: PathBuf::from("/nonexistent/lean"),
            olean_dir: None,
            callee_store: Some(store_path.clone()),
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            allow_unpinned_callee_store: false,
            register_store: None,
            expected_dest_store_blake3: None,
            independent_kernel: false,
            timeout_ms: 5_000,
            trust: fake_trust,
        };
        let err_unpinned = run_verify_linked_pcc(&unpinned_args)
            .expect_err("unpinned --callee-store MUST fail pre-elaboration");
        assert_eq!(err_unpinned.code, "E_PCC_CALLEE_STORE_PIN_REQUIRED");

        // Diagnostic `--allow-unpinned-callee-store` downgrades `trust_model` to "unpinned-dev",
        // suppresses `authenticated_base_olean_pins`, and is forbidden on `--register-store`.
        let strict = LeanTrustOptions::default();
        assert_eq!(
            compute_linked_trust_model_with_pins(
                true,
                true,
                true,
                false,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        let dummy_pins = BTreeMap::from([("X86_64CallLinkSem".to_string(), "aa".repeat(32))]);
        assert!(
            compute_linked_authenticated_base_olean_pins(
                &dummy_pins,
                true,
                true,
                false,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none()
        );
        let err_reg_diag =
            validate_register_store_gate(Some(&store_path), true, true, None, &strict)
                .expect_err("--register-store MUST forbid --allow-unpinned-callee-store");
        assert_eq!(err_reg_diag.code, "E_PCC_REGISTER_REQUIRES_PINNED_TRUST");

        // (b) Registering B into nonempty destination containing A without
        //     `--expected-dest-store-blake3` fails with `E_PCC_DEST_STORE_PIN_REQUIRED`.
        let err_dest_req = resolve_linked_dest_store_prior_pin(Some(&pin_a), None, None)
            .expect_err("unpinned nonempty destination MUST fail");
        assert_eq!(err_dest_req.code, "E_PCC_DEST_STORE_PIN_REQUIRED");

        // (c) Registering B with exact prior pin loads destination under lock, merges B,
        //     and preserves BOTH A and B!
        let expected_dest_pin =
            parse_expected_dest_store_pin(&pin_a).expect("parse exact dest pin");
        let prior_pin_b =
            resolve_linked_dest_store_prior_pin(Some(&pin_a), Some(&expected_dest_pin), None)
                .expect("resolve exact prior pin");
        let (_pub_b, pin_ab) = publish_verified_linked_callee_to_store(
            &store_path,
            &canon_b,
            &olean_b,
            rec_b.clone(),
            &semantics_blake3,
            &prior_pin_b,
        )
        .expect("publish B with exact prior pin");
        assert_ne!(pin_a, pin_ab);

        let (reloaded, reloaded_b3) =
            CalleeRegistry::with_builtin_and_store_with_blake3(Some(&store_path))
                .expect("reload store A+B");
        assert_eq!(reloaded_b3.as_deref(), Some(pin_ab.as_str()));
        assert!(
            reloaded
                .resolve_by_hash(&parsed_a.canonical_ssa_blake3, parsed_a.params.len())
                .is_ok(),
            "existing callee A MUST be preserved when registering B"
        );
        assert!(
            reloaded
                .resolve_by_hash(&parsed_b.canonical_ssa_blake3, parsed_b.params.len())
                .is_ok(),
            "newly registered callee B MUST be present"
        );

        // (d) Same-path destination disappearance fails closed with `E_PCC_DEST_STORE_PIN_MISMATCH`
        //     both at preflight (same-path callee pin vs absent dest) AND under lock!
        let err_preflight_missing =
            resolve_linked_dest_store_prior_pin(None, None, Some(&pin_ab))
                .expect_err("absent dest with same-path callee pin MUST NOT weaken to Absent");
        assert_eq!(err_preflight_missing.code, "E_PCC_DEST_STORE_PIN_MISMATCH");

        let retained_pin =
            resolve_linked_dest_store_prior_pin(Some(&pin_ab), None, Some(&pin_ab))
                .expect("resolve retained exact same-path pin");
        fs::remove_file(&store_path).expect("simulate destination disappearance");
        let err_disappeared = publish_verified_linked_callee_to_store(
            &store_path,
            &canon_b,
            &olean_b,
            rec_b,
            &semantics_blake3,
            &retained_pin,
        )
        .expect_err("disappeared destination index under retained exact pin MUST fail closed");
        assert_eq!(err_disappeared.code, "E_PCC_DEST_STORE_PIN_MISMATCH");
    }

    #[test]
    fn r13_p1_scalar_renamed_equivalent_dep_closure_and_diag_opt_in() {
        let base_reg = CalleeRegistry::with_builtin_proved_kernels();
        let semantics_blake3 = PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string();
        let dir = std::env::temp_dir().join(format!(
            "noble-r13-linked-pub-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        let store_a_path = dir.join("store-a").join("callee-store.json");
        let store_b_path = dir.join("store-b").join("callee-store.json");

        // 1. R13 #2: Publish child `child_orig`, then attempt to publish alpha-renamed equivalent
        //    `child_alias` (different candidate `lean_module`) into the SAME destination store.
        //    Publisher MUST return the exact already-committed record (`child_orig`'s module),
        //    skip redundant candidate `.olean` creation, and keep the index digest unchanged!
        let src_child = "fn child_orig(%x: i64) -> i64 {\n  %y = i64.add %x, 7\n  ret %y\n}\n";
        let src_child_alias =
            "fn child_alias(%z: i64) -> i64 {\n  %w = i64.add %z, 7\n  ret %w\n}\n";
        let parsed_child = parse_nssa_call_fn(src_child, &base_reg).expect("parse child");
        let parsed_alias = parse_nssa_call_fn(src_child_alias, &base_reg).expect("parse alias");
        assert_eq!(
            parsed_child.canonical_ssa_blake3,
            parsed_alias.canonical_ssa_blake3
        );

        let mk_olean = |bytes: &[u8]| {
            let b3 = blake3::hash(bytes).to_hex().to_string();
            VerifiedOleanBytes::from_authenticated_bytes(
                bytes.to_vec(),
                &b3,
                "E_PCC_CALLEE_BINDING_MISMATCH",
                "test olean",
            )
            .expect("authenticated test olean")
        };
        let text_child = vec![0x48u8, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x07, 0xc3];
        let olean_orig = mk_olean(b"OLEAN_CHILD_ORIG");
        let olean_alias = mk_olean(b"OLEAN_CHILD_ALIAS");
        let canon_orig = CanonicalCalleeIdentifiers::from_validated_module(
            "NoblePccLinked_aaaaaaaaaaaaaaaa",
        )
        .expect("canon orig");
        let canon_alias = CanonicalCalleeIdentifiers::from_validated_module(
            "NoblePccLinked_bbbbbbbbbbbbbbbb",
        )
        .expect("canon alias");

        let mk_rec = |parsed: &ParsedScalarCallFn,
                      src: &str,
                      bytes: &[u8],
                      canon: &CanonicalCalleeIdentifiers,
                      olean: &VerifiedOleanBytes| CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: canon.lean_module().to_string(),
                lean_linked_callee_fn: canon.lean_linked_callee_fn().to_string(),
                lean_frame_theorem: canon.lean_frame_theorem().to_string(),
                lean_resource_theorem: Some(canon.lean_resource_theorem().to_string()),
                olean_dir: None,
                olean_blake3: Some(olean.blake3().to_string()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(
                format!("test-stmt-dedup-{}", parsed.canonical_ssa_blake3).as_bytes(),
            )
            .to_hex()
            .to_string(),
            semantics_blake3: semantics_blake3.clone(),
            raw_text_blake3: blake3::hash(bytes).to_hex().to_string(),
            lean_contract_ident: format!("{}.{}", canon.lean_module(), canon.lean_linked_callee_fn()),
            lean_theorem: format!("{}.{}_linked_binary_sound", canon.lean_module(), canon.lean_module()),
            canonical_ssa_source: src.to_string(),
            text_bytes: bytes.to_vec(),
            text_hex: bytes_to_hex(bytes),
            text_blake3: hash_pcc_text_bytes(bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes.len() as u64,
            }],
            arity: parsed.params.len(),
            static_stack_bytes: 0,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-linked-export").to_hex().to_string()),
        };

        let rec_orig = mk_rec(&parsed_child, src_child, &text_child, &canon_orig, &olean_orig);
        let (pub_orig, pin_a1) = publish_verified_linked_callee_to_store(
            &store_a_path,
            &canon_orig,
            &olean_orig,
            rec_orig,
            &semantics_blake3,
            &CalleeStorePriorPin::Absent,
        )
        .expect("publish child_orig to store A");

        let rec_alias = mk_rec(
            &parsed_alias,
            src_child_alias,
            &text_child,
            &canon_alias,
            &olean_alias,
        );
        let exact_pin_a1 = CalleeStorePriorPin::Exact(Blake3Hex::parse(&pin_a1).expect("hex"));
        let (pub_alias, pin_a2) = publish_verified_linked_callee_to_store(
            &store_a_path,
            &canon_alias,
            &olean_alias,
            rec_alias,
            &semantics_blake3,
            &exact_pin_a1,
        )
        .expect("re-publishing semantically equivalent renamed child MUST succeed idempotently");
        assert_eq!(pin_a2, pin_a1, "index digest MUST remain unchanged");
        assert_eq!(pub_alias.canonical_name, "child_orig");
        match &pub_alias.origin {
            CalleeOrigin::CertifiedCaller { lean_module, .. } => {
                assert_eq!(
                    lean_module,
                    canon_orig.lean_module(),
                    "MUST report exact already-committed lean_module, NEVER candidate module!"
                );
            }
            _ => panic!("expected CertifiedCaller"),
        }
        let orphan_alias_olean = dir
            .join("store-a")
            .join("oleans")
            .join(format!("{}.olean", canon_alias.lean_module()));
        assert!(
            !orphan_alias_olean.exists(),
            "redundant candidate .olean MUST NOT be published on AlreadyPresent"
        );

        // 2. R13 #3: Registering a parent referencing certified child from store A into empty
        //    destination store B without its child MUST fail closed with
        //    `E_PCC_DEST_STORE_MISSING_DEPENDENCY` and write ZERO files!
        let (reg_a, _) = CalleeRegistry::with_builtin_and_store_with_blake3(Some(&store_a_path))
            .expect("load store A");
        let src_parent = format!(
            "fn parent_caller(%x: i64) -> i64 {{\n  %r = call @child_orig#{}(%x)\n  ret %r\n}}\n",
            parsed_child.canonical_ssa_blake3
        );
        let parsed_parent = parse_nssa_call_fn(&src_parent, &reg_a).expect("parse parent");
        assert_eq!(parsed_parent.depth, 2);
        let text_parent = vec![0x90u8, 0x48, 0x89, 0xf8, 0xc3];
        let olean_parent = mk_olean(b"OLEAN_PARENT");
        let canon_parent = CanonicalCalleeIdentifiers::from_validated_module(
            "NoblePccLinked_cccccccccccccccc",
        )
        .expect("canon parent");
        let rec_parent = mk_rec(
            &parsed_parent,
            &src_parent,
            &text_parent,
            &canon_parent,
            &olean_parent,
        );

        let err_missing_dep = publish_verified_linked_callee_to_store(
            &store_b_path,
            &canon_parent,
            &olean_parent,
            rec_parent.clone(),
            &semantics_blake3,
            &CalleeStorePriorPin::Absent,
        )
        .expect_err("parent into empty dest store B without child MUST fail closed");
        assert_eq!(
            err_missing_dep.code, "E_PCC_DEST_STORE_MISSING_DEPENDENCY",
            "expected E_PCC_DEST_STORE_MISSING_DEPENDENCY, got {err_missing_dep:?}"
        );
        assert!(
            !store_b_path.exists(),
            "destination store B index MUST NOT be created on missing dependency"
        );

        // Once child IS in store B, publishing parent with exact prior pin succeeds!
        let (_, pin_b1) = publish_verified_linked_callee_to_store(
            &store_b_path,
            &canon_orig,
            &olean_orig,
            pub_orig,
            &semantics_blake3,
            &CalleeStorePriorPin::Absent,
        )
        .expect("publish child to store B");
        let exact_pin_b1 = CalleeStorePriorPin::Exact(Blake3Hex::parse(&pin_b1).expect("hex"));
        let (pub_parent, pin_b2) = publish_verified_linked_callee_to_store(
            &store_b_path,
            &canon_parent,
            &olean_parent,
            rec_parent,
            &semantics_blake3,
            &exact_pin_b1,
        )
        .expect("publish parent into store B after child MUST succeed");
        assert_ne!(pin_b2, pin_b1);
        assert_eq!(pub_parent.canonical_name, "parent_caller");

        // 3. R12 #1 diagnostic opt-in consistency: `--allow-unpinned-callee-store` sets
        //    `callee_store_pinned = false`, unconditionally forcing `trust_model = "unpinned-dev"`
        //    and `authenticated_base_olean_pins = None` even when no external store is used!
        let strict = LeanTrustOptions::default();
        let mut pins = BTreeMap::new();
        pins.insert("X86_64CallLinkSem".to_string(), "11".repeat(32));
        let callee_store_pinned_when_diag = false; // `!args.allow_unpinned_callee_store && ...`
        assert_eq!(
            compute_linked_trust_model_with_pins(
                true,
                true,
                true,
                callee_store_pinned_when_diag,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert!(
            compute_linked_authenticated_base_olean_pins(
                &pins,
                true,
                true,
                callee_store_pinned_when_diag,
                &strict,
                PINNED_LEAN_435_BINARY_SHA256
            )
            .is_none()
        );

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r14_verify_linked_pcc_rejects_et_rel_for_loader_view() {
        let dir = std::env::temp_dir().join(format!(
            "noble_r14_linked_et_rel_{}_{}",
            std::process::id(),
            LINKED_TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        let ssa_src = "fn et_rel_caller(%x: i64) -> i64 {\n  ret %x\n}\n";
        let ssa_path = dir.join("caller.nssa");
        fs::write(&ssa_path, ssa_src).expect("write ssa");

        let et_rel_bytes = crate::pcc_elf::build_synthetic_elf64_obj_for_test(
            "et_rel_caller",
            &[0x48, 0x89, 0xF8, 0xC3],
        );
        let elf_path = dir.join("reloc.o");
        fs::write(&elf_path, &et_rel_bytes).expect("write ET_REL");

        let witness = LinkedCallWitness {
            schema: LINKED_CALL_WITNESS_SCHEMA.to_string(),
            fn_name: "et_rel_caller".to_string(),
            caller_len: 4,
            linked_text_len: 4,
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            callees: vec![],
        };
        let witness_path = dir.join("witness.json");
        fs::write(&witness_path, serde_json::to_vec(&witness).unwrap()).expect("write witness");

        let args = VerifyLinkedPccArgs {
            ssa_path,
            elf_path,
            witness_path,
            elf_symbol: Some("et_rel_caller".to_string()),
            proof_dir: PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../verification/gpu-lower/proofs"),
            lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
            olean_dir: None,
            callee_store: None,
            expected_callee_store_blake3: None,
            require_pinned_store: false,
            allow_unpinned_callee_store: false,
            register_store: None,
            expected_dest_store_blake3: None,
            independent_kernel: false,
            timeout_ms: 10_000,
            trust: LeanTrustOptions::default(),
        };
        let err = run_verify_linked_pcc(&args)
            .expect_err("verify-linked-pcc MUST reject ET_REL for loader-view extraction");
        assert_eq!(err.code, "E_PCC_ELF_ET_REL_FORBIDDEN_FOR_LOADER_VIEW");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn r19_p1_2_linked_transitive_isa_set_union_preserves_orthogonal_features() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let k1 = reg.find_by_name("k1_avx2_lut").expect("k1_avx2_lut");
        let resp = reg
            .find_by_name("resp_index_lf_avx512")
            .expect("resp_index_lf_avx512");
        let ssa_src = format!(
            r#"
@pre readable_slice 0 2 1024
@pre writable_const 1 64
fn orth_isa_caller(buf.u8 %in, buf.u8 %out, %n: i64, %max: i64) -> i64 {{
  %a = call @k1_avx2_lut#{}(%in, %out, %n)
  %b = call @resp_index_lf_avx512#{}(%in, %out, %n, %max)
  %c = i64.add %a, %b
  ret %c
}}
"#,
            k1.ssa_blake3, resp.ssa_blake3
        );
        let parsed = parse_nssa_call_fn(&ssa_src, &reg).expect("parse orth_isa_caller");
        let transitive = compute_linked_transitive_isa_required(&parsed);
        assert_eq!(
            transitive,
            vec![
                "avx2".to_string(),
                "avx512bw".to_string(),
                "avx512f".to_string(),
                "bmi1".to_string(),
                "bmi2".to_string(),
                "popcnt".to_string(),
                "xcr0_opmask".to_string(),
                "xcr0_ymm".to_string(),
                "xcr0_zmm".to_string(),
            ],
            "transitive ISA set union MUST preserve all orthogonal features plus OS XCR0 state (avx2, popcnt, bmi1, bmi2, avx512bw, avx512f, xcr0_ymm, xcr0_zmm, xcr0_opmask)"
        );
    }

    #[test]
    fn r23_p1_1_collect_verified_linked_call_sites_preserves_multi_site_source_order() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg.find_by_name("fnv1a_hash_u8").expect("fnv1a_hash_u8");
        let beq = reg
            .find_by_name("bytes_eq_avx512")
            .expect("bytes_eq_avx512");
        let ssa_src = format!(
            r#"
@pre readable_slice 0 2 1024
@pre readable_slice 1 2 1024
fn two_hash_one_eq(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {{
  %h1 = call @fnv1a_hash_u8#{}(%a, %n)
  %eq = call @bytes_eq_avx512#{}(%a, %b, %n)
  %h2 = call @fnv1a_hash_u8#{}(%b, %n)
  %sum = i64.add %h1, %h2
  %out = i64.add %sum, %eq
  ret %out
}}
"#,
            fnv.ssa_blake3, beq.ssa_blake3, fnv.ssa_blake3
        );
        let parsed = parse_nssa_call_fn(&ssa_src, &reg).expect("parse two_hash_one_eq");
        assert_eq!(parsed.callees.len(), 2, "two distinct callees");
        let verified_callees: Vec<VerifiedLinkedCalleeInfo> = parsed
            .callees
            .iter()
            .enumerate()
            .map(|(idx, c)| VerifiedLinkedCalleeInfo {
                callee_idx: idx,
                name: c.canonical_name.clone(),
                depth: c.depth,
                ssa_blake3: c.ssa_blake3.clone(),
                raw_text_blake3: c.raw_text_blake3.clone(),
                text_blake3: c.text_blake3.clone(),
                target_offset: 64 + idx * 256,
                byte_len: c.text_bytes.len(),
                arity: c.arity,
                static_stack_bytes: c.static_stack_bytes,
                contract_blake3: c.contract_blake3.clone(),
                selected_impl_ssa_blake3: None,
                selected_impl_text_blake3: None,
                isa_required: c.isa_required,
                contract_max_stack_bytes: c.contract_max_stack_bytes,
                body_subranges: c.body_subranges.clone(),
            })
            .collect();
        let sites = collect_verified_linked_call_sites(&parsed.prog.body, &verified_callees)
            .expect("collect call sites");
        assert_eq!(sites.len(), 3, "two calls to fnv1a + one call to bytes_eq -> 3 sites");
        assert_eq!(sites[0].site_id, "site_0");
        assert_eq!(sites[0].callee_index, 0);
        assert_eq!(sites[0].callee_fn, "fnv1a_hash_u8");
        assert_eq!(sites[0].callee_code_blake3, fnv.raw_text_blake3);
        assert_eq!(sites[0].callee_ssa_blake3, fnv.ssa_blake3);

        assert_eq!(sites[1].site_id, "site_1");
        assert_eq!(sites[1].callee_index, 1);
        assert_eq!(sites[1].callee_fn, "bytes_eq_avx512");
        assert_eq!(sites[1].callee_code_blake3, beq.raw_text_blake3);
        assert_eq!(sites[1].callee_ssa_blake3, beq.ssa_blake3);

        assert_eq!(sites[2].site_id, "site_2");
        assert_eq!(sites[2].callee_index, 0);
        assert_eq!(sites[2].callee_fn, "fnv1a_hash_u8");
        assert_eq!(sites[2].callee_code_blake3, fnv.raw_text_blake3);
        assert_eq!(sites[2].callee_ssa_blake3, fnv.ssa_blake3);
    }

    #[test]
    fn r28_p1_1_scalar_linked_registration_persists_propagates_and_binds_body_subranges() {
        // Real depth-2 -> depth-3 scalar linked geometry (`depth3_top`):
        // - Depth-1 builtin leaf `fnv1a_hash_u8`: 47 B -> [[0, 47)]
        // - Depth-2 caller `depth2_mid`: 661 B caller + 11 B 0xCC pad [661, 672) + 47 B leaf @ 672 = 719 B
        //   -> [[0, 661), [672, 719)] (708 B verified, 11 B padding excluded)
        // - Depth-3 caller `depth3_top`: 395 B caller + 5 B 0xCC pad [395, 400) + 719 B child @ 400 = 1,119 B
        //   -> [[0, 395), [400, 1061), [1072, 1119)] = 1,103 B verified (NOT 1,114 B!)
        let sandbox = LinkedSandbox::create("r28_p1_1_scalar_d3").expect("sandbox");
        let base_reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = base_reg.find_by_name("fnv1a_hash_u8").expect("fnv1a_hash_u8");
        assert_eq!(fnv.text_bytes.len(), 47);
        assert_eq!(
            fnv.body_subranges,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 47,
            }]
        );

        let sem_b3 = PINNED_CALL_LINK_SEMANTICS_BLAKE3;
        let strict = LeanTrustOptions::default();

        // Depth-2 `depth2_mid` calling builtin `fnv1a_hash_u8`.
        let d2_src = format!(
            r#"
@pre readable_slice 0 1 1024
fn depth2_mid(buf.u8 %buf, %n: i64) -> i64 {{
  %h = call @fnv1a_hash_u8#{}(%buf, %n)
  ret %h
}}
"#,
            fnv.ssa_blake3
        );
        let d2_parsed = parse_nssa_call_fn(&d2_src, &base_reg).expect("parse d2");
        let mut d2_bytes = vec![0xCCu8; 719];
        d2_bytes[..661].fill(0x42);
        d2_bytes[672..719].copy_from_slice(&fnv.text_bytes);
        let d2_stack = 8 + d2_parsed.prog.frame_bytes + 8 + fnv.static_stack_bytes;
        let d2_witness = LinkedCallWitness {
            schema: LINKED_CALL_WITNESS_SCHEMA.to_string(),
            fn_name: "depth2_mid".to_string(),
            caller_len: 661,
            linked_text_len: 719,
            frame_bytes: d2_parsed.prog.frame_bytes,
            static_stack_bound_bytes: d2_stack,
            callees: vec![noble_ssa::nssa_call_ir::LinkedCalleeWitness {
                callee_idx: 0,
                name: fnv.canonical_name.clone(),
                ssa_blake3: fnv.ssa_blake3.clone(),
                raw_text_blake3: fnv.raw_text_blake3.clone(),
                text_blake3: fnv.text_blake3.clone(),
                target_offset: 672,
                byte_len: 47,
                arity: fnv.arity,
                static_stack_bytes: fnv.static_stack_bytes,
                contract_blake3: None,
            }],
        };
        let (_d2_offs, d2_verified_callees, _d2_exp_stack) =
            validate_linked_witness_and_entry_pre(&d2_parsed, &d2_witness, d2_bytes.len())
                .expect("validate d2 witness");
        assert_eq!(
            d2_verified_callees[0].body_subranges,
            vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: 47,
            }]
        );
        let d2_subranges = compute_linked_body_subranges(661, 719, &d2_verified_callees)
            .expect("compute d2 body_subranges");
        assert_eq!(
            d2_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 661,
                },
                CodeBodySubrange {
                    start_offset: 672,
                    end_offset: 719,
                },
            ]
        );

        let d2_raw = blake3::hash(&d2_bytes).to_hex().to_string();
        let d2_dom = hash_pcc_text_bytes(&d2_bytes);
        let d2_mod = compute_linked_module_name(
            &d2_parsed,
            d2_parsed.params.len(),
            d2_stack,
            CalleeMemoryEffect::ReadOnly,
            IsaRequirement::BaselineX86_64,
            &d2_dom,
            sem_b3,
        )
        .expect("d2 mod name");
        let d2_canon =
            CanonicalCalleeIdentifiers::from_validated_module(&d2_mod).expect("d2 canon ids");
        let d2_olean_path = sandbox.out_olean.join(format!("{d2_mod}.olean"));
        fs::write(&d2_olean_path, b"R28_SCALAR_D2_OLEAN").unwrap();
        let d2_olean = VerifiedOleanBytes::from_private_sandbox_build(&d2_olean_path).unwrap();
        let d2_rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: d2_parsed.depth,
                lean_module: d2_canon.lean_module().to_string(),
                lean_linked_callee_fn: d2_canon.lean_linked_callee_fn().to_string(),
                lean_frame_theorem: d2_canon.lean_frame_theorem().to_string(),
                lean_resource_theorem: Some(d2_canon.lean_resource_theorem().to_string()),
                olean_dir: None,
                olean_blake3: Some(d2_olean.blake3().to_string()),
                parsed_fn: Box::new(d2_parsed.clone()),
            },
            canonical_name: d2_parsed.fn_name.clone(),
            depth: d2_parsed.depth,
            ssa_blake3: d2_parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"test-stmt-r28-d2").to_hex().to_string(),
            semantics_blake3: sem_b3.to_string(),
            raw_text_blake3: d2_raw.clone(),
            lean_contract_ident: format!(
                "{}.{}",
                d2_canon.lean_module(),
                d2_canon.lean_linked_callee_fn()
            ),
            lean_theorem: format!(
                "{}.{}_linked_binary_sound",
                d2_canon.lean_module(),
                d2_canon.lean_module()
            ),
            canonical_ssa_source: d2_src,
            text_bytes: d2_bytes.clone(),
            text_hex: bytes_to_hex(&d2_bytes),
            text_blake3: d2_dom.clone(),
            body_subranges: d2_subranges.clone(),
            arity: d2_parsed.params.len(),
            static_stack_bytes: d2_stack,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", d2_parsed.depth),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-linked-export").to_hex().to_string()),
        };

        let store_path = sandbox.cwd.join("scalar_store_r28").join("callee-store.json");
        let (pub_d2, _pin1) = publish_verified_linked_callee_to_store(
            &store_path,
            &d2_canon,
            &d2_olean,
            d2_rec,
            sem_b3,
            &CalleeStorePriorPin::Absent,
        )
        .expect("publish depth-2 scalar callee");

        // Reload store from disk JSON and verify `body_subranges` persisted & sidecar verifies!
        let reloaded_reg =
            CalleeRegistry::with_builtin_and_store(Some(&store_path)).expect("reload scalar store");
        let reloaded_d2 = reloaded_reg
            .resolve_by_hash(&pub_d2.ssa_blake3, pub_d2.arity)
            .expect("resolve reloaded depth-2 callee");
        assert_eq!(reloaded_d2.body_subranges, d2_subranges);
        verify_and_read_certified_callee_olean_binding_with_trust(reloaded_d2, sem_b3, &strict)
            .expect("reloaded depth-2 scalar callee passes sidecar contract digest check");

        // Mutating `body_subranges` on persisted record MUST change contract digest AND fail sidecar binding!
        let digest_orig = compute_callee_contract_digest(reloaded_d2).expect("digest orig");
        let mut tampered_d2 = reloaded_d2.clone();
        tampered_d2.body_subranges = vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: 719,
        }];
        let digest_tampered =
            compute_callee_contract_digest(&tampered_d2).expect("digest tampered");
        assert_ne!(
            digest_orig, digest_tampered,
            "compute_callee_contract_digest MUST cryptographically bind body_subranges"
        );
        let err_tampered = verify_and_read_certified_callee_olean_binding_with_trust(
            &tampered_d2,
            sem_b3,
            &strict,
        )
        .expect_err("tampered body_subranges MUST fail sidecar binding check");
        assert_eq!(err_tampered.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");

        // Depth-3 `depth3_top` resolves depth-2 child from reloaded store and propagates `body_subranges`!
        let d3_src = format!(
            r#"
@pre readable_slice 0 1 1024
fn depth3_top(buf.u8 %buf, %n: i64) -> i64 {{
  %h = call @depth2_mid#{}(%buf, %n)
  ret %h
}}
"#,
            pub_d2.ssa_blake3
        );
        let d3_parsed = parse_nssa_call_fn(&d3_src, &reloaded_reg).expect("parse d3");
        let d3_stack = 8 + d3_parsed.prog.frame_bytes + 8 + pub_d2.static_stack_bytes;
        let d3_witness = LinkedCallWitness {
            schema: LINKED_CALL_WITNESS_SCHEMA.to_string(),
            fn_name: "depth3_top".to_string(),
            caller_len: 395,
            linked_text_len: 1119,
            frame_bytes: d3_parsed.prog.frame_bytes,
            static_stack_bound_bytes: d3_stack,
            callees: vec![noble_ssa::nssa_call_ir::LinkedCalleeWitness {
                callee_idx: 0,
                name: pub_d2.canonical_name.clone(),
                ssa_blake3: pub_d2.ssa_blake3.clone(),
                raw_text_blake3: d2_raw,
                text_blake3: d2_dom,
                target_offset: 400,
                byte_len: 719,
                arity: pub_d2.arity,
                static_stack_bytes: pub_d2.static_stack_bytes,
                contract_blake3: None,
            }],
        };
        let (_d3_offs, d3_verified_callees, _d3_exp_stack) =
            validate_linked_witness_and_entry_pre(&d3_parsed, &d3_witness, 1119)
                .expect("validate d3 witness");
        assert_eq!(d3_verified_callees[0].body_subranges, d2_subranges);
        let d3_subranges = compute_linked_body_subranges(395, 1119, &d3_verified_callees)
            .expect("compute d3 body_subranges");
        assert_eq!(
            d3_subranges,
            vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 395,
                },
                CodeBodySubrange {
                    start_offset: 400,
                    end_offset: 1061,
                },
                CodeBodySubrange {
                    start_offset: 1072,
                    end_offset: 1119,
                },
            ]
        );
        let total_verified: u64 = d3_subranges
            .iter()
            .map(|r| r.end_offset - r.start_offset)
            .sum();
        assert_eq!(total_verified, 1103);

        // Negative controls: empty/missing `body_subranges` MUST fail closed unconditionally!
        let mut empty_callees = d3_verified_callees.clone();
        empty_callees[0].body_subranges.clear();
        let err_comp = compute_linked_body_subranges(395, 1119, &empty_callees)
            .expect_err("compute_linked_body_subranges MUST reject empty body_subranges");
        assert_eq!(err_comp.code, "E_PCC_LINKED_MISSING_BODY_SUBRANGES");

        let mut d3_parsed_empty = d3_parsed.clone();
        d3_parsed_empty.callees[0].body_subranges.clear();
        let err_wit = validate_linked_witness_and_entry_pre(&d3_parsed_empty, &d3_witness, 1119)
            .expect_err("validate_linked_witness_and_entry_pre MUST reject empty body_subranges");
        assert_eq!(err_wit.code, "E_PCC_LINKED_MISSING_BODY_SUBRANGES");

        let mut empty_rec = reloaded_d2.clone();
        empty_rec.body_subranges.clear();
        let err_rec_int = CalleeRegistry::verify_record_integrity(&empty_rec)
            .expect_err("CalleeRecord with empty body_subranges MUST fail verify_record_integrity");
        assert_eq!(err_rec_int.code, "E_PCC_LINKED_MISSING_BODY_SUBRANGES");
        let err_rec_bind = verify_and_read_certified_callee_olean_binding_with_trust(
            &empty_rec,
            sem_b3,
            &strict,
        )
        .expect_err("CalleeRecord with empty body_subranges MUST fail sidecar binding check");
        assert_eq!(err_rec_bind.code, "E_PCC_LINKED_MISSING_BODY_SUBRANGES");

        let mut rec_val = serde_json::to_value(reloaded_d2).unwrap();
        rec_val
            .as_object_mut()
            .unwrap()
            .remove("body_subranges");
        assert!(
            serde_json::from_value::<CalleeRecord>(rec_val).is_err(),
            "CalleeRecord JSON omitting body_subranges MUST fail deserialization"
        );
    }

    #[test]
    fn r34_p2_5_linked_stmt_blake3_invariant_across_register_store_mode_and_digest_binds_export() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv = reg.find_by_name("fnv1a_hash_u8").expect("fnv1a_hash_u8");
        let src = format!(
            r#"
@pre readable_slice 0 1 1024
fn r34_p2_5_caller(buf.u8 %buf, %n: i64) -> i64 {{
  %h = call @fnv1a_hash_u8#{}(%buf, %n)
  ret %h
}}
"#,
            fnv.ssa_blake3
        );
        let parsed = parse_nssa_call_fn(&src, &reg).expect("parse caller");
        let caller_bytes = vec![0x90u8; 64];
        let mut linked_bytes = vec![0xCCu8; 128];
        linked_bytes[..64].copy_from_slice(&caller_bytes);
        linked_bytes[80..80 + fnv.text_bytes.len()].copy_from_slice(&fnv.text_bytes);
        let raw_b3 = blake3::hash(&linked_bytes).to_hex().to_string();
        let mod_name = "NoblePccLinked_0123456789abcdef";

        let (plain_lean, plain_stmt, plain_stack) = render_linked_pcc_lean_and_canonical_stmt(
            mod_name,
            &parsed,
            &[80],
            &caller_bytes,
            &linked_bytes,
            &raw_b3,
            false,
        )
        .expect("render plain linked lean");
        let (reg_lean, reg_stmt, reg_stack) = render_linked_pcc_lean_and_canonical_stmt(
            mod_name,
            &parsed,
            &[80],
            &caller_bytes,
            &linked_bytes,
            &raw_b3,
            true,
        )
        .expect("render register-store linked lean");

        assert_eq!(plain_stack, reg_stack);
        assert_ne!(
            plain_lean, reg_lean,
            "register-store Lean module appends lifted export declarations"
        );
        assert!(reg_lean.contains("_as_linked_callee"));
        assert!(!plain_lean.contains("_as_linked_callee"));
        assert_eq!(
            plain_stmt, reg_stmt,
            "R34 P2-5: stmt_blake3 with register_store: None MUST equal stmt_blake3 with register_store: Some(...)"
        );

        // Also assert `compute_callee_contract_digest` commits `export_blake3` (`R34 P1-B`).
        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.to_string(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: Some(format!("{mod_name}_lifted_resource_sound")),
                olean_dir: None,
                olean_blake3: None,
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: plain_stmt,
            semantics_blake3: PINNED_CALL_LINK_SEMANTICS_BLAKE3.to_string(),
            raw_text_blake3: raw_b3,
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{mod_name}_linked_binary_sound"),
            canonical_ssa_source: src,
            text_bytes: linked_bytes.clone(),
            text_hex: bytes_to_hex(&linked_bytes),
            text_blake3: hash_pcc_text_bytes(&linked_bytes),
            body_subranges: vec![
                CodeBodySubrange {
                    start_offset: 0,
                    end_offset: 64,
                },
                CodeBodySubrange {
                    start_offset: 80,
                    end_offset: 80 + fnv.text_bytes.len() as u64,
                },
            ],
            arity: parsed.params.len(),
            static_stack_bytes: plain_stack,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: "test".to_string(),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"export-x").to_hex().to_string()),
        };
        let d_x = compute_callee_contract_digest(&rec).expect("digest X");
        rec.export_blake3 = Some(blake3::hash(b"export-y").to_hex().to_string());
        let d_y = compute_callee_contract_digest(&rec).expect("digest Y");
        assert_ne!(
            d_x, d_y,
            "compute_callee_contract_digest MUST cryptographically bind export_blake3"
        );
    }

    #[test]
    fn linked_release_authority_cutover_downgrades_unpinned_and_binds_approved_closure() {
        use crate::release::custody::SourceSnapshot;

        let custom_lib = LeanTrustOptions {
            expected_libleanshared_sha256: Some("e".repeat(64)),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_linked_trust_model_with_pins(
                true,
                true,
                true,
                true,
                &custom_lib,
                PINNED_LEAN_435_BINARY_SHA256
            ),
            "unpinned-dev"
        );
        assert!(PinnedToolchain::verify(Path::new("/nonexistent/lean"), &custom_lib).is_err());

        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
        let sandbox = LinkedSandbox::create("release_cutover").expect("sandbox");
        let snap = SourceSnapshot::materialize_approved_closure(
            &sandbox.root.join("approved_linked_snap"),
            ApprovedSourceClosure::Linked,
            &proof_dir,
        )
        .expect("real proof_dir must satisfy compiled-in Linked source closure pin");
        assert_eq!(
            snap.source_closure_blake3_hex(),
            ApprovedSourceClosure::Linked.pinned_source_closure_blake3()
        );
        let pin = ReleaseBasePin::for_approved_closure(ApprovedSourceClosure::Linked)
            .expect("compiled-in Linked ReleaseBasePin must exist");
        assert_eq!(pin.module_olean_blake3s().len(), CALL_LINK_LEAN_MODULES.len());

        #[cfg(unix)]
        {
            let _ = fs::set_permissions(
                sandbox.root.join("approved_linked_snap"),
                fs::Permissions::from_mode(0o700),
            );
        }
    }
}
