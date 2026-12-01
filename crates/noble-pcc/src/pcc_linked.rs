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
    parse_nssa_call_fn, BuiltinCalleeKind, CalleeMemoryEffect, CalleeOrigin, CalleeRecord,
    CalleeRegistry, EntryExtentPre, LinkedCallWitness, ParsedScalarCallFn, ScalarCallProg,
    ScalarCallStmt, LINKED_CALL_WITNESS_SCHEMA,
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

/// Domain tag for hashing consumer-generated Lean statement text (`stmt_blake3`).
pub const PCC_LINKED_STMT_DOMAIN: &str = "noble-pcc-linked-stmt/v1";

/// Domain tag for hashing the `X86_64CallLinkSem` Lean source closure.
pub const PCC_LINKED_SEMANTICS_DOMAIN: &str = "noble-pcc-linked-semantics/v1";

/// Strict 8 MB stack size enforced for `nanoda_bin` (`AGENTS.md §5.1`).
pub const NANODA_STRICT_STACK_BYTES: u64 = 8_388_608;

/// Chunk size (in bytes) for Lean `List (List UInt8)` byte literals (ensures `O(N)` `nanoda_bin` 8 MB stack).
pub const LEAN_CODE_CHUNK_BYTES: usize = 32;

/// Default Lean timeout (ms) for linked-binary verification.
pub const DEFAULT_LINKED_LEAN_TIMEOUT_MS: u64 = 120_000;

/// Default `.olean` build timeout (ms) for building the `X86_64CallLinkSem` closure.
const LINKED_OLEAN_BUILD_TIMEOUT_MS: u64 = 300_000;

/// Strict topological order of Lean modules required by `X86_64CallLinkSem`.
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
        .map(|c| 8 + c.static_stack_bytes)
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
        if let CalleeOrigin::CertifiedCaller { lean_module, .. } = &c.origin {
            validate_carrier_fn_name(lean_module)?;
            extra_imports.insert(lean_module.clone());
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
                let (contract_fn, bytes_ident, exec_ident, sound_fn, frame_fn) = match kind {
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
                };
                out.push_str(&format!(
                    "  {{ targetOff := {target_off},\n    contract := {contract_fn} (fnHash := \"{}\"),\n    calleeBytes := {bytes_ident},\n    execFn := {exec_ident},\n    sound := {sound_fn} (fnHash := \"{}\") }}{comma}\n",
                    callee.raw_text_blake3, callee.raw_text_blake3
                ));
                frame_proofs.push(format!("{frame_fn} \"{}\"", callee.raw_text_blake3));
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
        .map(|c| 8 + c.static_stack_bytes)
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
    // Step 1: Load trusted callee store (4 built-in leaf kernels + any certified callers) &
    // independently parse the consumer-requested `.nssa` source.
    let mut registry = CalleeRegistry::with_builtin_and_store(args.callee_store.as_deref())
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    // Verify `.olean` cryptographic integrity for any imported certified callers BEFORE use!
    let mut callee_olean_dirs: Vec<PathBuf> = Vec::new();
    for rec in registry.all() {
        if let CalleeOrigin::CertifiedCaller {
            lean_module,
            olean_dir,
            olean_blake3,
            ..
        } = &rec.origin
        {
            if let (Some(dir), Some(expected_hash)) = (olean_dir, olean_blake3) {
                let p = Path::new(dir).join(format!("{lean_module}.olean"));
                let bytes = fs::read(&p).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_CALLEE_OLEAN_MISSING",
                        format!("missing certified callee olean {}: {e}", p.display()),
                    )
                })?;
                let actual = blake3::hash(&bytes).to_hex().to_string();
                if actual != *expected_hash {
                    return Err(PccElfError::new(
                        "E_PCC_CALLEE_OLEAN_TAMPERED",
                        format!(
                            "certified callee olean `{lean_module}.olean` BLAKE3 mismatch: expected {expected_hash}, got {actual}"
                        ),
                    ));
                }
                let dir_buf = PathBuf::from(dir);
                if !callee_olean_dirs.contains(&dir_buf) {
                    callee_olean_dirs.push(dir_buf);
                }
            }
        }
    }

    let ssa_source = fs::read_to_string(&args.ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SSA_IO",
            format!("failed reading {}: {e}", args.ssa_path.display()),
        )
    })?;
    let parsed = parse_nssa_call_fn(&ssa_source, &registry)
        .map_err(|e| PccElfError::new(e.code, e.message))?;

    // Step 2: Independently parse strictly data-only untrusted link witness.
    let witness_raw = fs::read_to_string(&args.witness_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_WITNESS_IO",
            format!("failed reading {}: {e}", args.witness_path.display()),
        )
    })?;
    let witness = parse_linked_witness_data_only(&witness_raw)?;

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

    // Step 4: Bind witness callee layout hints against consumer-resolved trusted BLAKE3 callees.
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
        });
    }

    // Slice caller prefix from the ACTUAL extracted ELF `PT_LOAD` bytes using witness `caller_len` hint.
    // Note: We do NOT pre-check byte contents in Rust — we hand the ACTUAL extracted ELF bytes
    // straight into Lean's `validateLinkedBinary_sound` so Lean 4.35 itself catches any tampered
    // caller byte, tampered `call rel32`, tampered callee byte, or shifted offset!
    if witness.caller_len == 0 || witness.caller_len > extracted.bytes.len() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_VERIFICATION_FAILED",
            format!(
                "witness caller_len ({}) out of bounds for extracted ELF PT_LOAD length ({})",
                witness.caller_len,
                extracted.bytes.len()
            ),
        ));
    }
    let caller_bytes = &extracted.bytes[..witness.caller_len];
    let linked_image_bytes = &extracted.bytes;
    let raw_linked_blake3 = blake3::hash(linked_image_bytes).to_hex().to_string();
    let linked_text_blake3 = hash_pcc_text_bytes(linked_image_bytes);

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
    let expected_stack = compute_expected_static_stack(&parsed.prog, &verified_callees);
    debug_assert_eq!(static_stack_bound_bytes, expected_stack);

    // Step 6: Verify SHA-256-pinned Lean 4.35 toolchain & compile `X86_64CallLinkSem` `.olean`s.
    let verified_tc = resolve_and_verify_lean_toolchain(&args.lean_bin, &args.trust)?;
    let semantics_blake3 = compute_call_link_semantics_blake3(&args.proof_dir)?;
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

        let rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.clone(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                olean_dir: Some(
                    fs::canonicalize(&store_olean_dir)
                        .unwrap_or(store_olean_dir)
                        .display()
                        .to_string(),
                ),
                olean_blake3: Some(olean_blake3),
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
        };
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
        trust_model: "consumer-owned-statement-binder + loader-view-PT_LOAD + pure-Lean-4.35 + nanoda-8MB"
            .to_string(),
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
}
