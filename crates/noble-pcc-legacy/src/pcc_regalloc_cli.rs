#![forbid(unsafe_code)]
//! Legacy Register-Allocated StoreWorld CLI & Diagnostic Runner extracted from
//! `noble-pcc::pcc_store_world_regalloc`.
//!
//! All pinned release-custody runs delegate exclusively to `crate::release::ReleaseChecker`.

use std::collections::{BTreeMap, BTreeSet};
#[cfg(test)]
use noble_ssa::nssa_call_ir::Blake3Hex;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa_with_exact_imports, parse_store_world_ssa_with_sw_store,
};
#[cfg(test)]
use noble_ssa::nssa_store_world_ir::{
    StoreWorldCalleeOrigin, StoreWorldCalleeRecord, StoreWorldCalleeStore, StoreWorldSsaProgram,
};
#[cfg(test)]
use noble_ssa::os_roles::{
    ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec,
    PermitProductionSpec,
};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::pcc_ssa::{hash_pcc_text_bytes, PccElfError};

use noble_pcc::pcc_elf::{
    apply_scrubbed_lean_env_with_paths, extract_elf_dynamic_symbol_text_loader_view_only,
    set_mode_checked, LeanTrustOptions, MAX_PCC_LINKED_TEXT_BYTES,
};
use crate::pcc_store_world::PINNED_STORE_WORLD_SEMANTICS_BLAKE3;
use crate::pcc_store_world_cli::read_and_hash_store_world_semantics_snapshot;
pub use crate::pcc_store_world_regalloc::*;

pub const REGALLOC_VERIFICATION_SCOPE_LEAF: &str = "component_elf_so_regalloc_leaf";
pub const REGALLOC_VERIFICATION_SCOPE_LINKED: &str = "component_elf_so_regalloc_linked";
/// Leaf receipts cover execution of the exact ELF bytes against the semantics of the *lowered*
/// `RegAllocProg`; they do not relate that program to the consumer-parsed `.nssa` source.
pub const REGALLOC_SEMANTIC_DEPTH_LOWERED_EXECUTION: &str = "lowered_program_execution";
/// Linked receipts cover source refinement (`LinkedPost` against `evalStoreWorldProg`), access
/// safety (`checkStoreWorldSafeWithCallees`) and an inhabited entry precondition
/// (`ra_entry_pre_nonvacuous`).
pub const REGALLOC_SEMANTIC_DEPTH_SOURCE_REFINEMENT: &str = "source_refinement";
pub const PCC_REGALLOC_SEMANTICS_DOMAIN: &str = "noble-pcc-regalloc-semantics/v1";
pub const PCC_REGALLOC_LINKED_SEMANTICS_DOMAIN: &str = "noble-pcc-regalloc-linked-semantics/v1";
pub const REGALLOC_NANODA_STACK_BYTES: u64 = 8_388_608;
pub const DEFAULT_REGALLOC_LEAN_TIMEOUT_MS: u64 = 180_000;
pub const MAX_REGALLOC_SUBPROCESS_OUTPUT_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_REGALLOC_LEANEXPORT_OUTPUT_BYTES: usize = 256 * 1024 * 1024;

/// Which register-allocation validator an untrusted alloc map was emitted for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegallocAllocMapKind {
    /// `noble-regalloc-map/v1`: optimized leaf lowering, validated by `X86_64RegAllocSem`.
    Leaf,
    /// `noble-regalloc-linked-map/v1`: canonical linked lowering, validated by
    /// `X86_64RegAllocLinkedSem`.
    Linked,
}

/// Read ONLY the `schema` tag of an untrusted alloc map (strict object, duplicate keys refused).
/// The tag selects which parser and validator run next; it is never itself trusted: the
/// selected path re-parses the whole map with `deny_unknown_fields` and re-checks the schema.
pub fn classify_regalloc_alloc_map_schema(raw_json: &str) -> Result<RegallocAllocMapKind, PccElfError> {
    let val = noble_ssa::nssa_call_ir::parse_strict_json_object(raw_json).map_err(|e| {
        PccElfError::new("E_PCC_REGALLOC_ALLOC_MAP_INVALID", format!("alloc-map JSON failed strict object/duplicate-key parsing: {e}"))
    })?;
    match val.get("schema").and_then(|v| v.as_str()) {
        Some(REGALLOC_ALLOC_MAP_SCHEMA) => Ok(RegallocAllocMapKind::Leaf),
        Some(REGALLOC_LINKED_ALLOC_MAP_SCHEMA) => Ok(RegallocAllocMapKind::Linked),
        Some(other) => Err(PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!("alloc-map schema `{other}` is neither `{REGALLOC_ALLOC_MAP_SCHEMA}` nor `{REGALLOC_LINKED_ALLOC_MAP_SCHEMA}`"),
        )),
        None => Err(PccElfError::new("E_PCC_REGALLOC_ALLOC_MAP_INVALID", "alloc-map JSON has no string `schema` field")),
    }
}

pub fn parse_regalloc_alloc_map_data_only(raw_json: &str) -> Result<RegallocAllocMapInput, PccElfError> {
    let val = noble_ssa::nssa_call_ir::parse_strict_json_object(raw_json).map_err(|e| {
        PccElfError::new("E_PCC_REGALLOC_ALLOC_MAP_INVALID", format!("alloc-map JSON failed strict object/duplicate-key parsing: {e}"))
    })?;
    serde_json::from_value::<RegallocAllocMapInput>(val).map_err(|e| {
        PccElfError::new("E_PCC_REGALLOC_ALLOC_MAP_INVALID", format!("alloc-map JSON failed strict schema decoding: {e}"))
    })
}

pub fn parse_regalloc_linked_alloc_map_data_only(raw_json: &str) -> Result<RegallocLinkedAllocMapInput, PccElfError> {
    let val = noble_ssa::nssa_call_ir::parse_strict_json_object(raw_json).map_err(|e| {
        PccElfError::new("E_PCC_REGALLOC_ALLOC_MAP_INVALID", format!("linked alloc-map JSON failed strict object/duplicate-key parsing: {e}"))
    })?;
    serde_json::from_value::<RegallocLinkedAllocMapInput>(val).map_err(|e| {
        PccElfError::new("E_PCC_REGALLOC_ALLOC_MAP_INVALID", format!("linked alloc-map JSON failed strict schema decoding: {e}"))
    })
}

pub fn read_and_hash_regalloc_semantics(proof_dir: &Path) -> Result<(String, Vec<u8>), PccElfError> {
    let path = proof_dir.join("X86_64RegAllocSem.lean");
    let bytes = fs::read(&path).map_err(|e| {
        PccElfError::new("E_PCC_PROOF_LIB_MISSING", format!("failed reading {}: {e}", path.display()))
    })?;
    let mut buf = Vec::with_capacity(bytes.len() + 32);
    buf.extend_from_slice(b"X86_64RegAllocSem");
    buf.push(0);
    buf.extend_from_slice(&bytes);
    buf.push(0);
    Ok((blake3_domain(PCC_REGALLOC_SEMANTICS_DOMAIN, &buf), bytes))
}

pub fn read_and_hash_regalloc_linked_semantics(proof_dir: &Path) -> Result<(String, BTreeMap<String, Vec<u8>>), PccElfError> {
    let mut buf = Vec::new();
    let mut snapshot = BTreeMap::new();
    for &mod_name in REGALLOC_LINKED_LEAN_MODULES {
        let path = proof_dir.join(format!("{mod_name}.lean"));
        let bytes = fs::read(&path).map_err(|e| {
            PccElfError::new("E_PCC_PROOF_LIB_MISSING", format!("failed reading {}: {e}", path.display()))
        })?;
        buf.extend_from_slice(mod_name.as_bytes());
        buf.push(0);
        buf.extend_from_slice(&bytes);
        buf.push(0);
        snapshot.insert(mod_name.to_string(), bytes);
    }
    Ok((blake3_domain(PCC_REGALLOC_LINKED_SEMANTICS_DOMAIN, &buf), snapshot))
}
use crate::release::check::{
    classify_trust_model, DevDiagnostic, ReleaseChecker, StoreWorldRegallocLinkedObligationInput,
};
use crate::release::custody::{
    ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    LEGACY_DUAL_KERNEL_TRUST_MODEL, REGALLOC_LINKED_LEAN_MODULES, RELEASE_TRUST_MODEL,
};
use crate::release::receipt::ReleaseReceipt;

use crate::pcc_legacy_runner::{
    is_pure_kernel_axiom, materialize_readonly_source_snapshot,
    run_command_with_timeout as run_cmd_timeout, run_shared_dual_kernel_recheck, LeanSandbox,
    SharedDualKernelParams,
};

#[derive(Clone, Debug)]
pub struct VerifyStoreWorldRegallocPccArgs {
    pub ssa_path: PathBuf,
    pub elf_path: PathBuf,
    pub alloc_map_path: PathBuf,
    pub out_lean: Option<PathBuf>,
    pub elf_symbol: Option<String>,
    pub callee_store: Option<PathBuf>,
    pub expected_callee_store_blake3: Option<String>,
    pub require_pinned_store: bool,
    pub proof_dir: PathBuf,
    pub lean_bin: PathBuf,
    pub olean_dir: Option<PathBuf>,
    pub independent_kernel: bool,
    pub timeout_ms: u64,
    pub trust: LeanTrustOptions,
}

/// Independent triple-kernel recheck report (`nanoda_bin` 8 MiB + `con-ron --verified` +
/// `leanchecker-paranoid --fresh`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegallocIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_passed: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_ms: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_declarations_checked: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub con_ron_sha256: Option<String>,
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

/// Verification receipt returned by `verify-store-world-regalloc-pcc`.
///
/// `Serialize` ONLY (NO `Deserialize`) because it carries a live `Option<ReleaseReceipt>` on
/// triple-kernel release certification runs; JSON consumers MUST parse the `release_receipt` field
/// as `UntrustedReceipt` and revalidate via `UntrustedReceipt::revalidate_against`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifyStoreWorldRegallocPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub verification_scope: String,
    /// `lowered_program_execution` or `source_refinement`. Leaf execution equality is NOT a
    /// source-equivalence or access-safety claim.
    pub semantic_depth: String,
    /// The checked theorem relates machine execution to the consumer-parsed `.nssa` program.
    pub source_equivalence_verified: bool,
    /// The checked obligations include `checkStoreWorldSafe[WithCallees]` access safety.
    pub access_safety_verified: bool,
    /// The consumer-side Rust port of `checkSWEntryPreSat` accepted the entry precondition.
    pub entry_pre_inhabited: bool,
    /// Lean `ra_entry_pre_nonvacuous` (`checkSWEntryPreSat_sound_full`) established a concrete
    /// entry witness. Only the source-refining linked route emits this theorem.
    pub entry_pre_inhabited_verified: bool,
    /// This receipt was minted through pinned release custody with the full source-refinement,
    /// safety and non-vacuity obligations. Diagnostic and leaf receipts are always `false`.
    pub release_eligible: bool,
    pub trust_model: String,
    pub fn_name: String,
    pub elf_symbol: String,
    pub ssa_blake3: String,
    pub alloc_map_blake3: String,
    pub caller_text_len: usize,
    pub whole_linked_text_len: usize,
    pub elf_text_len: usize,
    pub elf_text_blake3: String,
    pub raw_text_blake3: String,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub lean_module: String,
    pub compact_num_slots: usize,
    pub compact_ret_slot: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub callee_count: usize,
    pub callee_saved_pushed: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee_store_blake3: Option<String>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    pub independent_kernel_recheck: Option<RegallocIndependentKernelReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub release_receipt: Option<ReleaseReceipt>,
}

// ============================================================================
// Consumer-Owned RegAlloc IR (`X86_64RegAllocSem` Plan + Program)
// ============================================================================


/// Strictly order `LEAN_PATH = [out_olean, staged_base]`. Raw `--olean-dir` NEVER enters `LEAN_PATH`.
pub fn build_regalloc_lean_paths<'a>(out_olean: &'a Path, staged_base: &'a Path) -> [&'a Path; 2] {
    [out_olean, staged_base]
}


fn parse_and_audit_theorem_axioms(
    stdout: &str,
    theorem_name: &str,
) -> Result<Vec<String>, PccElfError> {
    let no_ax = format!("'{theorem_name}' does not depend on any axioms");
    let dep_prefix = format!("'{theorem_name}' depends on axioms: [");
    let lines: Vec<&str> = stdout.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let t = lines[i].trim();
        if t == no_ax {
            return Ok(Vec::new());
        }
        if let Some(rest) = t.strip_prefix(&dep_prefix) {
            let mut combined = rest.to_string();
            while !combined.trim_end().ends_with(']') {
                i += 1;
                if i >= lines.len() {
                    return Err(PccElfError::new(
                        "E_PCC_FORBIDDEN_AXIOM",
                        format!("malformed #print axioms line for `{theorem_name}`: `{t}`"),
                    ));
                }
                let next_t = lines[i].trim();
                if next_t.is_empty() || next_t.starts_with('\'') {
                    return Err(PccElfError::new(
                        "E_PCC_FORBIDDEN_AXIOM",
                        format!("malformed #print axioms line for `{theorem_name}`: `{t}`"),
                    ));
                }
                combined.push(' ');
                combined.push_str(next_t);
            }
            let Some(inner) = combined.trim_end().strip_suffix(']') else {
                return Err(PccElfError::new(
                    "E_PCC_FORBIDDEN_AXIOM",
                    format!("malformed #print axioms line for `{theorem_name}`: `{t}`"),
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
        i += 1;
    }
    Err(PccElfError::new(
        "E_PCC_AXIOM_AUDIT_FAILED",
        format!("missing `#print axioms` output for `{theorem_name}`"),
    ))
}


/// Diagnostic-only staging helper for non-release/single-kernel regalloc runs.
///
/// Release-eligible runs NEVER call this function — they execute exclusively through
/// `ReleaseChecker::certify(BoundObligation::for_store_world_regalloc_linked(...))` with
/// compiled-in `ApprovedSourceClosure` and `ReleaseBasePin` /
/// `AdmittedBaseClosure::compile_from_snapshot`. The leaf
/// `BoundObligation::for_store_world_regalloc` is retired and always refuses release because the
/// leaf theorem lacks source equivalence, access safety and entry-precondition inhabitation.
///
/// Even on diagnostic runs, this helper:
/// - **NEVER** reuses an unauthenticated `.olean` on file-existence alone (`E_RELEASE_BASE_UNAUTHENTICATED`
///   / `E_RELEASE_BASE_TAMPERED`),
fn prepare_staged_regalloc_closure_oleans(
    modules: &[&str],
    source_snapshot: &BTreeMap<String, Vec<u8>>,
    lean_bin: &Path,
    olean_dir: Option<&Path>,
    sandbox: &LeanSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    materialize_readonly_source_snapshot(modules, source_snapshot, &sandbox.src_snapshot)?;

    if let Some(dir) = olean_dir {
        let all_present = modules
            .iter()
            .all(|m| dir.join(format!("{m}.olean")).exists());
        if all_present {
            for &mod_name in modules {
                let expected_pin = trust
                    .expected_olean_blake3
                    .get(mod_name)
                    .or_else(|| trust.expected_olean_blake3.get(&format!("{mod_name}.olean")))
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_RELEASE_BASE_UNAUTHENTICATED",
                            format!(
                                "refusing unauthenticated cached `{mod_name}.olean` without explicit BLAKE3 pin"
                            ),
                        )
                    })?;
                let candidate = dir.join(format!("{mod_name}.olean"));
                let cached_bytes = fs::read(&candidate).map_err(|e| {
                    PccElfError::new(
                        "E_RELEASE_BASE_UNAUTHENTICATED",
                        format!("failed reading cached `{}`: {e}", candidate.display()),
                    )
                })?;
                let actual_hex = blake3::hash(&cached_bytes).to_hex().to_string();
                if !actual_hex.eq_ignore_ascii_case(expected_pin.trim()) {
                    return Err(PccElfError::new(
                        "E_RELEASE_BASE_TAMPERED",
                        format!(
                            "cached `{mod_name}.olean` BLAKE3 `{actual_hex}` disagrees with pin `{}`",
                            expected_pin.trim()
                        ),
                    ));
                }
                let staged_dst = sandbox.staged_base.join(format!("{mod_name}.olean"));
                fs::write(&staged_dst, &cached_bytes).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed staging `{mod_name}.olean`: {e}"),
                    )
                })?;
                set_mode_checked(&staged_dst, 0o400)?;
            }
            set_mode_checked(&sandbox.staged_base, 0o500)?;
            return Ok(());
        }
    }

    for &mod_name in modules {
        let src_copy = sandbox.src_snapshot.join(format!("{mod_name}.lean"));
        let dst_olean = sandbox.staged_base.join(format!("{mod_name}.olean"));
        let mut cmd = Command::new(lean_bin);
        cmd.arg("-R")
            .arg(&sandbox.src_snapshot)
            .arg("-o")
            .arg(&dst_olean)
            .arg(&src_copy);
        let build_paths = [sandbox.staged_base.as_path()];
        let lean_paths: &[&Path] = if modules.len() == 1 {
            &[]
        } else {
            &build_paths
        };
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            lean_bin,
            &sandbox.cwd,
            &sandbox.home,
            &sandbox.tmp,
            lean_paths,
        );
        let out = run_cmd_timeout(cmd, timeout_ms.max(180_000), &format!("lean ({mod_name})"))?;
        if !out.success || out.exit_code != Some(0) {
            return Err(PccElfError::new(
                "E_PCC_BASE_BUILD_FAILED",
                format!("failed building {mod_name}.olean (exit {:?})", out.exit_code),
            )
            .with_lean_details(
                out.elapsed_ms,
                Vec::new(),
                Some(format!("{}\n{}", out.stdout, out.stderr)),
            ));
        }
        if let Some(expected_hex) = trust
            .expected_olean_blake3
            .get(mod_name)
            .or_else(|| trust.expected_olean_blake3.get(&format!("{mod_name}.olean")))
        {
            let built_bytes = fs::read(&dst_olean).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed reading freshly built {mod_name}.olean: {e}"),
                )
            })?;
            let actual_hex = blake3::hash(&built_bytes).to_hex().to_string();
            if !actual_hex.eq_ignore_ascii_case(expected_hex.trim()) {
                return Err(PccElfError::new(
                    "E_RELEASE_BASE_TAMPERED",
                    format!(
                        "cold-compiled {mod_name}.olean BLAKE3 ({actual_hex}) disagrees with explicit pin ({})",
                        expected_hex.trim()
                    ),
                ));
            }
        }
        set_mode_checked(&dst_olean, 0o400)?;
    }
    set_mode_checked(&sandbox.staged_base, 0o500)?;
    Ok(())
}

/// - **NEVER** puts caller-supplied raw `olean_dir` on `LEAN_PATH`.
fn prepare_staged_regalloc_base_olean(
    sem_bytes: &[u8],
    lean_bin: &Path,
    olean_dir: Option<&Path>,
    sandbox: &LeanSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    let mut snapshot = BTreeMap::new();
    snapshot.insert("X86_64RegAllocSem".to_string(), sem_bytes.to_vec());
    prepare_staged_regalloc_closure_oleans(
        &["X86_64RegAllocSem"],
        &snapshot,
        lean_bin,
        olean_dir,
        sandbox,
        timeout_ms,
        trust,
    )
}

fn run_regalloc_independent_kernel(
    lean_bin: &Path,
    olean_paths: &[&Path],
    mod_name: &str,
    required_theorems: &[&str],
    sandbox: &LeanSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<RegallocIndependentKernelReport, PccElfError> {
    let out = run_shared_dual_kernel_recheck(&SharedDualKernelParams {
        lean_bin,
        olean_paths,
        mod_name,
        required_theorems,
        sandbox,
        timeout_ms,
        paranoid_timeout_ms: timeout_ms.max(DEFAULT_REGALLOC_INDEPENDENT_KERNEL_TIMEOUT_MS),
        run_paranoid: true,
        leanexport_max_bytes: Some(MAX_REGALLOC_LEANEXPORT_OUTPUT_BYTES),
        trust,
    })?;
    Ok(RegallocIndependentKernelReport {
        nanoda_passed: true,
        nanoda_ms: out.nanoda_ms,
        nanoda_declarations_checked: out.nanoda_declarations_checked,
        nanoda_stack_size_bytes: out.nanoda_stack_size_bytes,
        con_ron_passed: None,
        con_ron_ms: None,
        con_ron_declarations_checked: None,
        con_ron_sha256: None,
        leanexport_ms: out.leanexport_ms,
        exported_bytes: out.exported_bytes,
        export_blake3: out.export_blake3,
        export_format_version: out.export_format_version,
        axioms: out.axioms,
        leanexport_sha256: out.leanexport_sha256,
        nanoda_sha256: out.nanoda_sha256,
        leanchecker_paranoid_passed: out.leanchecker_paranoid_passed,
        leanchecker_paranoid_ms: out.leanchecker_paranoid_ms,
        leanchecker_paranoid_sha256: out.leanchecker_paranoid_sha256,
    })
}

fn prepare_staged_regalloc_linked_base_oleans(
    source_snapshot: &BTreeMap<String, Vec<u8>>,
    lean_bin: &Path,
    olean_dir: Option<&Path>,
    sandbox: &LeanSandbox,
    timeout_ms: u64,
    trust: &LeanTrustOptions,
) -> Result<(), PccElfError> {
    prepare_staged_regalloc_closure_oleans(
        REGALLOC_LINKED_LEAN_MODULES,
        source_snapshot,
        lean_bin,
        olean_dir,
        sandbox,
        timeout_ms,
        trust,
    )
}

/// Compute honest `trust_model` label: ANY explicit tool/shared-library hash override or
/// unpinned opt-in downgrades to `"unpinned-dev"`. Routed through the single release authority
/// `crate::release::check::classify_trust_model`.
pub fn compute_regalloc_trust_model(
    independent_kernel: bool,
    semantics_pinned: bool,
    trust: &LeanTrustOptions,
    lean_binary_sha256: &str,
) -> String {
    classify_trust_model(
        independent_kernel,
        semantics_pinned,
        true,
        true,
        trust,
        lean_binary_sha256,
    )
}

fn write_out_lean_if_requested(out_lean: Option<&Path>, lean_text: &str) -> Result<(), PccElfError> {
    if let Some(out_path) = out_lean {
        if let Some(parent) = out_path.parent().filter(|p| !p.as_os_str().is_empty()) {
            fs::create_dir_all(parent).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!(
                        "failed creating parent dir for `--out-lean` `{}`: {e}",
                        out_path.display()
                    ),
                )
            })?;
        }
        fs::write(out_path, lean_text.as_bytes()).map_err(|e| {
            PccElfError::new(
                "E_PCC_TEMP_IO",
                format!("failed writing `--out-lean` `{}`: {e}", out_path.display()),
            )
        })?;
    }
    Ok(())
}

/// Public entry point for `noble-pcc verify-store-world-regalloc-pcc` (leaf AND linked callers).
pub fn run_verify_store_world_regalloc_pcc(
    args: &VerifyStoreWorldRegallocPccArgs,
) -> Result<VerifyStoreWorldRegallocPccReceipt, PccElfError> {
    run_verify_store_world_regalloc_pcc_with_release_receipt(args).map(|(receipt, _)| receipt)
}

/// Full entry point returning `(VerifyStoreWorldRegallocPccReceipt, Option<ReleaseReceipt>)` so
/// release callers and tests can independently revalidate `ReleaseReceipt` v2 via `ReleasePolicy`
/// (using the default empty [`SwImportRolePolicy`]).
pub fn run_verify_store_world_regalloc_pcc_with_release_receipt(
    args: &VerifyStoreWorldRegallocPccArgs,
) -> Result<(VerifyStoreWorldRegallocPccReceipt, Option<ReleaseReceipt>), PccElfError> {
    run_verify_store_world_regalloc_pcc_with_role_policy(args, &SwImportRolePolicy::new())
}

impl RegallocIndependentKernelReport {
    fn from_release_evidence(evidence: &crate::release::check::ReleaseEvidence) -> Self {
        Self {
            nanoda_passed: true,
            nanoda_ms: evidence.nanoda_ms(),
            nanoda_declarations_checked: evidence.nanoda_declarations_checked(),
            nanoda_stack_size_bytes: evidence.nanoda_stack_size_bytes(),
            con_ron_passed: Some(evidence.con_ron_passed()),
            con_ron_ms: Some(evidence.con_ron_ms()),
            con_ron_declarations_checked: Some(evidence.con_ron_declarations_checked()),
            con_ron_sha256: Some(evidence.con_ron_sha256().to_string()),
            leanexport_ms: evidence.leanexport_ms(),
            exported_bytes: evidence.exported_bytes(),
            export_blake3: evidence.export_blake3_hex(),
            export_format_version: evidence.export_format_version().to_string(),
            axioms: evidence.axioms().to_vec(),
            leanexport_sha256: evidence.leanexport_sha256().to_string(),
            nanoda_sha256: evidence.nanoda_sha256().to_string(),
            leanchecker_paranoid_passed: true,
            leanchecker_paranoid_ms: evidence.leanchecker_paranoid_ms(),
            leanchecker_paranoid_sha256: evidence.leanchecker_paranoid_sha256().to_string(),
        }
    }
}

fn resolve_diagnostic_lean_bin(custody_mode: &CustodyMode) -> (PathBuf, String) {
    match custody_mode {
        CustodyMode::PinnedRelease(tc) => (
            tc.lean_bin().to_path_buf(),
            tc.lean_binary_sha256().to_string(),
        ),
        CustodyMode::DevUnpinned {
            reason: _,
            lean_bin: dev_bin,
            lean_binary_sha256: dev_sha,
        } => (dev_bin.clone(), dev_sha.clone()),
    }
}

struct RegallocDiagLeanRun<'a> {
    resolved_lean_bin: &'a Path,
    lean_binary_sha256: &'a str,
    sandbox: &'a LeanSandbox,
    olean_paths: &'a [&'a Path],
    mod_name: &'a str,
    lean_source: &'a str,
    fn_name: &'a str,
    lean_label: &'a str,
    diag_scope: &'static str,
    is_linked: bool,
    print_axioms_targets: &'a [String],
    independent_kernel: bool,
    semantics_pinned: bool,
    timeout_ms: u64,
    trust: &'a LeanTrustOptions,
}

struct RegallocDiagLeanOutcome {
    trust_model: String,
    lean_ms: u64,
    axioms: Vec<String>,
    independent_kernel_recheck: Option<RegallocIndependentKernelReport>,
}

/// Heads of the closed `<lhs> = true := rfl` obligations that Lean reported as failing: the first
/// token of the expression printed under each "the left-hand side" diagnostic line.
fn failed_rfl_obligation_heads(combined: &str) -> Vec<&str> {
    let mut heads = Vec::new();
    let mut lines = combined.lines();
    while let Some(line) = lines.next() {
        if line.trim_end().ends_with("the left-hand side") {
            if let Some(head) = lines.next().and_then(|expr| expr.split_whitespace().next()) {
                heads.push(head);
            }
        }
    }
    heads
}

/// Map a rejected consumer module to an error code that names the obligation that failed.
///
/// Lean keeps going after an error and still prints `#print axioms` for every theorem, so the
/// NAME `ra_linked_validates_closed` appears in the output of every linked run, passing or not.
/// For linked runs the failing obligations are therefore read from Lean's own diagnostics:
/// byte validation (`validateRALinked ... = true`) failing is `E_PCC_REGALLOC_BYTES_MISMATCH`;
/// byte validation holding while the reflective source safety check
/// (`checkStoreWorldSafe[WithCallees] ... = true`) fails is `E_PCC_STORE_WORLD_SAFETY_FAILED`.
/// Any other shape falls back to the substring rules, unchanged.
pub fn classify_regalloc_lean_failure(is_linked: bool, combined: &str) -> &'static str {
    if is_linked {
        let failed = failed_rfl_obligation_heads(combined);
        if failed.iter().any(|h| h.starts_with("validateRALinked")) {
            return "E_PCC_REGALLOC_BYTES_MISMATCH";
        }
        if failed.iter().any(|h| h.starts_with("checkStoreWorldSafe")) {
            return "E_PCC_STORE_WORLD_SAFETY_FAILED";
        }
    }
    if is_linked
        && combined.contains("checkStoreWorldSafe")
        && !combined.contains("validateRALinked")
        && !combined.contains("ra_linked_validates")
    {
        "E_PCC_STORE_WORLD_SAFETY_FAILED"
    } else if (is_linked && (combined.contains("ra_linked_validates") || combined.contains("validateRALinked")))
        || (!is_linked && combined.contains("regalloc_elf_validates"))
        || combined.contains("Type mismatch")
        || combined.contains("is definitionally equal to")
    {
        "E_PCC_REGALLOC_BYTES_MISMATCH"
    } else {
        "E_PCC_REGALLOC_LEAN_FAILED"
    }
}

fn run_regalloc_diagnostic_lean_and_audit(
    run: RegallocDiagLeanRun<'_>,
) -> Result<RegallocDiagLeanOutcome, PccElfError> {
    let mod_lean_path = run.sandbox.cwd.join(format!("{}.lean", run.mod_name));
    let mod_olean_path = run.sandbox.out_olean.join(format!("{}.olean", run.mod_name));
    fs::write(&mod_lean_path, run.lean_source.as_bytes()).map_err(|e| {
        PccElfError::new(
            "E_PCC_TEMP_IO",
            format!("failed staging consumer Lean module: {e}"),
        )
    })?;
    let mut lean_cmd = Command::new(run.resolved_lean_bin);
    lean_cmd.arg("-o").arg(&mod_olean_path).arg(&mod_lean_path);
    apply_scrubbed_lean_env_with_paths(
        &mut lean_cmd,
        run.resolved_lean_bin,
        &run.sandbox.cwd,
        &run.sandbox.home,
        &run.sandbox.tmp,
        run.olean_paths,
    );
    let lean_out = run_cmd_timeout(lean_cmd, run.timeout_ms, run.lean_label)?;
    if !lean_out.success || lean_out.exit_code != Some(0) {
        let combined = format!("{}\n{}", lean_out.stdout, lean_out.stderr);
        let code = classify_regalloc_lean_failure(run.is_linked, &combined);
        return Err(PccElfError::new(
            code,
            format!(
                "Lean 4.35 rejected {}register-allocated ELF `.text` for `{}` (exit {:?})",
                if run.is_linked { "linked " } else { "" },
                run.fn_name,
                lean_out.exit_code
            ),
        )
        .with_lean_details(lean_out.elapsed_ms, Vec::new(), Some(combined)));
    }
    let mut ax_set: BTreeSet<String> = BTreeSet::new();
    for target in run.print_axioms_targets {
        for a in parse_and_audit_theorem_axioms(&lean_out.stdout, target)? {
            ax_set.insert(a);
        }
    }
    let axioms: Vec<String> = ["propext", "Classical.choice", "Quot.sound"]
        .iter()
        .filter(|a| ax_set.contains(**a))
        .map(|a| (*a).to_string())
        .collect();
    let target_refs: Vec<&str> = run.print_axioms_targets.iter().map(String::as_str).collect();
    let independent_kernel_recheck = if run.independent_kernel {
        Some(run_regalloc_independent_kernel(
            run.resolved_lean_bin,
            run.olean_paths,
            run.mod_name,
            &target_refs,
            run.sandbox,
            run.timeout_ms,
            run.trust,
        )?)
    } else {
        None
    };
    let raw_diag_trust = compute_regalloc_trust_model(
        independent_kernel_recheck.is_some(),
        run.semantics_pinned,
        run.trust,
        run.lean_binary_sha256,
    );
    let diag_trust = if raw_diag_trust == RELEASE_TRUST_MODEL
        || raw_diag_trust == LEGACY_DUAL_KERNEL_TRUST_MODEL
    {
        "unpinned-dev".to_string()
    } else {
        raw_diag_trust
    };
    let diag = DevDiagnostic::new(
        diag_trust,
        "non-release custody or single-kernel run",
        run.diag_scope,
        run.lean_binary_sha256.to_string(),
    );
    Ok(RegallocDiagLeanOutcome {
        trust_model: diag.trust_model,
        lean_ms: lean_out.elapsed_ms,
        axioms,
        independent_kernel_recheck,
    })
}

/// Permit-aware entry point accepting a consumer-owned [`SwImportRolePolicy`] so `.nssa` parsing,
/// `os_roles::check_os_node`, and linked PCC verification all share the **EXACT SAME**
/// authenticated `ExactImportCatalog` and permit-bound `SwImportId`s.
pub fn run_verify_store_world_regalloc_pcc_with_role_policy(
    args: &VerifyStoreWorldRegallocPccArgs,
    role_policy: &SwImportRolePolicy,
) -> Result<(VerifyStoreWorldRegallocPccReceipt, Option<ReleaseReceipt>), PccElfError> {
    // Exhaustive destructuring: ZERO `..` wildcards!
    let VerifyStoreWorldRegallocPccArgs {
        ref ssa_path,
        ref elf_path,
        ref alloc_map_path,
        ref out_lean,
        ref elf_symbol,
        ref callee_store,
        ref expected_callee_store_blake3,
        require_pinned_store,
        ref proof_dir,
        ref lean_bin,
        ref olean_dir,
        independent_kernel,
        timeout_ms,
        ref trust,
    } = *args;

    // 1. Canonicalize `proof_dir` and classify toolchain custody BEFORE loading external inputs.
    let canonical_proof_dir = fs::canonicalize(proof_dir).map_err(|e| {
        PccElfError::new(
            "E_PCC_PROOF_LIB_MISSING",
            format!("failed canonicalizing proof_dir `{}`: {e}", proof_dir.display()),
        )
    })?;
    let custody_mode = PinnedToolchain::classify(lean_bin, trust)?;
    let is_release_custody =
        independent_kernel && matches!(custody_mode, CustodyMode::PinnedRelease(_));

    // 2. Load ONE single-read authenticated `StoreWorldCalleeStore` snapshot BEFORE parsing `.nssa`
    //    and BEFORE classifying leaf vs linked!
    //    Astra Amendment #3: release custody ALWAYS requires `--expected-callee-store-blake3` even
    //    when `--require-pinned-store` is omitted!
    let store_snapshot = load_and_authenticate_callee_store_snapshot(
        callee_store.as_deref(),
        expected_callee_store_blake3.as_deref(),
        require_pinned_store,
        is_release_custody,
    )?;
    let callee_store_blake3 = store_snapshot.as_ref().map(|s| s.blake3().to_string());

    // 3. Independently read & parse `.nssa` source using the single-read authenticated store
    //    snapshot (supporting both v1 `raw_text_blake3` and v2 exact `SwImportId` selectors, with
    //    ZERO cross-domain fallback!).
    let ssa_src = fs::read_to_string(ssa_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_SSA_IO",
            format!("failed reading `--ssa` `{}`: {e}", ssa_path.display()),
        )
    })?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = match parse_store_world_ssa_with_sw_store(
        &ssa_src,
        &reg,
        store_snapshot
            .as_ref()
            .map(CheckedCalleeStoreSnapshot::store),
    ) {
        Ok(p) => p,
        Err(v1_err) if v1_err.code == "E_SW_CALLEE_UNKNOWN_HASH" => {
            if let Some(snap) = store_snapshot.as_ref() {
                let derived_index =
                    build_derived_sw_import_catalog(snap.store(), role_policy)?;
                parse_store_world_ssa_with_exact_imports(&ssa_src, &reg, derived_index.catalog())
                    .map_err(|v2_err| {
                        let code = if v2_err.code == "E_OS_INVALID_IMPORT_SELECTOR"
                            && v2_err.message.contains("forbidden domain")
                        {
                            "E_PCC_REGALLOC_SELECTOR_MISMATCH"
                        } else {
                            "E_PCC_SSA_PARSE"
                        };
                        PccElfError::new(
                            code,
                            format!(
                                "failed parsing `.nssa` `{}` (v1: {}; v2 SwImportId: {})",
                                ssa_path.display(),
                                v1_err,
                                v2_err
                            ),
                        )
                    })?
            } else {
                return Err(PccElfError::new(
                    "E_PCC_SSA_PARSE",
                    format!("failed parsing `.nssa` `{}`: {v1_err}", ssa_path.display()),
                ));
            }
        }
        Err(e) => {
            return Err(PccElfError::new(
                "E_PCC_SSA_PARSE",
                format!("failed parsing `.nssa` `{}`: {e}", ssa_path.display()),
            ));
        }
    };

    // 4. Read `--alloc-map` JSON and extract loader-view ELF64 `.text` bytes.
    let alloc_map_raw = fs::read_to_string(alloc_map_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_ALLOC_MAP_INVALID",
            format!(
                "failed reading `--alloc-map` `{}`: {e}",
                alloc_map_path.display()
            ),
        )
    })?;
    let alloc_map_blake3 = blake3::hash(alloc_map_raw.as_bytes()).to_hex().to_string();

    let elf_bytes = fs::read(elf_path).map_err(|e| {
        PccElfError::new(
            "E_PCC_ELF_IO",
            format!("failed reading `--elf` `{}`: {e}", elf_path.display()),
        )
    })?;
    let sym_name = elf_symbol
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| parsed.fn_name())
        .to_string();
    let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
        &elf_bytes,
        &sym_name,
        MAX_PCC_LINKED_TEXT_BYTES,
    )?;
    let elf_text_bytes = extracted.bytes;
    let elf_text_blake3 = hash_pcc_text_bytes(&elf_text_bytes);
    let raw_text_blake3 = blake3::hash(&elf_text_bytes).to_hex().to_string();

    // 5. Classify by `parsed.body().call_count()` and the alloc map's schema tag:
    //    - calls `>  0`: Linked path (`noble-regalloc-linked-map/v1`, `X86_64RegAllocLinkedSem`).
    //    - calls `== 0`, linked map: Linked path with an EMPTY callee table. The linked validator
    //      and `validateRALinked_sound` are stated for any `StoreWorldProg`; a call-free program
    //      is the zero-callee instance. This is the route for call-free kernels whose optimized
    //      leaf lowering falls outside `X86_64RegAllocSem` (fused conditions, frames > 120 B):
    //      `noble-lower compile-store-world-regalloc --canonical-linked-pcc` emits it.
    //    - calls `== 0`, leaf map: Leaf path (`noble-regalloc-map/v1`, `X86_64RegAllocSem`, untouched!)
    let call_free = parsed.body().call_count() == 0;
    let linked_map_for_call_free =
        call_free && classify_regalloc_alloc_map_schema(&alloc_map_raw)? == RegallocAllocMapKind::Linked;
    if !call_free || linked_map_for_call_free {
        let (semantics_blake3, linked_sem_snapshot) =
            read_and_hash_regalloc_linked_semantics(&canonical_proof_dir)?;
        let semantics_pinned = semantics_blake3 == PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3;
        if !semantics_pinned && !trust.allow_unpinned_semantics {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "X86_64RegAllocLinkedSem closure semantics_blake3 ({semantics_blake3}) disagrees with compiled-in PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3 ({PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3}); pass --allow-unpinned-semantics only for unpinned-dev runs"
                ),
            ));
        }

        let (sw_semantics_blake3, _) =
            read_and_hash_store_world_semantics_snapshot(&canonical_proof_dir)?;
        if sw_semantics_blake3 != PINNED_STORE_WORLD_SEMANTICS_BLAKE3
            && !trust.allow_unpinned_semantics
        {
            return Err(PccElfError::new(
                "E_PCC_SEMANTICS_PIN_MISMATCH",
                format!(
                    "X86_64StoreWorldSem closure semantics_blake3 ({sw_semantics_blake3}) disagrees with PINNED_STORE_WORLD_SEMANTICS_BLAKE3 ({PINNED_STORE_WORLD_SEMANTICS_BLAKE3})"
                ),
            ));
        }

        let linked_alloc_map = parse_regalloc_linked_alloc_map_data_only(&alloc_map_raw)?;
        let validated_plan = validate_and_build_linked_regalloc_plan(
            &parsed,
            &linked_alloc_map,
            &elf_text_bytes,
            store_snapshot.as_ref(),
            &sw_semantics_blake3,
            trust,
            role_policy,
        )?;

        // 5A-LINKED. RELEASE-ELIGIBLE PATH: single-input `ReleaseChecker::certify` (triple-kernel!).
        if let CustodyMode::PinnedRelease(pinned_tc) = &custody_mode {
            if independent_kernel && semantics_pinned {
                if !trust.expected_olean_blake3.is_empty() {
                    let compiled_pin = ReleaseBasePin::for_approved_closure(
                        ApprovedSourceClosure::StoreWorldRegallocLinked,
                    )
                    .ok_or_else(|| {
                        PccElfError::new(
                            "E_RELEASE_BASE_UNAUTHENTICATED",
                            "missing compiled-in ReleaseBasePin for StoreWorldRegallocLinked",
                        )
                    })?;
                    compiled_pin.reject_conflicting_cli_pins(&trust.expected_olean_blake3)?;
                }

                // Defense-in-depth: release custody with StoreWorld callees (v1 OR v2 SwImportId) MUST have a pinned store!
                if (!parsed.sw_callees().is_empty() || !parsed.sw_imports().is_empty())
                    && !store_snapshot
                        .as_ref()
                        .is_some_and(CheckedCalleeStoreSnapshot::is_pinned)
                {
                    return Err(PccElfError::new(
                        "E_PCC_CALLEE_STORE_PIN_REQUIRED",
                        "release custody requires a pinned --expected-callee-store-blake3 for StoreWorld callees",
                    ));
                }

                let checker =
                    ReleaseChecker::new(pinned_tc.clone(), timeout_ms, olean_dir.clone());
                let (evidence, rendered_lean) = checker.certify_store_world_regalloc_linked(
                    StoreWorldRegallocLinkedObligationInput {
                        parsed: &parsed,
                        validated_plan: &validated_plan,
                        alloc_map_raw: alloc_map_raw.as_bytes(),
                        elf_text_bytes: &elf_text_bytes,
                        sw_store: store_snapshot
                            .as_ref()
                            .map(CheckedCalleeStoreSnapshot::store),
                        proof_dir: &canonical_proof_dir,
                    },
                )?;
                let release_receipt = ReleaseReceipt::from_evidence(&evidence);

                // Side effect (`--out-lean`) strictly AFTER triple-kernel `certify` succeeds!
                write_out_lean_if_requested(out_lean.as_deref(), &rendered_lean)?;

                let ind_report = RegallocIndependentKernelReport::from_release_evidence(&evidence);

                let receipt = VerifyStoreWorldRegallocPccReceipt {
                    schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
                    status: "verified".to_string(),
                    verified: true,
                    verification_scope: REGALLOC_VERIFICATION_SCOPE_LINKED.to_string(),
                    semantic_depth: REGALLOC_SEMANTIC_DEPTH_SOURCE_REFINEMENT.to_string(),
                    source_equivalence_verified: true,
                    access_safety_verified: true,
                    entry_pre_inhabited: true,
                    entry_pre_inhabited_verified: true,
                    release_eligible: true,
                    trust_model: release_receipt.trust_model().to_string(),
                    fn_name: parsed.fn_name().to_string(),
                    elf_symbol: sym_name,
                    ssa_blake3: parsed.ssa_blake3().to_string(),
                    alloc_map_blake3,
                    caller_text_len: validated_plan.caller_text_len(),
                    whole_linked_text_len: validated_plan.whole_linked_text_len(),
                    elf_text_len: elf_text_bytes.len(),
                    elf_text_blake3,
                    raw_text_blake3,
                    stmt_blake3: evidence.stmt_blake3().to_string(),
                    semantics_blake3,
                    lean_module: evidence.lean_module().to_string(),
                    compact_num_slots: parsed.num_slots(),
                    compact_ret_slot: parsed.ret_slot(),
                    frame_bytes: validated_plan.frame_bytes(),
                    static_stack_bound_bytes: validated_plan.static_stack_bound_bytes(),
                    callee_count: validated_plan.callees().len(),
                    callee_saved_pushed: linked_alloc_map.callee_saved_pushed,
                    callee_store_blake3,
                    lean_binary_sha256: evidence.lean_binary_sha256().to_string(),
                    lean_ms: evidence.lean_ms(),
                    axioms: evidence.axioms().to_vec(),
                    independent_kernel_recheck: Some(ind_report),
                    release_receipt_blake3: Some(release_receipt.receipt_blake3().to_string()),
                    release_receipt: Some(release_receipt.clone()),
                };
                return Ok((receipt, Some(release_receipt)));
            }
        }

        // 5B-LINKED. NON-RELEASE / DIAGNOSTIC PATH (`lean4.35-only` or `unpinned-dev`).
        let (resolved_lean_bin, lean_binary_sha256) = resolve_diagnostic_lean_bin(&custody_mode);

        let rendered = render_regalloc_linked_pcc_lean_module(
            &parsed,
            &validated_plan,
            &alloc_map_blake3,
            &elf_text_bytes,
            store_snapshot
                .as_ref()
                .map(CheckedCalleeStoreSnapshot::store),
        )?;
        let sandbox = LeanSandbox::create("regalloc")?;
        prepare_staged_regalloc_linked_base_oleans(
            &linked_sem_snapshot,
            &resolved_lean_bin,
            olean_dir.as_deref(),
            &sandbox,
            timeout_ms,
            trust,
        )?;

        let staged_callees_dir = sandbox.root.join("staged_callees");
        let mut olean_paths_vec: Vec<&Path> = vec![&sandbox.out_olean, &sandbox.staged_base];
        if !validated_plan.admitted_sw_oleans().is_empty() {
            let mut db = fs::DirBuilder::new();
            db.recursive(true);
            #[cfg(unix)]
            db.mode(0o700);
            db.create(&staged_callees_dir).map_err(|e| {
                PccElfError::new(
                    "E_PCC_TEMP_IO",
                    format!("failed creating staged_callees dir: {e}"),
                )
            })?;
            for admitted in validated_plan.admitted_sw_oleans() {
                let dst = staged_callees_dir.join(format!("{}.olean", admitted.lean_module()));
                fs::write(&dst, admitted.olean().as_bytes()).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed staging callee olean `{}`: {e}", admitted.lean_module()),
                    )
                })?;
                #[cfg(unix)]
                fs::set_permissions(&dst, fs::Permissions::from_mode(0o400)).map_err(|e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed locking staged callee olean: {e}"),
                    )
                })?;
            }
            #[cfg(unix)]
            fs::set_permissions(&staged_callees_dir, fs::Permissions::from_mode(0o500)).map_err(
                |e| {
                    PccElfError::new(
                        "E_PCC_TEMP_IO",
                        format!("failed locking staged_callees dir: {e}"),
                    )
                },
            )?;
            olean_paths_vec.push(&staged_callees_dir);
        }

        // Written BEFORE Lean runs: a rejected proof's module is exactly what needs inspecting
        // (`scripts/pcc-safety-diagnose.sh`). The file is output only; nothing reads it back.
        write_out_lean_if_requested(out_lean.as_deref(), &rendered.lean_source)?;
        let diag_out = run_regalloc_diagnostic_lean_and_audit(RegallocDiagLeanRun {
            resolved_lean_bin: &resolved_lean_bin,
            lean_binary_sha256: &lean_binary_sha256,
            sandbox: &sandbox,
            olean_paths: &olean_paths_vec,
            mod_name: &rendered.mod_name,
            lean_source: &rendered.lean_source,
            fn_name: parsed.fn_name(),
            lean_label: "lean (regalloc linked PCC)",
            diag_scope: "store_world_regalloc_linked",
            is_linked: true,
            print_axioms_targets: &rendered.print_axioms_targets,
            independent_kernel,
            semantics_pinned,
            timeout_ms,
            trust,
        })?;

        return Ok((
            VerifyStoreWorldRegallocPccReceipt {
                schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
                status: "verified".to_string(),
                verified: true,
                verification_scope: REGALLOC_VERIFICATION_SCOPE_LINKED.to_string(),
                semantic_depth: REGALLOC_SEMANTIC_DEPTH_SOURCE_REFINEMENT.to_string(),
                source_equivalence_verified: true,
                access_safety_verified: true,
                entry_pre_inhabited: true,
                entry_pre_inhabited_verified: true,
                release_eligible: false,
                trust_model: diag_out.trust_model,
                fn_name: parsed.fn_name().to_string(),
                elf_symbol: sym_name,
                ssa_blake3: parsed.ssa_blake3().to_string(),
                alloc_map_blake3,
                caller_text_len: validated_plan.caller_text_len(),
                whole_linked_text_len: validated_plan.whole_linked_text_len(),
                elf_text_len: elf_text_bytes.len(),
                elf_text_blake3,
                raw_text_blake3,
                stmt_blake3: rendered.stmt_blake3,
                semantics_blake3,
                lean_module: rendered.mod_name,
                compact_num_slots: parsed.num_slots(),
                compact_ret_slot: parsed.ret_slot(),
                frame_bytes: validated_plan.frame_bytes(),
                static_stack_bound_bytes: validated_plan.static_stack_bound_bytes(),
                callee_count: validated_plan.callees().len(),
                callee_saved_pushed: linked_alloc_map.callee_saved_pushed,
                callee_store_blake3,
                lean_binary_sha256,
                lean_ms: diag_out.lean_ms,
                axioms: diag_out.axioms,
                independent_kernel_recheck: diag_out.independent_kernel_recheck,
                release_receipt_blake3: None,
                release_receipt: None,
            },
            None,
        ));
    }

    // 5-LEAF (`call_count() == 0` with a leaf alloc map): 100% untouched leaf `X86_64RegAllocSem`
    // verification path.
    let alloc_map = parse_regalloc_alloc_map_data_only(&alloc_map_raw)?;
    let (plan, prog) = validate_and_build_consumer_plan_and_prog(&parsed, &alloc_map)?;

    let (semantics_blake3, sem_bytes) = read_and_hash_regalloc_semantics(&canonical_proof_dir)?;
    let semantics_pinned = semantics_blake3 == PINNED_REGALLOC_SEMANTICS_BLAKE3;
    if !semantics_pinned && !trust.allow_unpinned_semantics {
        return Err(PccElfError::new(
            "E_PCC_SEMANTICS_PIN_MISMATCH",
            format!(
                "X86_64RegAllocSem.lean semantics_blake3 ({semantics_blake3}) disagrees with compiled-in PINNED_REGALLOC_SEMANTICS_BLAKE3 ({PINNED_REGALLOC_SEMANTICS_BLAKE3}); pass --allow-unpinned-semantics only for unpinned-dev runs"
            ),
        ));
    }

    // 5A. LEAF RELEASE IS REFUSED: `X86_64RegAllocSem.regalloc_elf_sound` proves execution of the
    //     exact ELF bytes equals `evalRegAllocSource` of the LOWERED `RegAllocProg` under
    //     heap/stack disjointness. It does NOT prove source equivalence to `evalStoreWorldProg`,
    //     access safety (`checkStoreWorldSafe[WithCallees]`), or an inhabited entry precondition
    //     (`checkSWEntryPreSat`). Minting a release receipt from it would credit all three without
    //     proof, so release custody stops here with an exact diagnostic. The source-refining
    //     `X86_64RegAllocLinkedSem` route remains release-capable; the same leaf bytes can still
    //     be translation-validated as a diagnostic below.
    if leaf_release_is_refused(
        matches!(custody_mode, CustodyMode::PinnedRelease(_)),
        independent_kernel,
        semantics_pinned,
    ) {
        return Err(PccElfError::new(
            E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED,
            leaf_release_unsupported_message(),
        ));
    }

    // 5B. NON-RELEASE / DIAGNOSTIC LEAF PATH (`lean4.35-only` or `unpinned-dev`):
    //     Produces `DevDiagnostic` ONLY — NEVER `ReleaseEvidence` or `RELEASE_TRUST_MODEL`.
    let (resolved_lean_bin, lean_binary_sha256) = resolve_diagnostic_lean_bin(&custody_mode);

    let mod_id_hash = blake3_domain(
        "noble-pcc-regalloc-mod/v1",
        format!(
            "{}:{}:{}:{}",
            parsed.fn_name(),
            parsed.ssa_blake3(),
            raw_text_blake3,
            alloc_map_blake3
        )
        .as_bytes(),
    );
    let mod_name = format!("NoblePccRegAlloc_{}", &mod_id_hash[..16]);
    let lean_src =
        render_regalloc_pcc_lean_module(&mod_name, parsed.fn_name(), &plan, &prog, &elf_text_bytes);
    let stmt_blake3 = blake3_domain(PCC_REGALLOC_STMT_DOMAIN, lean_src.as_bytes());

    let sandbox = LeanSandbox::create("regalloc")?;
    prepare_staged_regalloc_base_olean(
        &sem_bytes,
        &resolved_lean_bin,
        olean_dir.as_deref(),
        &sandbox,
        timeout_ms,
        trust,
    )?;

    let olean_paths = build_regalloc_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
    let print_axioms_targets = vec![
        format!("{mod_name}.regalloc_elf_validates"),
        format!("{mod_name}.regalloc_elf_sound"),
    ];
    // Written BEFORE Lean runs, so that a rejected proof's module can be inspected.
    write_out_lean_if_requested(out_lean.as_deref(), &lean_src)?;
    let diag_out = run_regalloc_diagnostic_lean_and_audit(RegallocDiagLeanRun {
        resolved_lean_bin: &resolved_lean_bin,
        lean_binary_sha256: &lean_binary_sha256,
        sandbox: &sandbox,
        olean_paths: &olean_paths,
        mod_name: &mod_name,
        lean_source: &lean_src,
        fn_name: parsed.fn_name(),
        lean_label: "lean (regalloc PCC)",
        diag_scope: "store_world_regalloc",
        is_linked: false,
        print_axioms_targets: &print_axioms_targets,
        independent_kernel,
        semantics_pinned,
        timeout_ms,
        trust,
    })?;

    Ok((
        VerifyStoreWorldRegallocPccReceipt {
            schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            verification_scope: REGALLOC_VERIFICATION_SCOPE_LEAF.to_string(),
            semantic_depth: REGALLOC_SEMANTIC_DEPTH_LOWERED_EXECUTION.to_string(),
            source_equivalence_verified: false,
            access_safety_verified: false,
            entry_pre_inhabited: true,
            entry_pre_inhabited_verified: false,
            release_eligible: false,
            trust_model: diag_out.trust_model,
            fn_name: parsed.fn_name().to_string(),
            elf_symbol: sym_name,
            ssa_blake3: parsed.ssa_blake3().to_string(),
            alloc_map_blake3,
            caller_text_len: elf_text_bytes.len(),
            whole_linked_text_len: elf_text_bytes.len(),
            elf_text_len: elf_text_bytes.len(),
            elf_text_blake3,
            raw_text_blake3,
            stmt_blake3,
            semantics_blake3,
            lean_module: mod_name,
            compact_num_slots: prog.num_slots(),
            compact_ret_slot: prog.ret_slot(),
            frame_bytes: plan.frame_bytes(),
            static_stack_bound_bytes: alloc_map.static_stack_bound_bytes,
            callee_count: 0,
            callee_saved_pushed: alloc_map.callee_saved_pushed,
            callee_store_blake3,
            lean_binary_sha256,
            lean_ms: diag_out.lean_ms,
            axioms: diag_out.axioms,
            independent_kernel_recheck: diag_out.independent_kernel_recheck,
            release_receipt_blake3: None,
            release_receipt: None,
        },
        None,
    ))
}



#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::pcc_elf::PINNED_LEAN_435_BINARY_SHA256;
    use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
    const ALLOCATABLE_REG_NAMES: &[&str] = &[
        "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "rbx", "rbp",
    ];

    #[test]
    fn regalloc_semantics_blake3_matches_compiled_pin() {
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let (actual, _) =
            read_and_hash_regalloc_semantics(&proof_dir).expect("read X86_64RegAllocSem.lean");
        assert_eq!(
            actual, PINNED_REGALLOC_SEMANTICS_BLAKE3,
            "update PINNED_REGALLOC_SEMANTICS_BLAKE3 to `{actual}`"
        );
    }

    #[test]
    fn linked_lean_failure_is_classified_by_the_obligation_that_failed() {
        // Lean prints `#print axioms` for every theorem even after an error, so the passing
        // byte-validation theorem's name is present when only the safety check failed.
        let axioms_tail = "'M.ra_linked_validates_closed' depends on axioms: [propext, Classical.choice, Quot.sound]\n\
                           'M.ra_check_safe_closed' depends on axioms: [propext, sorryAx, Quot.sound]\n";
        let safety_only = format!(
            "M.lean:497:0: error: Not a definitional equality: the left-hand side\n  \
             checkStoreWorldSafeWithCallees raProg (List.map RALinkedCallee.toLinkEntry raCalleesClosed) raEntryPre raSWPreMap\n\
             is not definitionally equal to the right-hand side\n  true\n\
             M.lean:498:121: error: Type mismatch\n  rfl\n{axioms_tail}"
        );
        assert_eq!(classify_regalloc_lean_failure(true, &safety_only), "E_PCC_STORE_WORLD_SAFETY_FAILED");

        let bytes_and_safety = format!(
            "M.lean:400:0: error: Not a definitional equality: the left-hand side\n  \
             validateRALinked raProg raPlan raCalleesClosed raImageChunks\n\
             is not definitionally equal to the right-hand side\n  true\n{safety_only}"
        );
        assert_eq!(classify_regalloc_lean_failure(true, &bytes_and_safety), "E_PCC_REGALLOC_BYTES_MISMATCH");

        // Shapes without a failed-obligation diagnostic keep the substring rules.
        assert_eq!(
            classify_regalloc_lean_failure(true, "error: Type mismatch\n  rfl\nra_linked_validates"),
            "E_PCC_REGALLOC_BYTES_MISMATCH"
        );
        assert_eq!(classify_regalloc_lean_failure(true, "error: deep recursion was detected"), "E_PCC_REGALLOC_LEAN_FAILED");
        assert_eq!(
            classify_regalloc_lean_failure(false, "error: Type mismatch\n  rfl\nregalloc_elf_validates"),
            "E_PCC_REGALLOC_BYTES_MISMATCH"
        );
        // The leaf path never reports the linked safety code.
        assert_eq!(classify_regalloc_lean_failure(false, &safety_only), "E_PCC_REGALLOC_BYTES_MISMATCH");
    }

    #[test]
    fn alloc_map_schema_tag_selects_validator_and_fails_closed() {
        let leaf = format!(r#"{{"schema": "{REGALLOC_ALLOC_MAP_SCHEMA}", "anything": 1}}"#);
        let linked = format!(r#"{{"schema": "{REGALLOC_LINKED_ALLOC_MAP_SCHEMA}"}}"#);
        assert_eq!(classify_regalloc_alloc_map_schema(&leaf).expect("leaf tag"), RegallocAllocMapKind::Leaf);
        assert_eq!(classify_regalloc_alloc_map_schema(&linked).expect("linked tag"), RegallocAllocMapKind::Linked);
        for bad in [
            r#"{"schema": "noble-regalloc-map/v2"}"#,
            r#"{"schema": 7}"#,
            r#"{"fn_name": "f"}"#,
            r#"["noble-regalloc-linked-map/v1"]"#,
            r#"{"schema": "noble-regalloc-map/v1", "schema": "noble-regalloc-linked-map/v1"}"#,
            "not json",
        ] {
            let err = classify_regalloc_alloc_map_schema(bad).expect_err("malformed or unknown schema tag MUST be refused");
            assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID", "input: {bad}");
        }
    }

    #[test]
    fn regalloc_alloc_map_rejects_unknown_fields_and_duplicate_keys() {
        let bad_unknown = r#"{
            "schema": "noble-regalloc-map/v1",
            "fn_name": "f",
            "ssa_blake3": "0000000000000000000000000000000000000000000000000000000000000000",
            "num_slots": 4,
            "ret_slot": 0,
            "slot_locations": [],
            "callee_saved_pushed": [],
            "frame_bytes": 0,
            "static_stack_bound_bytes": 0,
            "reg_pool": [],
            "regs_allocated": 0,
            "spilled_slots": 0,
            "spill_frame_slots": 0,
            "const_folded_slots": 0,
            "fused_cond_slots": 0,
            "dead_slots": 0,
            "tactic": "by sorry"
        }"#;
        let err = parse_regalloc_alloc_map_data_only(bad_unknown)
            .expect_err("unknown field / tactic smuggling must fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");

        let bad_dup = r#"{
            "schema": "noble-regalloc-map/v1",
            "schema": "noble-regalloc-map/v1"
        }"#;
        let err_dup = parse_regalloc_alloc_map_data_only(bad_dup)
            .expect_err("duplicate JSON keys must fail closed");
        assert_eq!(err_dup.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    #[test]
    fn regalloc_alloc_map_rejects_color_collision_and_missing_callee_save() {
        let ssa_src = r#"
fn cap_attenuate_test(%rights: i64, %mask: i64, %a2: i64, %a3: i64) -> i64 {
  %c1f = const 31
  %m = i64.and %mask, %c1f
  %r = i64.and %rights, %m
  %mix = i64.xor %a2, %a3
  %c0 = const 0
  %z = i64.and %mix, %c0
  %out = i64.or %r, %z
  ret %out
}
"#;
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let parsed = parse_store_world_ssa(ssa_src, &reg).expect("parse ssa");
        let n = parsed.num_slots();

        // Missing callee-saved `rbx` from `callee_saved_pushed`
        let mut slots = Vec::new();
        let regs = ["r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15"];
        let mut r_idx = 0usize;
        let mut reg_cnt = 0usize;
        let mut const_cnt = 0usize;
        for s in 0..n {
            if s == 4 {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Const { value: 31 },
                });
                const_cnt += 1;
            } else if s == 8 {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Const { value: 0 },
                });
                const_cnt += 1;
            } else {
                slots.push(RegallocAllocSlotEntry {
                    slot: s,
                    location: RegallocAllocSlotLoc::Reg {
                        reg: regs[r_idx].to_string(),
                    },
                });
                r_idx += 1;
                reg_cnt += 1;
            }
        }
        let bad_missing_cs = RegallocAllocMapInput {
            schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
            fn_name: parsed.fn_name().to_string(),
            ssa_blake3: parsed.ssa_blake3().to_string(),
            num_slots: n,
            ret_slot: parsed.ret_slot(),
            slot_locations: slots.clone(),
            callee_saved_pushed: vec![], // missing rbx, r12, ...
            frame_bytes: 0,
            static_stack_bound_bytes: 0,
            reg_pool: ALLOCATABLE_REG_NAMES
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            regs_allocated: reg_cnt,
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: const_cnt,
            fused_cond_slots: 0,
            dead_slots: 0,
        };
        let err = validate_and_build_consumer_plan_and_prog(&parsed, &bad_missing_cs)
            .expect_err("missing callee-saved register must fail closed");
        assert_eq!(err.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");

        // Color collision: slot 1 also assigned `r8`
        let mut collided = bad_missing_cs;
        collided.callee_saved_pushed = vec![
            "rbx".to_string(),
            "r12".to_string(),
            "r13".to_string(),
            "r14".to_string(),
            "r15".to_string(),
        ];
        collided.static_stack_bound_bytes = 40;
        collided.slot_locations[1].location = RegallocAllocSlotLoc::Reg {
            reg: "r8".to_string(),
        };
        let err_col = validate_and_build_consumer_plan_and_prog(&parsed, &collided)
            .expect_err("register-color collision must fail closed");
        assert_eq!(err_col.code, "E_PCC_REGALLOC_ALLOC_MAP_INVALID");
    }

    #[test]
    fn regalloc_rogue_olean_in_olean_dir_fails_closed_and_never_enters_lean_path() {
        let sandbox = LeanSandbox::create("regalloc").expect("create sandbox");
        let caller_olean_dir = sandbox.root.join("caller_untrusted_oleans");
        fs::create_dir_all(&caller_olean_dir).expect("mkdir caller_olean_dir");
        fs::write(
            caller_olean_dir.join("X86_64RegAllocSem.olean"),
            b"ROGUE_STALE_OLEAN_PAYLOAD",
        )
        .expect("write rogue olean");
        fs::write(
            caller_olean_dir.join("RogueShadow.olean"),
            b"ROGUE_SHADOW_PAYLOAD",
        )
        .expect("write rogue shadow");

        // (a) Unauthenticated cached `.olean` without pin MUST fail closed!
        let err_unpinned = prepare_staged_regalloc_base_olean(
            b"-- sem",
            Path::new("/nonexistent/lean"),
            Some(&caller_olean_dir),
            &sandbox,
            10_000,
            &LeanTrustOptions::default(),
        )
        .expect_err("unauthenticated X86_64RegAllocSem.olean must fail closed");
        assert_eq!(err_unpinned.code, "E_RELEASE_BASE_UNAUTHENTICATED");

        // (b) Wrong pin MUST fail closed (using a fresh sandbox so staging dir is empty)!
        let sandbox_b = LeanSandbox::create("regalloc").expect("sandbox_b");
        let mut wrong_pin_trust = LeanTrustOptions::default();
        wrong_pin_trust
            .expected_olean_blake3
            .insert("X86_64RegAllocSem".to_string(), "0".repeat(64));
        let err_wrong_pin = prepare_staged_regalloc_base_olean(
            b"-- sem",
            Path::new("/nonexistent/lean"),
            Some(&caller_olean_dir),
            &sandbox_b,
            10_000,
            &wrong_pin_trust,
        )
        .expect_err("mismatched X86_64RegAllocSem.olean pin must fail closed");
        assert_eq!(err_wrong_pin.code, "E_RELEASE_BASE_TAMPERED");

        // (c) `LEAN_PATH` strictly contains `[out_olean, staged_base]` and NEVER raw `caller_olean_dir`.
        let paths = build_regalloc_lean_paths(&sandbox.out_olean, &sandbox.staged_base);
        assert_eq!(paths[0], sandbox.out_olean.as_path());
        assert_eq!(paths[1], sandbox.staged_base.as_path());
        assert_ne!(paths[0], caller_olean_dir.as_path());
        assert_ne!(paths[1], caller_olean_dir.as_path());
        assert!(!sandbox.staged_base.join("RogueShadow.olean").exists());
    }

    #[test]
    fn regalloc_trust_model_downgrades_on_any_override_or_unpinned_flag() {
        let pinned_sha = PINNED_LEAN_435_BINARY_SHA256;
        assert_eq!(
            compute_regalloc_trust_model(true, true, &LeanTrustOptions::default(), pinned_sha),
            RELEASE_TRUST_MODEL
        );
        let with_lean_override = LeanTrustOptions {
            expected_lean_sha256: Some(pinned_sha.to_string()),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_regalloc_trust_model(true, true, &with_lean_override, pinned_sha),
            "unpinned-dev"
        );
        let with_lib_override = LeanTrustOptions {
            expected_libleanshared_sha256: Some("0".repeat(64)),
            ..LeanTrustOptions::default()
        };
        assert_eq!(
            compute_regalloc_trust_model(true, true, &with_lib_override, pinned_sha),
            "unpinned-dev"
        );
    }

    #[test]
    fn regalloc_linked_semantics_and_closure_pins_match_disk() {
        use crate::release::custody::{
            SourceSnapshot, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED,
        };

        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let (actual_sem, _) = read_and_hash_regalloc_linked_semantics(&proof_dir)
            .expect("read 12-module X86_64RegAllocLinkedSem closure");
        assert_eq!(
            actual_sem, PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3,
            "PINNED_REGALLOC_LINKED_SEMANTICS_BLAKE3 mismatch: got `{actual_sem}`"
        );

        let sandbox = LeanSandbox::create("regalloc").expect("sandbox");
        let snap = SourceSnapshot::materialize_approved_closure(
            &sandbox.root.join("snap_linked"),
            ApprovedSourceClosure::StoreWorldRegallocLinked,
            &proof_dir,
        )
        .expect("materialize StoreWorldRegallocLinked source closure");
        assert_eq!(
            snap.source_closure_blake3_hex(),
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED
        );
    }

    /// Build a minimal loader-valid `ET_DYN` ELF64 `.so` defining dynamic symbol `sym_name`
    /// pointing at exact `text_bytes` (for testing exact trailing/tampered ELF byte checks).
    fn build_test_dynamic_symbol_elf(sym_name: &str, text_bytes: &[u8]) -> Vec<u8> {
        let text_vaddr: u64 = 0x1000;
        let text_off: usize = 0x1000;

        let mut dynstr = vec![0u8];
        let sym_name_off = dynstr.len() as u32;
        dynstr.extend_from_slice(sym_name.as_bytes());
        dynstr.push(0);

        let mut dynsym = vec![0u8; 48];
        dynsym[24..28].copy_from_slice(&sym_name_off.to_le_bytes());
        dynsym[28] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        dynsym[29] = 0;
        dynsym[30..32].copy_from_slice(&3u16.to_le_bytes()); // section 3 = .text
        dynsym[32..40].copy_from_slice(&text_vaddr.to_le_bytes());
        dynsym[40..48].copy_from_slice(&(text_bytes.len() as u64).to_le_bytes());

        let dynsym_off: usize = 0x200;
        let hash_off: usize = 0x240;
        let dynstr_off: usize = 0x280;
        let dynamic_off: usize = 0x300;
        let mut sysv_hash = Vec::with_capacity(20);
        for word in [1u32, 2u32, 1u32, 0u32, 0u32] {
            sysv_hash.extend_from_slice(&word.to_le_bytes());
        }
        let mut dyn_bytes = Vec::new();
        for (tag, val) in [
            (4u64, hash_off as u64),
            (6u64, dynsym_off as u64),
            (5u64, dynstr_off as u64),
            (10u64, dynstr.len() as u64),
            (11u64, 24u64),
            (0u64, 0u64),
        ] {
            dyn_bytes.extend_from_slice(&tag.to_le_bytes());
            dyn_bytes.extend_from_slice(&val.to_le_bytes());
        }

        let mut shstrtab = vec![0u8];
        let mut add_shstr = |s: &str| -> u32 {
            let o = shstrtab.len() as u32;
            shstrtab.extend_from_slice(s.as_bytes());
            shstrtab.push(0);
            o
        };
        let sh_dynsym_name = add_shstr(".dynsym");
        let sh_dynstr_name = add_shstr(".dynstr");
        let sh_text_name = add_shstr(".text");
        let sh_dynamic_name = add_shstr(".dynamic");
        let sh_shstrtab_name = add_shstr(".shstrtab");

        let shstrtab_off = (text_off + text_bytes.len() + 15) & !15;
        let shoff = (shstrtab_off + shstrtab.len() + 15) & !15;
        let num_shdrs = 6usize;
        let mut elf = vec![0u8; shoff + num_shdrs * 64];

        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 2; // ELFCLASS64
        elf[5] = 1; // ELFDATA2LSB
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        elf[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf[56..58].copy_from_slice(&4u16.to_le_bytes());
        elf[58..60].copy_from_slice(&64u16.to_le_bytes());
        elf[60..62].copy_from_slice(&(num_shdrs as u16).to_le_bytes());
        elf[62..64].copy_from_slice(&5u16.to_le_bytes());

        let phdrs = [
            (1u32, 4u32, 0u64, 0u64, 0x400u64, 0x400u64, 0x1000u64),
            (
                1u32,
                5u32, // PF_R | PF_X
                text_off as u64,
                text_vaddr,
                text_bytes.len() as u64,
                text_bytes.len() as u64,
                0x1000u64,
            ),
            (
                2u32,
                4u32,
                dynamic_off as u64,
                dynamic_off as u64,
                dyn_bytes.len() as u64,
                dyn_bytes.len() as u64,
                8u64,
            ),
            (0x6474e551u32, 6u32, 0u64, 0u64, 0u64, 0u64, 0x10u64),
        ];
        for (i, (pt, pf, off, va, fsz, msz, align)) in phdrs.into_iter().enumerate() {
            let b = 64 + i * 56;
            elf[b..b + 4].copy_from_slice(&pt.to_le_bytes());
            elf[b + 4..b + 8].copy_from_slice(&pf.to_le_bytes());
            elf[b + 8..b + 16].copy_from_slice(&off.to_le_bytes());
            elf[b + 16..b + 24].copy_from_slice(&va.to_le_bytes());
            elf[b + 24..b + 32].copy_from_slice(&va.to_le_bytes());
            elf[b + 32..b + 40].copy_from_slice(&fsz.to_le_bytes());
            elf[b + 40..b + 48].copy_from_slice(&msz.to_le_bytes());
            elf[b + 48..b + 56].copy_from_slice(&align.to_le_bytes());
        }

        elf[dynsym_off..dynsym_off + dynsym.len()].copy_from_slice(&dynsym);
        elf[hash_off..hash_off + sysv_hash.len()].copy_from_slice(&sysv_hash);
        elf[dynstr_off..dynstr_off + dynstr.len()].copy_from_slice(&dynstr);
        elf[dynamic_off..dynamic_off + dyn_bytes.len()].copy_from_slice(&dyn_bytes);
        elf[text_off..text_off + text_bytes.len()].copy_from_slice(text_bytes);
        elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(&shstrtab);

        let write_shdr = |elf: &mut [u8],
                          idx: usize,
                          sh_name: u32,
                          sh_type: u32,
                          sh_flags: u64,
                          sh_addr: u64,
                          sh_offset: u64,
                          sh_size: u64,
                          sh_link: u32,
                          sh_info: u32,
                          sh_addralign: u64,
                          sh_entsize: u64| {
            let b = shoff + idx * 64;
            elf[b..b + 4].copy_from_slice(&sh_name.to_le_bytes());
            elf[b + 4..b + 8].copy_from_slice(&sh_type.to_le_bytes());
            elf[b + 8..b + 16].copy_from_slice(&sh_flags.to_le_bytes());
            elf[b + 16..b + 24].copy_from_slice(&sh_addr.to_le_bytes());
            elf[b + 24..b + 32].copy_from_slice(&sh_offset.to_le_bytes());
            elf[b + 32..b + 40].copy_from_slice(&sh_size.to_le_bytes());
            elf[b + 40..b + 44].copy_from_slice(&sh_link.to_le_bytes());
            elf[b + 44..b + 48].copy_from_slice(&sh_info.to_le_bytes());
            elf[b + 48..b + 56].copy_from_slice(&sh_addralign.to_le_bytes());
            elf[b + 56..b + 64].copy_from_slice(&sh_entsize.to_le_bytes());
        };
        write_shdr(
            &mut elf,
            1,
            sh_dynsym_name,
            11,
            0x2,
            dynsym_off as u64,
            dynsym_off as u64,
            dynsym.len() as u64,
            2,
            1,
            8,
            24,
        );
        write_shdr(
            &mut elf,
            2,
            sh_dynstr_name,
            3,
            0x2,
            dynstr_off as u64,
            dynstr_off as u64,
            dynstr.len() as u64,
            0,
            0,
            1,
            0,
        );
        write_shdr(
            &mut elf,
            3,
            sh_text_name,
            1,
            0x6,
            text_vaddr,
            text_off as u64,
            text_bytes.len() as u64,
            0,
            0,
            16,
            0,
        );
        write_shdr(
            &mut elf,
            4,
            sh_dynamic_name,
            6,
            0x2,
            dynamic_off as u64,
            dynamic_off as u64,
            dyn_bytes.len() as u64,
            2,
            0,
            8,
            16,
        );
        write_shdr(
            &mut elf,
            5,
            sh_shstrtab_name,
            3,
            0,
            0,
            shstrtab_off as u64,
            shstrtab.len() as u64,
            0,
            0,
            1,
            0,
        );
        elf
    }

    fn shared_regalloc_linked_base_olean_dir() -> PathBuf {
        use noble_pcc::pcc_elf::DEFAULT_LEAN_BIN;
        use crate::release::custody::{AdmittedBaseClosure, SourceSnapshot};
        use std::sync::OnceLock;

        static SHARED_DIR: OnceLock<PathBuf> = OnceLock::new();
        SHARED_DIR
            .get_or_init(|| {
                let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("../../verification/gpu-lower/proofs");
                if let Ok(env_dir) = std::env::var("NOBLE_TEST_REGALLOC_LINKED_OLEAN_DIR") {
                    let p = PathBuf::from(env_dir);
                    if REGALLOC_LINKED_LEAN_MODULES
                        .iter()
                        .all(|m| p.join(format!("{m}.olean")).exists())
                    {
                        return p;
                    }
                }
                let root = std::env::temp_dir().join(format!(
                    "noble-pcc-regalloc-linked-shared-base-{}",
                    std::process::id()
                ));
                let _ = fs::remove_dir_all(&root);
                fs::create_dir_all(&root).expect("mkdir shared base root");
                let tc = PinnedToolchain::verify(
                    Path::new(DEFAULT_LEAN_BIN),
                    &LeanTrustOptions::default(),
                )
                .expect("pinned Lean 4.35 triple-kernel toolchain must verify");
                let snap = SourceSnapshot::materialize_approved_closure(
                    &root.join("snap"),
                    ApprovedSourceClosure::StoreWorldRegallocLinked,
                    &proof_dir,
                )
                .expect("materialize StoreWorldRegallocLinked closure");
                let built = AdmittedBaseClosure::compile_from_snapshot(
                    &tc,
                    &snap,
                    &root.join("work"),
                    &root.join("staged"),
                    ApprovedSourceClosure::StoreWorldRegallocLinked.ordered_modules(),
                    360_000,
                )
                .expect("cold-build 12-module X86_64RegAllocLinkedSem closure");
                let out_dir = root.join("oleans");
                fs::create_dir_all(&out_dir).expect("mkdir shared oleans");
                for m in ApprovedSourceClosure::StoreWorldRegallocLinked.ordered_modules() {
                    fs::copy(
                        built.staged_base_dir().join(format!("{m}.olean")),
                        out_dir.join(format!("{m}.olean")),
                    )
                    .expect("copy built olean");
                }
                out_dir
            })
            .clone()
    }

    fn resolve_untrusted_noble_lower_bin_for_test() -> PathBuf {
        use std::sync::OnceLock;

        static LOWER_BIN: OnceLock<PathBuf> = OnceLock::new();
        LOWER_BIN
            .get_or_init(|| {
                if let Ok(env_bin) = std::env::var("NOBLE_LOWER_BIN") {
                    let p = PathBuf::from(env_bin);
                    if p.is_file() {
                        return p;
                    }
                }
                // Check sibling target profile directory first (fast path when built).
                if let Ok(exe) = std::env::current_exe() {
                    if let Some(profile_dir) = exe.parent().and_then(Path::parent) {
                        let candidate = profile_dir.join("noble-lower");
                        if candidate.is_file() {
                            return candidate;
                        }
                    }
                }
                // Build into a separate temp target-dir so outer `cargo test` NEVER deadlocks on `target/.cargo-lock`!
                let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
                let separate_target = std::env::temp_dir().join(format!(
                    "noble-pcc-test-untrusted-lower-target-{}",
                    std::process::id()
                ));
                let cargo_bin = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
                let status = Command::new(&cargo_bin)
                    .current_dir(&repo_root)
                    .args([
                        "build",
                        "--locked",
                        "--package",
                        "noble-lower",
                        "--bin",
                        "noble-lower",
                        "--target-dir",
                    ])
                    .arg(&separate_target)
                    .status()
                    .expect("spawn cargo build --bin noble-lower");
                assert!(
                    status.success(),
                    "failed building untrusted noble-lower test fixture binary"
                );
                let built = separate_target.join("debug").join("noble-lower");
                assert!(built.is_file(), "missing built noble-lower at {}", built.display());
                built
            })
            .clone()
    }

    fn compile_and_certify_sw_child_into_store(
        lower_bin: &Path,
        ssa_path: &Path,
        work_dir: &Path,
        label: &str,
        store_dir: &Path,
        prior_dest_pin: &str,
        base_olean_dir: &Path,
    ) -> (String, String) {
        use noble_pcc::pcc_elf::DEFAULT_LEAN_BIN;
        use crate::pcc_store_world_cli::{
            run_verify_store_world_pcc_with_registration, StoreWorldVerifySpec,
            VerifyStoreWorldPccArgs,
        };

        let elf_path = work_dir.join(format!("{label}.so"));
        let witness_path = work_dir.join(format!("{label}.witness.json"));
        let out = Command::new(lower_bin)
            .args(["compile-store-world", "--ssa"])
            .arg(ssa_path)
            .arg("--out-elf")
            .arg(&elf_path)
            .arg("--out-witness")
            .arg(&witness_path)
            .output()
            .expect("spawn noble-lower compile-store-world");
        assert!(
            out.status.success(),
            "noble-lower compile-store-world failed for {label}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );

        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let (receipt, reg_opt) =
            run_verify_store_world_pcc_with_registration(&VerifyStoreWorldPccArgs {
                spec: StoreWorldVerifySpec::SsaFile(ssa_path.to_path_buf()),
                elf_path,
                witness_path,
                elf_symbol: None,
                vaddr: None,
                proof_dir,
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                olean_dir: Some(base_olean_dir.to_path_buf()),
                certified_base_cache: None,
                callee_store: None,
                expected_callee_store_blake3: None,
                require_pinned_store: false,
                allow_unpinned_callee_store: false,
                register_store: Some(store_dir.to_path_buf()),
                expected_dest_store_blake3: Some(prior_dest_pin.to_string()),
                write_builtin_manifest: None,
                expected_builtin_sw_manifest_blake3: None,
                independent_kernel: true,
                timeout_ms: 300_000,
                trust: LeanTrustOptions::default(),
            })
            .expect("triple-kernel certify & register StoreWorld child");
        assert!(receipt.verified);
        assert_eq!(receipt.trust_model, RELEASE_TRUST_MODEL);
        let reg = reg_opt.expect("registration receipt");
        (reg.raw_text_blake3, reg.store_index_blake3)
    }

    fn revalidate_linked_release_receipt(
        receipt: &VerifyStoreWorldRegallocPccReceipt,
        release_receipt: &ReleaseReceipt,
        ssa_blake3: &str,
        alloc_map_blake3: &str,
        elf_text_bytes: &[u8],
        callee_count: usize,
    ) {
        use crate::release::check::{decode_hex_32, Subject};
        use crate::release::custody::PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED;
        use crate::release::receipt::{ReleasePolicy, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA};

        assert_eq!(release_receipt.schema(), RELEASE_RECEIPT_SCHEMA);
        assert_eq!(release_receipt.subject_kind(), "store_world_regalloc_linked");
        assert_eq!(release_receipt.trust_model(), RELEASE_TRUST_MODEL);
        assert!(release_receipt.con_ron_declarations_checked() > 0);

        let expected_artifact = *blake3::hash(elf_text_bytes).as_bytes();
        let subject = Subject::StoreWorldRegallocLinked {
            fn_name: receipt.fn_name.clone(),
            ssa_blake3: decode_hex_32(ssa_blake3, "ssa_blake3").expect("ssa hex"),
            alloc_map_blake3: decode_hex_32(alloc_map_blake3, "alloc_map_blake3")
                .expect("alloc_map hex"),
            elf_text_blake3: expected_artifact,
            stmt_blake3: decode_hex_32(&receipt.stmt_blake3, "stmt_blake3").expect("stmt hex"),
            callee_count,
        };
        let closure_b3 = decode_hex_32(
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED,
            "source_closure",
        )
        .expect("closure hex");
        let expected_claim_id = subject.claim_id(&closure_b3);

        let json = serde_json::to_string_pretty(release_receipt).expect("serialize ReleaseReceipt");
        let untrusted: UntrustedReceipt =
            serde_json::from_str(&json).expect("deserialize UntrustedReceipt");
        let validated = untrusted
            .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
            .expect("ReleaseReceipt v2 revalidation MUST PASS against ReleasePolicy::pinned_435()");
        assert_eq!(validated.subject_kind(), "store_world_regalloc_linked");
        assert_eq!(validated.trust_model(), RELEASE_TRUST_MODEL);
        assert_eq!(validated.receipt_blake3(), release_receipt.receipt_blake3());

        // Also assert the outer `VerifyStoreWorldRegallocPccReceipt` carries and serializes the exact v2 `release_receipt`!
        assert_eq!(
            receipt.release_receipt.as_ref(),
            Some(release_receipt),
            "VerifyStoreWorldRegallocPccReceipt must expose live ReleaseReceipt on release certification"
        );
        let outer_json = serde_json::to_string_pretty(receipt).expect("serialize outer receipt");
        let outer_val: serde_json::Value =
            serde_json::from_str(&outer_json).expect("parse outer receipt JSON");
        let embedded_untrusted: UntrustedReceipt = serde_json::from_value(
            outer_val
                .get("release_receipt")
                .cloned()
                .expect("serialized VerifyStoreWorldRegallocPccReceipt MUST include release_receipt"),
        )
        .expect("deserialize embedded release_receipt as UntrustedReceipt");
        let embedded_validated = embedded_untrusted
            .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
            .expect("embedded serialized release_receipt MUST revalidate against ReleasePolicy::pinned_435()");
        assert_eq!(
            embedded_validated.receipt_blake3(),
            release_receipt.receipt_blake3()
        );
    }

    fn resolve_noble_pcc_bin_for_test() -> PathBuf {
        use std::sync::OnceLock;

        static PCC_BIN: OnceLock<PathBuf> = OnceLock::new();
        PCC_BIN
            .get_or_init(|| {
                if let Ok(env_bin) = std::env::var("NOBLE_PCC_LEGACY_BIN") {
                    let p = PathBuf::from(env_bin);
                    if p.is_file() {
                        return p;
                    }
                }
                // Build into a separate temp target-dir so outer `cargo test` NEVER deadlocks on
                // `target/.cargo-lock` AND always compiles the current workspace source!
                let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
                let separate_target = std::env::temp_dir().join(format!(
                    "noble-pcc-legacy-test-self-bin-target-{}",
                    std::process::id()
                ));
                let cargo_bin = std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string());
                let status = Command::new(&cargo_bin)
                    .current_dir(&repo_root)
                    .args([
                        "build",
                        "--locked",
                        "--package",
                        "noble-pcc-legacy",
                        "--bin",
                        "noble-pcc-legacy",
                        "--target-dir",
                    ])
                    .arg(&separate_target)
                    .status()
                    .expect("spawn cargo build --bin noble-pcc-legacy");
                assert!(
                    status.success(),
                    "failed building noble-pcc-legacy CLI binary for serialized JSON revalidation test"
                );
                let built = separate_target.join("debug").join("noble-pcc-legacy");
                assert!(built.is_file(), "missing built noble-pcc-legacy at {}", built.display());
                built
            })
            .clone()
    }

    #[test]
    fn regalloc_receipt_omits_release_receipt_when_none() {
        let dev_receipt = VerifyStoreWorldRegallocPccReceipt {
            schema: PCC_REGALLOC_RECEIPT_SCHEMA.to_string(),
            status: "verified".to_string(),
            verified: true,
            verification_scope: REGALLOC_VERIFICATION_SCOPE_LINKED.to_string(),
            semantic_depth: REGALLOC_SEMANTIC_DEPTH_SOURCE_REFINEMENT.to_string(),
            source_equivalence_verified: true,
            access_safety_verified: true,
            entry_pre_inhabited: true,
            entry_pre_inhabited_verified: true,
            release_eligible: false,
            trust_model: "lean4.35-only".to_string(),
            fn_name: "demo".to_string(),
            elf_symbol: "demo".to_string(),
            ssa_blake3: "0".repeat(64),
            alloc_map_blake3: "1".repeat(64),
            caller_text_len: 16,
            whole_linked_text_len: 16,
            elf_text_len: 16,
            elf_text_blake3: "2".repeat(64),
            raw_text_blake3: "3".repeat(64),
            stmt_blake3: "4".repeat(64),
            semantics_blake3: "5".repeat(64),
            lean_module: "NoblePccRegAllocLinked_0000000000000000".to_string(),
            compact_num_slots: 4,
            compact_ret_slot: 0,
            frame_bytes: 0,
            static_stack_bound_bytes: 8,
            callee_count: 0,
            callee_saved_pushed: Vec::new(),
            callee_store_blake3: None,
            lean_binary_sha256: "6".repeat(64),
            lean_ms: 1,
            axioms: Vec::new(),
            independent_kernel_recheck: None,
            release_receipt_blake3: None,
            release_receipt: None,
        };
        let json = serde_json::to_string_pretty(&dev_receipt).expect("serialize dev receipt");
        let val: serde_json::Value = serde_json::from_str(&json).expect("parse dev receipt JSON");
        assert!(
            val.get("release_receipt").is_none(),
            "non-release VerifyStoreWorldRegallocPccReceipt MUST omit release_receipt"
        );
        assert!(val.get("release_receipt_blake3").is_none());
    }

    #[test]
    fn regalloc_leaf_and_linked_semantic_depth_labels_are_not_interchangeable() {
        assert_ne!(
            REGALLOC_SEMANTIC_DEPTH_LOWERED_EXECUTION,
            REGALLOC_SEMANTIC_DEPTH_SOURCE_REFINEMENT
        );
        let json = serde_json::json!({
            "scope": REGALLOC_VERIFICATION_SCOPE_LEAF,
            "depth": REGALLOC_SEMANTIC_DEPTH_LOWERED_EXECUTION,
            "source_equivalence_verified": false,
            "access_safety_verified": false,
            "release_eligible": false,
            "diagnostic": E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED,
        });
        assert_eq!(json["source_equivalence_verified"], serde_json::json!(false));
        assert_eq!(json["access_safety_verified"], serde_json::json!(false));
        assert_eq!(json["release_eligible"], serde_json::json!(false));
        assert!(leaf_release_unsupported_message().contains("evalStoreWorldProg"));
        assert!(leaf_release_unsupported_message().contains("checkSWEntryPreSat"));
    }

    /// Release custody on the leaf route MUST fail closed with the exact diagnostic instead of
    /// minting a receipt that implies source equivalence, access safety and entry non-vacuity.
    /// This stops before any Lean execution; only pinned toolchain/filesystem inputs are needed.
    #[test]
    #[ignore = "requires the pinned Nix Lean 4.35 release toolchain for release-custody classification"]
    fn leaf_release_custody_is_refused_before_certification() {
        use noble_pcc::pcc_elf::DEFAULT_LEAN_BIN;
        use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let sandbox = LeanSandbox::create("regalloc").expect("sandbox");
        let ssa_src = "fn regalloc_release_probe(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {\n\
                       %out = i64.add %a, %b\n\
                       ret %out\n\
                     }\n";
        let parsed = parse_store_world_ssa(
            ssa_src,
            &CalleeRegistry::with_builtin_proved_kernels(),
        )
        .expect("parse leaf release probe");
        let map = RegallocAllocMapInput {
            schema: REGALLOC_ALLOC_MAP_SCHEMA.to_string(),
            fn_name: parsed.fn_name().to_string(),
            ssa_blake3: parsed.ssa_blake3().to_string(),
            num_slots: parsed.num_slots(),
            ret_slot: parsed.ret_slot(),
            slot_locations: ["r8", "r9", "r10", "r11", "rbx"]
                .into_iter()
                .enumerate()
                .map(|(slot, reg)| RegallocAllocSlotEntry {
                    slot,
                    location: RegallocAllocSlotLoc::Reg { reg: reg.to_string() },
                })
                .collect(),
            callee_saved_pushed: vec!["rbx".to_string()],
            frame_bytes: 0,
            static_stack_bound_bytes: 8,
            reg_pool: ["r8", "r9", "r10", "r11", "rbx", "r12", "r13", "r14", "r15"]
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            regs_allocated: parsed.num_slots(),
            spilled_slots: 0,
            spill_frame_slots: 0,
            const_folded_slots: 0,
            fused_cond_slots: 0,
            dead_slots: 0,
        };
        let ssa_path = sandbox.root.join("leaf_release_probe.nssa");
        let elf_path = sandbox.root.join("leaf_release_probe.so");
        let map_path = sandbox.root.join("leaf_release_probe.map.json");
        fs::write(&ssa_path, ssa_src).expect("write ssa");
        fs::write(
            &elf_path,
            build_test_dynamic_symbol_elf("regalloc_release_probe", &[0x48, 0x31, 0xC0, 0xC3]),
        )
        .expect("write elf");
        fs::write(
            &map_path,
            serde_json::to_vec_pretty(&map).expect("serialize alloc map"),
        )
        .expect("write alloc map");

        let err = run_verify_store_world_regalloc_pcc_with_release_receipt(
            &VerifyStoreWorldRegallocPccArgs {
                ssa_path,
                elf_path,
                alloc_map_path: map_path,
                out_lean: None,
                elf_symbol: None,
                callee_store: None,
                expected_callee_store_blake3: None,
                require_pinned_store: false,
                proof_dir,
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                olean_dir: None,
                independent_kernel: true,
                timeout_ms: 60_000,
                trust: LeanTrustOptions::default(),
            },
        )
        .expect_err("leaf release custody MUST be refused");
        assert_eq!(err.code, E_PCC_REGALLOC_LEAF_RELEASE_UNSUPPORTED, "err={err:?}");
        assert!(err.message.contains("source equivalence"));
        assert!(err.message.contains("access safety"));
        assert!(err.message.contains("inhabited"));
    }

    #[test]
    fn regalloc_sw_import_id_derivation_is_deterministic_alpha_invariant_and_domain_separated() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src_a = include_str!("../../../kernels/nssa2/kv_slot_commit.nssa");
        let src_b = src_a
            .replace("fn kv_slot_commit", "fn kv_slot_commit_alpha_renamed")
            .replace("%slot", "%buf_s")
            .replace("%delta", "%inc_d");
        let prog_a = parse_store_world_ssa(src_a, &reg).expect("parse a");
        let prog_b = parse_store_world_ssa(&src_b, &reg).expect("parse b");

        let (id_a, contract_a, effects_a) =
            derive_canonical_sw_import_id_for_program(&prog_a).expect("derive a");
        let (id_b, _, _) = derive_canonical_sw_import_id_for_program(&prog_b).expect("derive b");
        assert_eq!(
            id_a, id_b,
            "canonical SwImportId MUST be alpha-invariant to function and variable renaming"
        );
        assert_ne!(
            id_a.to_hex(),
            prog_a.ssa_blake3(),
            "SwImportId MUST be domain-separated from v1 ssa_blake3"
        );

        let mut catalog = ExactImportCatalog::new();
        catalog
            .register("kv_slot_commit", &prog_a, contract_a, effects_a)
            .expect("register");
        let fake_raw = Blake3Hex::parse(&"ab".repeat(32)).expect("hex");
        catalog.record_legacy_wrong_domain_hash(fake_raw.clone(), "raw_text_blake3");
        assert!(catalog.resolve_selector(&id_a.to_hex()).is_ok());
        let err_wrong_domain = catalog
            .resolve_selector(fake_raw.as_str())
            .expect_err("raw_text_blake3 MUST be rejected in SwImportId domain");
        assert!(
            err_wrong_domain.to_string().contains("forbidden domain"),
            "unexpected error: {err_wrong_domain}"
        );
    }

    #[test]
    fn step2_permit_aware_sw_import_role_policy_derivation_and_os_roles_integration() {
        use noble_ssa::nssa_store_world_ir::CodeBodySubrange;
        use noble_ssa::os_roles::{
            check_os_node, ArenaSubregion, ArenaSubregionKind, CheckedNodeRoleKind,
            EventDispatchSpec, MailboxWordInvariant, NodeRole, ParamRole, PermitKind,
            ProfileNodeRule, ProtectedRegionSpec, SuccessPredicate, E_OS_FORGED_PERMIT,
            E_OS_PERMIT_REQUEST_MISMATCH,
        };
        use noble_ssa::pcc_ssa::bytes_to_hex;

        let reg = CalleeRegistry::with_builtin_proved_kernels();

        let cap_spec = ProtectedRegionSpec {
            region_id: "cap_arena".to_string(),
            authority_id: "cap_arena_authority".to_string(),
            byte_len: 2048,
            writable: true,
        };
        let nvme_spec = ProtectedRegionSpec {
            region_id: "nvme_state".to_string(),
            authority_id: "nvme_queue_authority".to_string(),
            byte_len: 4096,
            writable: true,
        };

        // 1. Authority primitive (`cap_arena`), plus alpha-renamed copy to verify alpha-invariance.
        let cap_src = r#"
@pre writable_const 0 2048
@pre writable_const 1 128
fn os_cap_arena_leaf(buf.u8 %arena, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %w = buf.load.u64 %arena, %c0
  %sch = buf.load.u64 %io, 16
  ret %c0
}
"#;
        let cap_src_renamed = cap_src
            .replace("fn os_cap_arena_leaf", "fn cap_leaf_renamed_alpha")
            .replace("%arena", "%a_buf")
            .replace("%io", "%m_buf")
            .replace("%op", "%cmd_op");
        let cap_prog = parse_store_world_ssa(cap_src, &reg).expect("parse cap");
        let cap_prog_renamed =
            parse_store_world_ssa(&cap_src_renamed, &reg).expect("parse cap renamed");

        let cap_binding = SwImportRoleBinding {
            spec_id_override: None,
            contract_name: Some("os.cap_arena.check_op2_permit_producer".to_string()),
            param_kinds_override: Some(vec![
                ParamContractKind::ProtectedRegion(cap_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ]),
            produces_permit: PermitProductionSpec::ReturnValue {
                authority_id: "cap_arena_authority".to_string(),
                permit_kind: PermitKind::CapabilityGrant,
                success_pred: SuccessPredicate::ReturnEqZero,
                required_op_const: Some((2, 2)),
                required_mailbox_consts: vec![
                    MailboxWordInvariant::exact(1, 16, 5),
                    MailboxWordInvariant::in_range(1, 24, 1, 2),
                ],
                bound_request_arg_indices: vec![1],
            },
            consumes_permit: None,
            owned_effects: OwnedEffectSet {
                owned_regions: vec![cap_spec.clone()],
                allows_mmio_volatile: false,
                exported_permits: vec![PermitKind::CapabilityGrant],
                consumed_permits: Vec::new(),
                required_authorities: vec!["cap_arena_authority".to_string()],
            },
        };

        let (cap_id, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_binding).expect("derive cap");
        let (cap_id_repeat, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_binding).expect("derive repeat");
        let (cap_id_renamed, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog_renamed, &cap_binding)
                .expect("derive alpha-renamed");
        let (cap_id_default, _, _) =
            derive_canonical_sw_import_id_for_program(&cap_prog).expect("derive default");

        // Deterministic, alpha-invariant, domain-separated, and distinct from default empty binding!
        assert_eq!(cap_id, cap_id_repeat, "permit-bearing SwImportId must be deterministic");
        assert_eq!(
            cap_id, cap_id_renamed,
            "permit-bearing SwImportId MUST be alpha-invariant to fn & var renaming"
        );
        assert_ne!(
            cap_id, cap_id_default,
            "permit-bearing SwImportId MUST differ from default empty-permit SwImportId"
        );
        assert_ne!(cap_id.to_hex(), cap_prog.ssa_blake3());

        // Sensitivity to `required_op_const`, `required_mailbox_consts`, and `bound_request_arg_indices`!
        let mut cap_diff_op = cap_binding.clone();
        if let PermitProductionSpec::ReturnValue {
            ref mut required_op_const,
            ..
        } = cap_diff_op.produces_permit
        {
            *required_op_const = Some((2, 1));
        }
        let (id_diff_op, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_diff_op).expect("diff op");
        assert_ne!(
            id_diff_op, cap_id,
            "SwImportId MUST change when required_op_const changes"
        );

        let mut cap_diff_bound = cap_binding.clone();
        if let PermitProductionSpec::ReturnValue {
            ref mut bound_request_arg_indices,
            ..
        } = cap_diff_bound.produces_permit
        {
            *bound_request_arg_indices = vec![1, 3];
        }
        let (id_diff_bound, _, _) =
            derive_sw_import_id_with_role_binding(&cap_prog, &cap_diff_bound)
                .expect("diff bound");
        assert_ne!(
            id_diff_bound, cap_id,
            "SwImportId MUST change when bound_request_arg_indices changes"
        );

        // 2. Arbitrary authenticated leaf role: one-shot NVMe boot-init leaf owning protected `nvme_state`.
        let boot_init_src = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_boot_init_leaf(buf.u8 %state, buf.u8 %io, %qsize: i64, %max_lba: i64) -> i64 {
  %c0 = const 0
  buf.store.u64 %state, 0, %qsize
  buf.store.u64 %state, 24, 1
  buf.store.u64 %state, 32, %max_lba
  ret %c0
}
"#;
        let boot_init_prog =
            parse_store_world_ssa(boot_init_src, &reg).expect("parse nvme boot_init leaf");
        let boot_init_binding = SwImportRoleBinding {
            spec_id_override: None,
            contract_name: Some("os.nvme.boot_init.event0_only".to_string()),
            param_kinds_override: Some(vec![
                ParamContractKind::ProtectedRegion(nvme_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::Scalar,
            ]),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
            owned_effects: OwnedEffectSet {
                owned_regions: vec![nvme_spec.clone()],
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: Vec::new(),
                required_authorities: vec!["nvme_queue_authority".to_string()],
            },
        };

        // 3. Permit-consuming NVMe queue sink (`consumes_permit` with non-empty `bound_request_arg_indices`).
        let nvme_src = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_queue_leaf(buf.u8 %state, buf.u8 %io, %sub_op: i64, %permit: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load.u64 %state, 8
  %nxt = i64.add %cur, 1
  buf.store.u64 %state, 8, %nxt
  buf.store.u64 %io, 112, %nxt
  ret %c0
}
"#;
        let nvme_prog = parse_store_world_ssa(nvme_src, &reg).expect("parse nvme queue");

        // Build strict consumer-owned `SwImportRolePolicy`!
        let mut role_policy = SwImportRolePolicy::strict();
        let bound_cap_id = role_policy
            .bind_program(&cap_prog, cap_binding)
            .expect("bind cap");
        assert_eq!(bound_cap_id, cap_id);

        let nvme_binding = SwImportRoleBinding {
            spec_id_override: None,
            contract_name: Some("os.nvme.queue.permit_consumer_arg3".to_string()),
            param_kinds_override: Some(vec![
                ParamContractKind::ProtectedRegion(nvme_spec.clone()),
                ParamContractKind::WritableBuffer { byte_len: 128 },
                ParamContractKind::Scalar,
                ParamContractKind::AffinePermit {
                    kind: PermitKind::CapabilityGrant,
                },
            ]),
            produces_permit: PermitProductionSpec::None,
            consumes_permit: Some(PermitConsumptionSpec {
                permit_arg_idx: 3,
                required_kind: PermitKind::CapabilityGrant,
                required_authority_id: "cap_arena_authority".to_string(),
                required_authority_import_id: Some(bound_cap_id),
                bound_request_arg_indices: vec![1],
            }),
            owned_effects: OwnedEffectSet {
                owned_regions: vec![nvme_spec.clone()],
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: vec![PermitKind::CapabilityGrant],
                required_authorities: vec!["cap_arena_authority".to_string()],
            },
        };
        let bound_nvme_id = role_policy
            .bind_program(&nvme_prog, nvme_binding)
            .expect("bind nvme");
        let bound_boot_id = role_policy
            .bind_program(&boot_init_prog, boot_init_binding)
            .expect("bind boot_init");

        // Populate a `StoreWorldCalleeStore` with all 3 callees and derive the single shared
        // `ExactImportCatalog` via `build_derived_sw_import_catalog`!
        let mk_rec = |prog: &StoreWorldSsaProgram, bytes: &[u8]| StoreWorldCalleeRecord {
            origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
                depth: prog.depth(),
                lean_module: format!("Mod_{}", prog.fn_name()),
                lean_callee_fn: format!("fn_{}", prog.fn_name()),
                lean_contract_theorem: format!("c_{}", prog.fn_name()),
                lean_frame_theorem: format!("f_{}", prog.fn_name()),
                lean_resource_theorem: format!("r_{}", prog.fn_name()),
                olean_dir: None,
                olean_blake3: None,
                callee_target_offsets: Vec::new(),
                parsed_prog: Box::new(prog.clone()),
            },
            program: format!("ssa:{}", prog.fn_name()),
            canonical_name: prog.fn_name().to_string(),
            depth: prog.depth(),
            arity: prog.arity(),
            frame_bytes: prog.frame_bytes(),
            static_stack_bytes: prog.static_stack_bound_bytes(),
            isa_required: prog.derived_isa_required(),
            ssa_blake3: Blake3Hex::parse(prog.ssa_blake3()).expect("ssa"),
            stmt_blake3: blake3::hash(prog.fn_name().as_bytes()).to_hex().to_string(),
            raw_text_blake3: Blake3Hex::parse(blake3::hash(bytes).to_hex().as_ref())
                .expect("raw"),
            text_blake3: Blake3Hex::parse(&hash_pcc_text_bytes(bytes)).expect("text"),
            text_bytes: bytes.to_vec(),
            text_hex: bytes_to_hex(bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: bytes.len() as u64,
            }],
            entry_pre: prog.entry_pre().clone(),
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            export_blake3: Some(
                blake3::hash(format!("export:{}", prog.fn_name()).as_bytes())
                    .to_hex()
                    .to_string(),
            ),
            semantics_closure_blake3: PINNED_STORE_WORLD_SEMANTICS_BLAKE3.to_string(),
            dependency_sw_hashes: Vec::new(),
        };

        let mut store = StoreWorldCalleeStore::default();
        store
            .register_record(mk_rec(&cap_prog, &[0x48, 0x31, 0xC0, 0xC3]))
            .expect("register cap");
        store
            .register_record(mk_rec(&nvme_prog, &[0xB8, 0x00, 0x00, 0x00, 0x00, 0xC3]))
            .expect("register nvme");
        store
            .register_record(mk_rec(&boot_init_prog, &[0x31, 0xC0, 0xC3]))
            .expect("register boot_init");

        // Strict policy with missing entry MUST fail closed!
        let incomplete_policy = SwImportRolePolicy::strict();
        let err_missing = build_derived_sw_import_catalog(&store, &incomplete_policy)
            .err()
            .expect("strict policy missing binding MUST fail closed");
        assert_eq!(err_missing.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH");

        let derived =
            build_derived_sw_import_catalog(&store, &role_policy).expect("derive catalog");
        assert_eq!(derived.catalog().len(), 3);
        assert_eq!(
            derived.records_for_import_id(&bound_cap_id).map(<[_]>::len),
            Some(1)
        );
        assert_eq!(
            derived
                .records_for_import_id(&bound_nvme_id)
                .map(<[_]>::len),
            Some(1)
        );
        assert_eq!(
            derived
                .records_for_import_id(&bound_boot_id)
                .map(<[_]>::len),
            Some(1)
        );

        // Integrate directly with `os_roles::check_os_node` using the EXACT SAME `derived.catalog()`!
        let root_rule = ProfileNodeRule {
            node_name: "os_step_root_nvme_auth_exec".to_string(),
            role: NodeRole::Root {
                entry_event_dispatch: EventDispatchSpec {
                    event_arg_idx: 2,
                    required_event_ids: vec![0, 3],
                },
                allowed_imports: vec![bound_cap_id, bound_nvme_id, bound_boot_id],
                required_services: vec![bound_cap_id, bound_nvme_id, bound_boot_id],
            },
            param_roles: vec![
                ParamRole::WorldArena {
                    len_bytes: 16384,
                    subregions: vec![
                        ArenaSubregion {
                            start_offset: 0,
                            len_bytes: 2048,
                            kind: ArenaSubregionKind::Protected(cap_spec),
                        },
                        ArenaSubregion {
                            start_offset: 8192,
                            len_bytes: 4096,
                            kind: ArenaSubregionKind::Protected(nvme_spec),
                        },
                    ],
                },
                ParamRole::ScratchBuffer {
                    len_bytes: 128,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };

        let root_src = format!(
            r#"
@pre writable_const 0 16384
@pre writable_const 1 128
fn os_step_root_nvme_auth_exec(buf.u8 %world, buf.u8 %io, %event: i64, %arg: i64) -> i64 {{
  %p_cap = i64.add %world, 0
  %p_nvme = i64.add %world, 8192
  let mut %ret = -2
  %is_ev0 = i64.eq %event, 0
  if %is_ev0 {{
    %bi_rc = call_sw @os_nvme_boot_init_leaf#{bound_boot_id}(%p_nvme, %io, 16, 2048)
    %m_rc = call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 1, 0)
    %ret = copy %m_rc
  }} else {{
    %is_ev3 = i64.eq %event, 3
    if %is_ev3 {{
      buf.store.u64 %io, 16, 5
      buf.store.u64 %io, 24, 2
      %permit = call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 2, 0)
      %ok = i64.eq %permit, 0
      if %ok {{
        %ret = call_sw @os_nvme_queue_leaf#{bound_nvme_id}(%p_nvme, %io, 1, %permit)
      }} else {{
        %ret = copy %permit
      }}
    }} else {{
    }}
  }}
  ret %ret
}}
"#
        );
        let root_prog =
            parse_store_world_ssa_with_exact_imports(&root_src, &reg, derived.catalog())
                .expect("parse root via derived catalog");
        let checked = check_os_node(&root_prog, &root_rule, derived.catalog())
            .expect("valid composed root MUST pass check_os_node against derived catalog");
        assert_eq!(checked.role_kind(), CheckedNodeRoleKind::Root);
        assert_eq!(checked.consumed_permits().len(), 1);

        // Negative control through derived catalog: MINT(1) cannot forge a permit!
        let bad_mint_src = root_src.replace(
            &format!("call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 2, 0)"),
            &format!("call_sw @os_cap_arena_leaf#{bound_cap_id}(%p_cap, %io, 1, 0)"),
        );
        let bad_mint_prog =
            parse_store_world_ssa_with_exact_imports(&bad_mint_src, &reg, derived.catalog())
                .expect("parse bad mint root");
        let err_mint = check_os_node(&bad_mint_prog, &root_rule, derived.catalog())
            .expect_err("MINT op=1 MUST fail closed via derived catalog");
        assert_eq!(err_mint.code(), E_OS_FORGED_PERMIT);

        // Negative control through derived catalog: TOCTOU mutation of io_buf between CHECK and sink!
        let bad_toctou_src = root_src.replace(
            &format!("%ret = call_sw @os_nvme_queue_leaf#{bound_nvme_id}(%p_nvme, %io, 1, %permit)"),
            &format!(
                "buf.store.u64 %io, 32, 9\n        %ret = call_sw @os_nvme_queue_leaf#{bound_nvme_id}(%p_nvme, %io, 1, %permit)"
            ),
        );
        let bad_toctou_prog =
            parse_store_world_ssa_with_exact_imports(&bad_toctou_src, &reg, derived.catalog())
                .expect("parse bad toctou root");
        let err_toctou = check_os_node(&bad_toctou_prog, &root_rule, derived.catalog())
            .expect_err("TOCTOU io_buf write MUST fail closed via derived catalog");
        assert_eq!(err_toctou.code(), E_OS_PERMIT_REQUEST_MISMATCH);
    }

    /// Positive E2E #1 (Wide-Frame Boundary Linked Caller: `frame_bytes >= 136`, executing BOTH
    /// `off = 128` (`0x80`) AND `off = 136` (`disp32`) store+reload across `call_sw`) PLUS ALL 6
    /// mandatory Fail-Closed Negative Controls!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn regalloc_linked_wide_spill_boundary_e2e_triple_kernel_and_negative_controls() {
        use noble_pcc::pcc_elf::DEFAULT_LEAN_BIN;

        let base_olean_dir = shared_regalloc_linked_base_olean_dir();
        let lower_bin = resolve_untrusted_noble_lower_bin_for_test();
        let proof_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../verification/gpu-lower/proofs");
        let sandbox = LeanSandbox::create("regalloc").expect("sandbox");
        let store_dir = sandbox.root.join("certified_store");

        // 1. Certify & register `kernels/nssa2/kv_slot_commit.nssa` via triple-kernel `verify-store-world-pcc`.
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let callee_ssa_path = repo_root.join("kernels/nssa2/kv_slot_commit.nssa");
        let (callee_raw_hash, store_b3) = compile_and_certify_sw_child_into_store(
            &lower_bin,
            &callee_ssa_path,
            &sandbox.root,
            "kv_slot_commit",
            &store_dir,
            "absent",
            &base_olean_dir,
        );
        let (store_index_path, _) = StoreWorldCalleeStore::resolve_store_paths(&store_dir);

        // 2. Construct & compile the wide-frame boundary linked caller (`frame_bytes >= 136`,
        //    spills at `off = 128` (4-byte `0x80`) AND `off = 136` (7-byte `disp32`) across `call_sw`).
        let mut caller_src = String::from(
            "@pre writable_const 0 64\n\
             @pre readable_const 1 256\n\
             fn wide_spill_boundary_caller(buf.u8 %slot, buf.u8 %wire, %seed: i64, %flag: i64) -> i64 {\n\
               %c1 = const 1\n",
        );
        for i in 0..22usize {
            let off = i * 8;
            caller_src.push_str(&format!("  %o{i} = const {off}\n"));
            caller_src.push_str(&format!("  %w{i} = buf.load.u64 %wire, %o{i}\n"));
            caller_src.push_str(&format!("  %v{i} = i64.xor %w{i}, %seed\n"));
        }
        caller_src.push_str(&format!(
            "  %rc = call_sw @kv_slot_commit#{callee_raw_hash}(%slot, %c1, %v0, %v1)\n"
        ));
        caller_src.push_str("  let mut %acc = copy %rc\n");
        caller_src.push_str("  if %flag {\n");
        caller_src.push_str("    %acc = i64.add %acc, %seed\n");
        caller_src.push_str("  }\n");
        for i in 0..22usize {
            let op = if i % 2 == 0 { "add" } else { "xor" };
            caller_src.push_str(&format!("  %acc = i64.{op} %acc, %v{i}\n"));
        }
        caller_src.push_str("  %c0 = const 0\n");
        caller_src.push_str("  buf.store.u64 %slot, %c0, %acc\n");
        caller_src.push_str("  ret %acc\n}\n");

        let caller_ssa_path = sandbox.root.join("wide_spill_boundary_caller.nssa");
        let caller_elf_path = sandbox.root.join("wide_spill_boundary_caller.so");
        let caller_map_path = sandbox.root.join("wide_spill_boundary_caller.map.json");
        fs::write(&caller_ssa_path, &caller_src).expect("write caller nssa");

        let compile_out = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--canonical-linked-pcc",
                "--ssa",
            ])
            .arg(&caller_ssa_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--out-elf")
            .arg(&caller_elf_path)
            .arg("--out-alloc-map")
            .arg(&caller_map_path)
            .output()
            .expect("spawn noble-lower compile-store-world-regalloc");
        assert!(
            compile_out.status.success(),
            "noble-lower wide-spill compile failed: stdout={} stderr={}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );

        let raw_map_str = fs::read_to_string(&caller_map_path).expect("read alloc map");
        let parsed_map =
            parse_regalloc_linked_alloc_map_data_only(&raw_map_str).expect("parse linked map");
        assert!(parsed_map.frame_bytes >= 136);
        assert!(parsed_map.max_spill_off >= 136);
        assert!(parsed_map.wide_spills_triggered);
        assert!(parsed_map.slot_locations.iter().any(|e| {
            e.location
                == RegallocLinkedSlotLocInput::Spill {
                    disp: 128,
                    fits_disp8: true,
                }
        }));
        assert!(parsed_map.slot_locations.iter().any(|e| {
            e.location
                == RegallocLinkedSlotLocInput::Spill {
                    disp: 136,
                    fits_disp8: false,
                }
        }));

        // 3. POSITIVE E2E #1: Triple-kernel certification + ReleaseReceipt v2 revalidation!
        let pos_out_lean = sandbox.root.join("wide_spill_verified.lean");
        let (receipt, rel_receipt_opt) =
            run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path.clone(),
                    elf_path: caller_elf_path.clone(),
                    alloc_map_path: caller_map_path.clone(),
                    out_lean: Some(pos_out_lean.clone()),
                    elf_symbol: None,
                    callee_store: Some(store_index_path.clone()),
                    expected_callee_store_blake3: Some(store_b3.clone()),
                    require_pinned_store: true,
                    proof_dir: proof_dir.clone(),
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir.clone()),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect("Positive E2E #1 (wide-frame boundary linked caller) MUST PASS triple-kernel");

        assert!(receipt.verified);
        assert_eq!(receipt.verification_scope, REGALLOC_VERIFICATION_SCOPE_LINKED);
        assert_eq!(receipt.trust_model, RELEASE_TRUST_MODEL);
        assert!(receipt.frame_bytes >= 136);
        assert!(receipt.caller_text_len < receipt.whole_linked_text_len);
        assert_eq!(receipt.whole_linked_text_len, receipt.elf_text_len);
        assert_eq!(receipt.callee_count, 1);
        assert_eq!(receipt.callee_store_blake3.as_deref(), Some(store_b3.as_str()));
        assert!(pos_out_lean.exists(), "--out-lean must be emitted after triple-kernel pass");

        let ind = receipt
            .independent_kernel_recheck
            .as_ref()
            .expect("independent kernel report");
        assert!(ind.nanoda_passed);
        assert!(ind.nanoda_declarations_checked > 0);
        assert_eq!(ind.con_ron_passed, Some(true));
        assert!(ind.con_ron_declarations_checked.unwrap_or(0) > 0);
        assert!(ind.leanchecker_paranoid_passed);

        let orig_elf_bytes = fs::read(&caller_elf_path).expect("read caller elf");
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &orig_elf_bytes,
            "wide_spill_boundary_caller",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract caller text");
        let rel_receipt = rel_receipt_opt.expect("ReleaseReceipt v2 minted");
        revalidate_linked_release_receipt(
            &receipt,
            &rel_receipt,
            &receipt.ssa_blake3,
            &receipt.alloc_map_blake3,
            &extracted.bytes,
            1,
        );

        eprintln!(
            "[E2E-1 WIDE-SPILL-BOUNDARY] caller={}B whole_linked={}B frame={}B stack_bound={}B \
             nanoda_decls={} con_ron_decls={} paranoid={} trust_model={}",
            receipt.caller_text_len,
            receipt.whole_linked_text_len,
            receipt.frame_bytes,
            receipt.static_stack_bound_bytes,
            ind.nanoda_declarations_checked,
            ind.con_ron_declarations_checked.unwrap_or(0),
            ind.leanchecker_paranoid_passed,
            receipt.trust_model
        );

        let make_neg_args = |elf_p: PathBuf,
                             map_p: PathBuf,
                             out_l: PathBuf,
                             exp_pin: Option<String>,
                             req_pin: bool| {
            VerifyStoreWorldRegallocPccArgs {
                ssa_path: caller_ssa_path.clone(),
                elf_path: elf_p,
                alloc_map_path: map_p,
                out_lean: Some(out_l),
                elf_symbol: None,
                callee_store: Some(store_index_path.clone()),
                expected_callee_store_blake3: exp_pin,
                require_pinned_store: req_pin,
                proof_dir: proof_dir.clone(),
                lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                olean_dir: Some(base_olean_dir.clone()),
                independent_kernel: true,
                timeout_ms: 300_000,
                trust: LeanTrustOptions::default(),
            }
        };

        // NEGATIVE CONTROL #1: 1-byte tamper in `call rel32` displacement -> `E_PCC_REGALLOC_BYTES_MISMATCH`.
        {
            let target_off = parsed_map.callee_placements[0].target_offset;
            let mut tampered_text = extracted.bytes.clone();
            let call_pos = (0..receipt.caller_text_len.saturating_sub(5))
                .find(|&pc| {
                    if tampered_text[pc] != 0xE8 {
                        return false;
                    }
                    let rel = i32::from_le_bytes([
                        tampered_text[pc + 1],
                        tampered_text[pc + 2],
                        tampered_text[pc + 3],
                        tampered_text[pc + 4],
                    ]);
                    ((pc as i64) + 5 + (rel as i64)) == (target_off as i64)
                })
                .expect("locate 0xE8 call rel32 in caller bytes");
            tampered_text[call_pos + 1] ^= 0x01;
            let neg_elf = sandbox.root.join("neg1_call_rel32.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &tampered_text),
            )
            .expect("write neg1 elf");
            let neg_lean = sandbox.root.join("neg1_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #1 (1-byte call rel32 tamper) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #1 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #2: 1-byte tamper in `disp32` spill offset (`-136 = 0xffffff78`) -> `E_PCC_REGALLOC_BYTES_MISMATCH`.
        {
            let mut tampered_text = extracted.bytes.clone();
            let neg136_le = (-136i32).to_le_bytes();
            let disp32_pos = (0..receipt.caller_text_len.saturating_sub(7))
                .find(|&pc| {
                    (tampered_text[pc] == 0x48 || tampered_text[pc] == 0x4C)
                        && (tampered_text[pc + 1] == 0x89 || tampered_text[pc + 1] == 0x8B)
                        && (tampered_text[pc + 2] & 0xC7) == 0x85
                        && tampered_text[pc + 3..pc + 7] == neg136_le
                })
                .expect("locate 7-byte [rbp - 136] disp32 spill instruction in caller bytes");
            tampered_text[disp32_pos + 3] ^= 0x08; // corrupt -136 -> -128 or -144
            let neg_elf = sandbox.root.join("neg2_disp32.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &tampered_text),
            )
            .expect("write neg2 elf");
            let neg_lean = sandbox.root.join("neg2_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #2 (1-byte disp32 spill tamper) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_BYTES_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #2 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #3a: Wrong placed callee bytes -> `E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH`.
        {
            let mut tampered_text = extracted.bytes.clone();
            let c_off = parsed_map.callee_placements[0].target_offset;
            tampered_text[c_off] ^= 0xFF;
            let neg_elf = sandbox.root.join("neg3a_callee_bytes.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &tampered_text),
            )
            .expect("write neg3a elf");
            let neg_lean = sandbox.root.join("neg3a_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #3a (tampered placed callee bytes) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_CALLEE_BYTES_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #3a MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #3b: Trailing unchecked byte after final callee -> `E_PCC_REGALLOC_TRAILING_BYTES`.
        {
            let mut extended_text = extracted.bytes.clone();
            extended_text.push(0x90); // trailing unchecked NOP
            let neg_elf = sandbox.root.join("neg3b_trailing.so");
            fs::write(
                &neg_elf,
                build_test_dynamic_symbol_elf("wide_spill_boundary_caller", &extended_text),
            )
            .expect("write neg3b elf");
            let neg_lean = sandbox.root.join("neg3b_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                neg_elf,
                caller_map_path.clone(),
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #3b (trailing unchecked bytes) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_TRAILING_BYTES", "err={err}");
            assert!(!neg_lean.exists(), "Neg #3b MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #4: Wrong selector kind (`SwImportId` vs `RawTextBlake3` swap) -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`.
        {
            let mut swapped_map = parsed_map.clone();
            swapped_map.callee_placements[0].selector_kind =
                RegallocCalleeSelectorKindInput::SwImportId;
            let neg_map = sandbox.root.join("neg4_selector_swap.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&swapped_map).expect("ser neg4 map"),
            )
            .expect("write neg4 map");
            let neg_lean = sandbox.root.join("neg4_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                caller_elf_path.clone(),
                neg_map,
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #4 (selector kind swap) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "err={err}");
            assert!(!neg_lean.exists(), "Neg #4 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #5: Non-16-byte pre-call RSP alignment in `--alloc-map` -> `E_PCC_REGALLOC_STACK_ALIGNMENT`.
        {
            let mut misaligned_map = parsed_map.clone();
            misaligned_map.frame_bytes += 8;
            misaligned_map.caller_stack_bytes += 8;
            misaligned_map.static_stack_bound_bytes += 8;
            let neg_map = sandbox.root.join("neg5_misaligned.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&misaligned_map).expect("ser neg5 map"),
            )
            .expect("write neg5 map");
            let neg_lean = sandbox.root.join("neg5_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                caller_elf_path.clone(),
                neg_map,
                neg_lean.clone(),
                Some(store_b3.clone()),
                true,
            ))
            .expect_err("Neg #5 (non-16-byte pre-call RSP alignment) MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_STACK_ALIGNMENT", "err={err}");
            assert!(!neg_lean.exists(), "Neg #5 MUST NOT emit --out-lean");
        }

        // NEGATIVE CONTROL #6 (Astra Amendment #3): Unpinned callee store in release mode
        // EVEN WHEN `--require-pinned-store` IS OMITTED (`require_pinned_store: false`)!
        {
            let neg_lean = sandbox.root.join("neg6_must_not_exist.lean");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(&make_neg_args(
                caller_elf_path.clone(),
                caller_map_path.clone(),
                neg_lean.clone(),
                None,  // omitted --expected-callee-store-blake3!
                false, // omitted --require-pinned-store!
            ))
            .expect_err("Neg #6 (unpinned store in release mode with --require-pinned-store omitted) MUST fail closed");
            assert_eq!(err.code, "E_PCC_CALLEE_STORE_PIN_REQUIRED", "err={err}");
            assert!(!neg_lean.exists(), "Neg #6 MUST NOT emit --out-lean");
        }
    }

    /// Positive E2E #2: Certify `kernels/os/os_step_root_composed.nssa` (13 call sites across
    /// 3 certified OS StoreWorld callees: `os_cap_arena`, `os_gpu_compositor_auth`, `os_nvme_queue`),
    /// compiled in `CanonicalLinkedPcc` mode via `noble-lower`, end-to-end through
    /// `noble-pcc verify-store-world-regalloc-pcc --independent-kernel` (triple-kernel verified)!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn regalloc_linked_os_step_root_composed_e2e_triple_kernel() {
        use noble_pcc::pcc_elf::DEFAULT_LEAN_BIN;

        let base_olean_dir = shared_regalloc_linked_base_olean_dir();
        let lower_bin = resolve_untrusted_noble_lower_bin_for_test();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let sandbox = LeanSandbox::create("regalloc").expect("sandbox");
        let store_dir = sandbox.root.join("os_certified_store");

        // 1. Compile & triple-kernel-certify all 3 OS StoreWorld callees in parallel, then commit
        //    all 3 certified records into ONE atomic `StoreWorldCalleeStore` index.
        use noble_ssa::nssa_store_world_ir::StoreWorldPriorPin;

        let child_specs = [
            ("os_cap_arena", "kernels/os/os_cap_arena.nssa"),
            (
                "os_gpu_compositor_auth",
                "kernels/os/os_gpu_compositor_auth.nssa",
            ),
            ("os_nvme_queue", "kernels/os/os_nvme_queue.nssa"),
        ];
        let per_child_stores: Vec<PathBuf> = std::thread::scope(|s| {
            let handles: Vec<_> = child_specs
                .iter()
                .map(|&(label, rel_path)| {
                    let child_work = sandbox.root.join(format!("work_{label}"));
                    let child_store = sandbox.root.join(format!("store_{label}"));
                    fs::create_dir_all(&child_work).expect("mkdir child_work");
                    let ssa_p = repo_root.join(rel_path);
                    let lb = &lower_bin;
                    let bd = &base_olean_dir;
                    s.spawn(move || {
                        let _ = compile_and_certify_sw_child_into_store(
                            lb,
                            &ssa_p,
                            &child_work,
                            label,
                            &child_store,
                            "absent",
                            bd,
                        );
                        child_store
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("join OS child certification"))
                .collect()
        });
        let mut merged_store = StoreWorldCalleeStore::new();
        for cs in &per_child_stores {
            let loaded = StoreWorldCalleeStore::load_from_path(cs).expect("load child store");
            for rec in loaded.all() {
                merged_store
                    .register_record(rec.clone())
                    .expect("merge certified OS child record");
            }
        }
        let cur_pin = merged_store
            .commit_atomic_cas(&store_dir, &StoreWorldPriorPin::Absent)
            .expect("commit merged OS certified store");
        let (store_index_path, _) = StoreWorldCalleeStore::resolve_store_paths(&store_dir);

        // 2. Compile `kernels/os/os_step_root_composed.nssa` in `CanonicalLinkedPcc` mode.
        let root_ssa_path = repo_root.join("kernels/os/os_step_root_composed.nssa");
        let root_elf_path = sandbox.root.join("os_step_root_composed.so");
        let root_map_path = sandbox.root.join("os_step_root_composed.map.json");
        let compile_out = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--canonical-linked-pcc",
                "--ssa",
            ])
            .arg(&root_ssa_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--out-elf")
            .arg(&root_elf_path)
            .arg("--out-alloc-map")
            .arg(&root_map_path)
            .output()
            .expect("spawn noble-lower compile-store-world-regalloc for os_step_root_composed");
        assert!(
            compile_out.status.success(),
            "noble-lower os_step_root_composed failed: stdout={} stderr={}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );

        // 3. Certify `os_step_root_composed.nssa` end-to-end through triple-kernel `noble-pcc`!
        let root_out_lean = sandbox.root.join("os_step_root_composed_verified.lean");
        let (receipt, rel_receipt_opt) =
            run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: root_ssa_path,
                    elf_path: root_elf_path.clone(),
                    alloc_map_path: root_map_path,
                    out_lean: Some(root_out_lean.clone()),
                    elf_symbol: None,
                    callee_store: Some(store_index_path),
                    expected_callee_store_blake3: Some(cur_pin.clone()),
                    require_pinned_store: true,
                    proof_dir,
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir),
                    independent_kernel: true,
                    timeout_ms: 360_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect("Positive E2E #2 (os_step_root_composed.nssa) MUST PASS triple-kernel PCC");

        assert!(receipt.verified);
        assert_eq!(receipt.fn_name, "os_step_root_exec");
        assert_eq!(receipt.verification_scope, REGALLOC_VERIFICATION_SCOPE_LINKED);
        assert_eq!(receipt.trust_model, RELEASE_TRUST_MODEL);
        assert_eq!(receipt.callee_count, 3);
        assert!(receipt.caller_text_len < receipt.whole_linked_text_len);
        assert_eq!(receipt.whole_linked_text_len, receipt.elf_text_len);
        assert_eq!(receipt.callee_store_blake3.as_deref(), Some(cur_pin.as_str()));
        assert!(root_out_lean.exists());

        let ind = receipt
            .independent_kernel_recheck
            .as_ref()
            .expect("independent kernel report");
        assert!(ind.nanoda_passed);
        assert!(ind.nanoda_declarations_checked > 0);
        assert_eq!(ind.con_ron_passed, Some(true));
        assert!(ind.con_ron_declarations_checked.unwrap_or(0) > 0);
        assert!(ind.leanchecker_paranoid_passed);

        let elf_bytes = fs::read(&root_elf_path).expect("read root elf");
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &elf_bytes,
            "os_step_root_exec",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract root elf text");
        let rel_receipt = rel_receipt_opt.expect("ReleaseReceipt v2 minted");
        revalidate_linked_release_receipt(
            &receipt,
            &rel_receipt,
            &receipt.ssa_blake3,
            &receipt.alloc_map_blake3,
            &extracted.bytes,
            3,
        );

        eprintln!(
            "[E2E-2 OS-STEP-ROOT-COMPOSED] caller={}B whole_linked={}B frame={}B stack_bound={}B \
             callees={} nanoda_decls={} con_ron_decls={} paranoid={} trust_model={}",
            receipt.caller_text_len,
            receipt.whole_linked_text_len,
            receipt.frame_bytes,
            receipt.static_stack_bound_bytes,
            receipt.callee_count,
            ind.nanoda_declarations_checked,
            ind.con_ron_declarations_checked.unwrap_or(0),
            ind.leanchecker_paranoid_passed,
            receipt.trust_model
        );
    }

    /// Positive E2E #3 (Astra Blockers #2 + #5):
    /// 1. End-to-end positive `SwImportId` (`call_sw @kv_slot_commit#<SwImportId>`) linked regalloc
    ///    triple-kernel verification against an authenticated single-read `StoreWorldCalleeStore`!
    /// 2. Spawns the ACTUAL `noble-pcc verify-store-world-regalloc-pcc --independent-kernel` CLI
    ///    binary, parses its real serialized stdout JSON, extracts `release_receipt`, and passes it
    ///    through `UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435(), ...)` (plus
    ///    tampered-receipt and dev/non-release omission controls)!
    /// 3. Reverse cross-domain swap negative controls (`SwImportId` caller with `RawTextBlake3`
    ///    placement or raw hash in `callee_hash` -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`; unpinned
    ///    store in release mode -> `E_PCC_CALLEE_STORE_PIN_REQUIRED`)!
    #[test]
    #[ignore = "requires pinned Nix Lean 4.35 triple-kernel toolchain (run explicitly in self-hosted CI)"]
    fn regalloc_linked_sw_import_id_e2e_triple_kernel_and_cli_v2_revalidation() {
        use noble_pcc::pcc_elf::DEFAULT_LEAN_BIN;
        use crate::release::check::{decode_hex_32, Subject};
        use crate::release::custody::PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED;
        use crate::release::receipt::{ReleasePolicy, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA};
        use noble_ssa::nssa_store_world_ir::SwLinkCalleeInput;

        let base_olean_dir = shared_regalloc_linked_base_olean_dir();
        let lower_bin = resolve_untrusted_noble_lower_bin_for_test();
        let pcc_bin = resolve_noble_pcc_bin_for_test();
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let proof_dir = repo_root.join("verification/gpu-lower/proofs");
        let sandbox = LeanSandbox::create("regalloc").expect("sandbox");
        let store_dir = sandbox.root.join("sw_import_store");

        // 1. Certify & register `kv_slot_commit.nssa` into a `StoreWorldCalleeStore`.
        let callee_ssa_path = repo_root.join("kernels/nssa2/kv_slot_commit.nssa");
        let (callee_raw_hash, store_b3) = compile_and_certify_sw_child_into_store(
            &lower_bin,
            &callee_ssa_path,
            &sandbox.root,
            "kv_slot_commit",
            &store_dir,
            "absent",
            &base_olean_dir,
        );
        let (store_index_path, _) = StoreWorldCalleeStore::resolve_store_paths(&store_dir);

        // 2. Derive canonical `SwImportId` from the authenticated store record and project an
        //    untrusted `SwLinkInputTable` entry keyed by exact `SwImportId` for `noble-lower`.
        let loaded_store = StoreWorldCalleeStore::load_from_path(&store_index_path)
            .expect("load certified store");
        let callee_rec = loaded_store
            .all()
            .iter()
            .find(|r| r.raw_text_blake3.as_str() == callee_raw_hash.as_str())
            .expect("locate certified kv_slot_commit record");
        let (sw_import_id, _, _) =
            derive_canonical_sw_import_id_for_record(callee_rec).expect("derive SwImportId");
        let sw_import_hex = sw_import_id.to_hex();
        assert_ne!(
            sw_import_hex, callee_raw_hash,
            "SwImportId MUST be domain-separated from raw_text_blake3"
        );

        let link_in = SwLinkCalleeInput::from_certified_record(
            callee_rec,
            Some(sw_import_id.to_blake3_hex()),
        )
        .expect("project certified record to SwLinkCalleeInput");
        let link_table_path = sandbox.root.join("sw_import_link_table.json");
        fs::write(
            &link_table_path,
            serde_json::to_string_pretty(&serde_json::json!({ "callees": [link_in] }))
                .expect("serialize link table"),
        )
        .expect("write link table");

        // 3. Author a v2 `SwImportId` caller (`call_sw @kv_slot_commit#<SwImportId>`) and compile
        //    it via untrusted `noble-lower compile-store-world-regalloc --canonical-linked-pcc`.
        let caller_src = format!(
            "@pre writable_const 0 64\n\
             @pre readable_const 1 16\n\
             fn sw_import_caller(buf.u8 %slot, buf.u8 %wire, %seed: i64, %flag: i64) -> i64 {{\n\
               %c0 = const 0\n\
               %c1 = const 1\n\
               %c8 = const 8\n\
               %val = buf.load_be.u64 %wire, %c0\n\
               %delta = buf.load_be.u64 %wire, %c8\n\
               %v0 = i64.xor %val, %seed\n\
               %r1 = call_sw @kv_slot_commit#{sw_import_hex}(%slot, %c1, %v0, %delta)\n\
               let mut %acc = copy %r1\n\
               if %flag {{\n\
                 %r2 = call_sw @kv_slot_commit#{sw_import_hex}(%slot, %c1, %r1, %delta)\n\
                 %acc = i64.add %acc, %r2\n\
               }}\n\
               %out = i64.xor %acc, %seed\n\
               ret %out\n\
             }}\n"
        );
        let caller_ssa_path = sandbox.root.join("sw_import_caller.nssa");
        let caller_elf_path = sandbox.root.join("sw_import_caller.so");
        let caller_map_path = sandbox.root.join("sw_import_caller.map.json");
        fs::write(&caller_ssa_path, &caller_src).expect("write v2 caller nssa");

        let compile_out = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--canonical-linked-pcc",
                "--ssa",
            ])
            .arg(&caller_ssa_path)
            .arg("--callee-link-table")
            .arg(&link_table_path)
            .arg("--out-elf")
            .arg(&caller_elf_path)
            .arg("--out-alloc-map")
            .arg(&caller_map_path)
            .output()
            .expect("spawn noble-lower compile-store-world-regalloc for SwImportId caller");
        assert!(
            compile_out.status.success(),
            "noble-lower SwImportId compile failed: stdout={} stderr={}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );

        let raw_map_str = fs::read_to_string(&caller_map_path).expect("read map");
        let parsed_map =
            parse_regalloc_linked_alloc_map_data_only(&raw_map_str).expect("parse map");
        assert_eq!(parsed_map.callee_placements.len(), 1);
        assert_eq!(
            parsed_map.callee_placements[0].selector_kind,
            RegallocCalleeSelectorKindInput::SwImportId
        );
        assert_eq!(parsed_map.callee_placements[0].callee_hash, sw_import_hex);
        assert_eq!(
            parsed_map.callee_placements[0].raw_text_blake3,
            callee_raw_hash
        );

        // 4. Invoke the ACTUAL `noble-pcc verify-store-world-regalloc-pcc --independent-kernel`
        //    CLI binary and revalidate the ACTUAL serialized `release_receipt` JSON!
        let cli_out = Command::new(&pcc_bin)
            .arg("verify-store-world-regalloc-pcc")
            .arg("--ssa")
            .arg(&caller_ssa_path)
            .arg("--elf")
            .arg(&caller_elf_path)
            .arg("--alloc-map")
            .arg(&caller_map_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--expected-callee-store-blake3")
            .arg(&store_b3)
            .arg("--require-pinned-store")
            .arg("--proof-dir")
            .arg(&proof_dir)
            .arg("--lean-bin")
            .arg(DEFAULT_LEAN_BIN)
            .arg("--olean-dir")
            .arg(&base_olean_dir)
            .arg("--independent-kernel")
            .arg("--timeout-ms")
            .arg("300000")
            .output()
            .expect("spawn noble-pcc verify-store-world-regalloc-pcc CLI");
        let cli_stdout = String::from_utf8_lossy(&cli_out.stdout);
        let cli_stderr = String::from_utf8_lossy(&cli_out.stderr);
        assert!(
            cli_out.status.success(),
            "noble-pcc CLI SwImportId triple-kernel verify failed (exit {:?}):\nstdout:\n{cli_stdout}\nstderr:\n{cli_stderr}",
            cli_out.status.code()
        );

        let cli_json: serde_json::Value = serde_json::from_str(&cli_stdout)
            .expect("parse actual CLI JSON stdout of verify-store-world-regalloc-pcc");
        assert_eq!(cli_json["verified"], serde_json::json!(true));
        assert_eq!(cli_json["status"], serde_json::json!("verified"));
        assert_eq!(
            cli_json["verification_scope"],
            serde_json::json!(REGALLOC_VERIFICATION_SCOPE_LINKED)
        );
        assert_eq!(
            cli_json["trust_model"],
            serde_json::json!(RELEASE_TRUST_MODEL)
        );
        assert_eq!(cli_json["callee_count"], serde_json::json!(1));

        let rel_val = cli_json
            .get("release_receipt")
            .cloned()
            .expect("CLI JSON on triple-kernel release run MUST expose `release_receipt`");
        assert_eq!(rel_val["schema"], serde_json::json!(RELEASE_RECEIPT_SCHEMA));
        assert_eq!(
            rel_val["receipt_blake3"],
            cli_json["release_receipt_blake3"]
        );

        let elf_bytes = fs::read(&caller_elf_path).expect("read elf");
        let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
            &elf_bytes,
            "sw_import_caller",
            MAX_PCC_LINKED_TEXT_BYTES,
        )
        .expect("extract elf text");
        let expected_artifact = *blake3::hash(&extracted.bytes).as_bytes();
        let ssa_b3 = cli_json["ssa_blake3"].as_str().expect("ssa_blake3");
        let alloc_b3 = cli_json["alloc_map_blake3"]
            .as_str()
            .expect("alloc_map_blake3");
        let stmt_b3 = cli_json["stmt_blake3"].as_str().expect("stmt_blake3");
        let subject = Subject::StoreWorldRegallocLinked {
            fn_name: "sw_import_caller".to_string(),
            ssa_blake3: decode_hex_32(ssa_b3, "ssa_blake3").expect("ssa hex"),
            alloc_map_blake3: decode_hex_32(alloc_b3, "alloc_map_blake3").expect("alloc hex"),
            elf_text_blake3: expected_artifact,
            stmt_blake3: decode_hex_32(stmt_b3, "stmt_blake3").expect("stmt hex"),
            callee_count: 1,
        };
        let closure_b3 = decode_hex_32(
            PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC_LINKED,
            "source_closure",
        )
        .expect("closure hex");
        let expected_claim_id = subject.claim_id(&closure_b3);

        let untrusted_v2: UntrustedReceipt = serde_json::from_value(rel_val.clone())
            .expect("deserialize actual CLI release_receipt as UntrustedReceipt");
        let revalidated = untrusted_v2
            .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
            .expect("ACTUAL serialized CLI release_receipt MUST pass UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435(), ...)");
        assert_eq!(revalidated.subject_kind(), "store_world_regalloc_linked");
        assert_eq!(revalidated.trust_model(), RELEASE_TRUST_MODEL);
        assert!(!revalidated.is_live_replayed());

        // Tampered serialized CLI v2 receipt MUST fail closed!
        let mut tampered_rel = rel_val;
        tampered_rel["con_ron_declarations_checked"] = serde_json::json!(0usize);
        let tampered_untrusted: UntrustedReceipt =
            serde_json::from_value(tampered_rel).expect("parse tampered");
        assert_eq!(
            tampered_untrusted
                .revalidate_against(&ReleasePolicy::pinned_435(), expected_artifact, expected_claim_id)
                .expect_err("tampered CLI v2 release_receipt MUST fail closed")
                .code,
            "E_RELEASE_RECEIPT_CON_RON_DECLS"
        );

        // 5. Non-release CLI run (without `--independent-kernel`, explicit base `.olean` BLAKE3 pins) MUST OMIT `release_receipt`!
        let olean_pins_csv = REGALLOC_LINKED_LEAN_MODULES
            .iter()
            .map(|m| {
                let bytes = fs::read(base_olean_dir.join(format!("{m}.olean")))
                    .expect("read cached linked base olean");
                format!("{m}={}", blake3::hash(&bytes).to_hex())
            })
            .collect::<Vec<_>>()
            .join(",");
        let dev_out = Command::new(&pcc_bin)
            .arg("verify-store-world-regalloc-pcc")
            .arg("--ssa")
            .arg(&caller_ssa_path)
            .arg("--elf")
            .arg(&caller_elf_path)
            .arg("--alloc-map")
            .arg(&caller_map_path)
            .arg("--callee-store")
            .arg(&store_index_path)
            .arg("--expected-callee-store-blake3")
            .arg(&store_b3)
            .arg("--proof-dir")
            .arg(&proof_dir)
            .arg("--lean-bin")
            .arg(DEFAULT_LEAN_BIN)
            .arg("--olean-dir")
            .arg(&base_olean_dir)
            .arg("--expected-olean-blake3")
            .arg(&olean_pins_csv)
            .arg("--timeout-ms")
            .arg("300000")
            .output()
            .expect("spawn non-release noble-pcc CLI");
        assert!(
            dev_out.status.success(),
            "non-release CLI verify failed: {}",
            String::from_utf8_lossy(&dev_out.stdout)
        );
        let dev_json: serde_json::Value =
            serde_json::from_slice(&dev_out.stdout).expect("parse non-release CLI JSON");
        assert!(
            dev_json.get("release_receipt").is_none(),
            "non-release CLI JSON MUST omit release_receipt"
        );
        assert_ne!(
            dev_json["trust_model"].as_str(),
            Some(RELEASE_TRUST_MODEL)
        );

        // 6. Reverse Cross-Domain Swap Negative Controls on the `SwImportId` caller!
        // (a) Swap `selector_kind` from `SwImportId` -> `RawTextBlake3` -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`.
        {
            let mut swapped_map = parsed_map.clone();
            swapped_map.callee_placements[0].selector_kind =
                RegallocCalleeSelectorKindInput::RawTextBlake3;
            let neg_map = sandbox.root.join("neg_sw_import_to_raw_kind.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&swapped_map).expect("ser"),
            )
            .expect("write");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path.clone(),
                    elf_path: caller_elf_path.clone(),
                    alloc_map_path: neg_map,
                    out_lean: None,
                    elf_symbol: None,
                    callee_store: Some(store_index_path.clone()),
                    expected_callee_store_blake3: Some(store_b3.clone()),
                    require_pinned_store: true,
                    proof_dir: proof_dir.clone(),
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir.clone()),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect_err("SwImportId caller with RawTextBlake3 selector_kind MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "err={err}");
        }

        // (b) Put `raw_text_blake3` into `callee_hash` while keeping `SwImportId` -> `E_PCC_REGALLOC_SELECTOR_MISMATCH`.
        {
            let mut swapped_hash = parsed_map.clone();
            swapped_hash.callee_placements[0].callee_hash = callee_raw_hash.clone();
            let neg_map = sandbox.root.join("neg_sw_import_raw_hash.map.json");
            fs::write(
                &neg_map,
                serde_json::to_string_pretty(&swapped_hash).expect("ser"),
            )
            .expect("write");
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path.clone(),
                    elf_path: caller_elf_path.clone(),
                    alloc_map_path: neg_map,
                    out_lean: None,
                    elf_symbol: None,
                    callee_store: Some(store_index_path.clone()),
                    expected_callee_store_blake3: Some(store_b3.clone()),
                    require_pinned_store: true,
                    proof_dir: proof_dir.clone(),
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir.clone()),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect_err("SwImportId placement carrying raw_text_blake3 MUST fail closed");
            assert_eq!(err.code, "E_PCC_REGALLOC_SELECTOR_MISMATCH", "err={err}");
        }

        // (c) Omitting store pin in release mode on `SwImportId` caller -> `E_PCC_CALLEE_STORE_PIN_REQUIRED`.
        {
            let err = run_verify_store_world_regalloc_pcc_with_release_receipt(
                &VerifyStoreWorldRegallocPccArgs {
                    ssa_path: caller_ssa_path,
                    elf_path: caller_elf_path,
                    alloc_map_path: caller_map_path,
                    out_lean: None,
                    elf_symbol: None,
                    callee_store: Some(store_index_path),
                    expected_callee_store_blake3: None,
                    require_pinned_store: false,
                    proof_dir,
                    lean_bin: PathBuf::from(DEFAULT_LEAN_BIN),
                    olean_dir: Some(base_olean_dir),
                    independent_kernel: true,
                    timeout_ms: 300_000,
                    trust: LeanTrustOptions::default(),
                },
            )
            .expect_err("unpinned store in release mode for SwImportId caller MUST fail closed");
            assert_eq!(err.code, "E_PCC_CALLEE_STORE_PIN_REQUIRED", "err={err}");
        }

        eprintln!(
            "[E2E-3 SW-IMPORT-ID + CLI-V2-RECEIPT] sw_import_id={sw_import_hex} \
             cli_v2_receipt_blake3={} revalidated=PASS reverse_swap_negatives=3/3",
            revalidated.receipt_blake3()
        );
    }
}
