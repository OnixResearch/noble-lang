#![forbid(unsafe_code)]
//! One PCC Release Custody, Checker & Receipt Authority (`crates/noble-pcc/src/release/`).
//!
//! Enforces Astra 6.2's structural anti-regression invariants:
//! - `runner` (STRICTLY PRIVATE — NOT `pub`!): owns `DualKernelObservation` and executes pinned
//!   `lean`, `leanexport`, theorem-type & byte-def NDJSON verification, `nanoda_bin` (strict
//!   8 MiB stack, hard axiom errors), `con-ron --verified --jobs=1` (Aeneas-verified independent
//!   Rust Lean 4 kernel veto on the exact immutable `export_path`), and
//!   `leanchecker-paranoid --fresh` in a scrubbed env.
//! - `custody`: `PinnedToolchain`, compiled-in `ApprovedSourceClosure` + `SourceSnapshot`
//!   (`0o500`/`0o400`), compiled-in `ReleaseBasePin`, and `AdmittedBaseClosure` (private cold build
//!   via `compile_from_snapshot` or compiled-in warm pin via `stage_from_release_pin`; strict
//!   `LEAN_PATH = [fresh_out_dir, staged_base (, staged_callees)]`).
//! - `check`: Single-input `ReleaseChecker::certify(BoundObligation<'_>) -> Result<ReleaseEvidence, ReleaseDenial>`,
//!   closed `Subject`, private-constructor `ReleaseEvidence`, and unconvertible `DevDiagnostic`.
//! - `receipt`: `Serialize`-only v2 `ReleaseReceipt::from_evidence` and fail-closed
//!   `UntrustedReceipt::revalidate_against` returning `FormatValidatedUnreplayed`.
//!
//! ## Frozen Step 3 Hybrid Isolation Contract (TCB Boundary — DO NOT VIOLATE)
//! - **Option B untrusted AI Lean elaboration is STRICTLY FORBIDDEN inside `release/runner.rs`.**
//!   `release/runner.rs` MUST ONLY compile consumer-derived `BoundObligation` Lean modules bound
//!   from consumer-parsed SSA/ELF/alloc inputs against compiled-in `ApprovedSourceClosure`
//!   (`SourceSnapshot`) and sealed `AdmittedBaseClosure`. It MUST NEVER accept, elaborate, or
//!   replay agent-authored or producer-authored Lean source or proof tactics.
//! - **Untrusted `.olean` import is STRICTLY FORBIDDEN in `noble-pcc`.** Raw caller or agent
//!   `.olean` cache directories NEVER enter `LEAN_PATH`, and `.olean` files produced outside
//!   `AdmittedBaseClosure` (`compile_from_snapshot` / compiled-in `ReleaseBasePin`) or
//!   cryptographically authenticated release callee stores are NEVER imported into `noble-pcc`.

pub mod boundary_ledger;
pub mod check;
pub mod custody;
pub mod option_b_sandbox;
pub mod receipt;
mod runner;
pub mod spec_manifest;

pub use boundary_ledger::{
    audit_untrusted_receipt_offline, compiled_in_permitted_axiom_entries,
    compute_boundary_ledger_blake3, verify_boundary_ledger_json, BoundaryAuditLedger,
    BoundaryLedgerDigestInput, BoundaryObligationContext, FourLayerIdentity,
    OfflineBoundaryAuditReport, PinnedAxiomEntry, ProvenObligation, ResidualTcbDisclosure,
    VerificationTier, VerifiedBoundaryLedger, VermilionCoreBoundarySummary,
    BOUNDARY_LEDGER_DIGEST_DOMAIN, BOUNDARY_LEDGER_SCHEMA, OFFLINE_BOUNDARY_AUDIT_SCHEMA,
};
pub use check::{
    certify_option_b, certify_option_b_export, BoundObligation, DevDiagnostic,
    OptionBCertifyRequest, OptionBExportCertifyRequest, ReleaseChecker, ReleaseEvidence, Subject,
};
pub use custody::{
    AdmittedBaseClosure, ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    ReleaseDenial, SourceSnapshot, LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_NANODA_STACK_BYTES,
    RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
};
pub use option_b_sandbox::{
    preflight_check_option_b_lean_source, OptionBSandboxError, PreflightReport,
    E_OPTB_PREFLIGHT_FORBIDDEN_SYNTAX, OPTB_PREFLIGHT_DIGEST_DOMAIN,
};
pub use receipt::{
    FormatValidatedUnreplayed, ReleasePolicy, ReleaseReceipt, UntrustedReceipt,
    RELEASE_RECEIPT_SCHEMA,
};

/// Live triple-kernel certification of a consumer-parsed connected NVMe StoreWorld obligation.
pub fn certify_store_world_connected_nvme(
    checker: &ReleaseChecker,
    parsed: &noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram,
    fn_name: &str,
    extracted_bytes: &[u8],
    static_stack_bound_bytes: usize,
    proof_dir: &std::path::Path,
) -> Result<ReleaseEvidence, ReleaseDenial> {
    let ob = BoundObligation::for_store_world_connected_nvme(
        check::StoreWorldConnectedNvmeObligationInput {
            parsed, fn_name, extracted_bytes, static_stack_bound_bytes, proof_dir,
        },
    )?;
    checker.certify(ob)
}

/// Live triple-kernel certification of a consumer-parsed connected GPU E2E obligation.
pub fn certify_gpu_connected_e2e(
    checker: &ReleaseChecker,
    parsed: &noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram,
    fn_name: &str,
    extracted_bytes: &[u8],
    static_stack_bound_bytes: usize,
    proof_dir: &std::path::Path,
) -> Result<ReleaseEvidence, ReleaseDenial> {
    let ob = BoundObligation::for_gpu_connected_e2e(check::GpuConnectedE2EObligationInput {
        parsed, fn_name, extracted_bytes, static_stack_bound_bytes, proof_dir,
    })?;
    checker.certify(ob)
}

/// Live triple-kernel certification of a leaf StoreWorld SSA obligation (zero callees).
pub fn certify_store_world_leaf_ssa(
    checker: &ReleaseChecker,
    parsed: &noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram,
    fn_name: &str,
    linked_image_bytes: &[u8],
    static_stack_bound_bytes: usize,
    proof_dir: &std::path::Path,
) -> Result<ReleaseEvidence, ReleaseDenial> {
    let empty_bindings = std::collections::BTreeMap::new();
    let ob = BoundObligation::for_store_world_ssa(check::StoreWorldSsaObligationInput {
        parsed, fn_name, caller_len: linked_image_bytes.len(), linked_image_bytes,
        verified_callees: &[], direct_sw_bindings: &empty_bindings, sw_store: None,
        admitted_sw_oleans: &[], export_lifted: false, static_stack_bound_bytes, proof_dir,
    })?;
    checker.certify(ob)
}

/// Parameters for live triple-kernel batch certification of a composed authorized NVMe root + 4 children.
pub struct ComposedNvmeBatchRequest<'a> {
    pub root_prog: &'a noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram,
    pub root_fn_name: &'a str,
    pub linked_root_bytes: &'a [u8],
    pub child_progs: [&'a noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram; 4],
    pub child_bytes: [&'a [u8]; 4],
    pub child_stacks: [usize; 4],
    pub root_stack_bytes: usize,
    pub parametric_cand_import_id_hex: Option<&'a str>,
    pub proof_dir: &'a std::path::Path,
}

/// Live triple-kernel batch certification (sharing one cold base build) of composed authorized NVMe
/// (both Step 2 pinned and Step 3 candidate-parametric). Returns `(root_evidence, child_evidences)`.
pub fn certify_composed_nvme_batch(
    checker: &ReleaseChecker,
    req: ComposedNvmeBatchRequest<'_>,
) -> Result<(ReleaseEvidence, Vec<ReleaseEvidence>), ReleaseDenial> {
    let ComposedNvmeBatchRequest {
        root_prog, root_fn_name, linked_root_bytes, child_progs, child_bytes,
        child_stacks, root_stack_bytes, parametric_cand_import_id_hex, proof_dir,
    } = req;
    let empty_bindings = std::collections::BTreeMap::new();
    let mut obligations = Vec::with_capacity(5);
    let root_closure = if let Some(cand_imp) = parametric_cand_import_id_hex {
        obligations.push(BoundObligation::for_composed_nvme_auth_parametric(
            check::ComposedNvmeAuthParametricObligationInput {
                cand_root_prog: root_prog, cand_nvme_prog: child_progs[3],
                cand_nvme_import_id_hex: cand_imp, fn_name: root_fn_name, linked_root_bytes,
                pinned_child_bytes: [child_bytes[0], child_bytes[1], child_bytes[2]],
                cand_nvme_bytes: child_bytes[3], cand_nvme_stack_bytes: child_stacks[3],
                root_peak_stack_bytes: root_stack_bytes, proof_dir,
            },
        )?);
        ApprovedSourceClosure::ComposedNvmeAuthParametric
    } else {
        ApprovedSourceClosure::ComposedNvmeAuthE2E
    };
    for idx in 0..4 {
        obligations.push(BoundObligation::for_store_world_ssa(check::StoreWorldSsaObligationInput {
            parsed: child_progs[idx], fn_name: child_progs[idx].fn_name(),
            caller_len: child_bytes[idx].len(), linked_image_bytes: child_bytes[idx],
            verified_callees: &[], direct_sw_bindings: &empty_bindings, sw_store: None,
            admitted_sw_oleans: &[], export_lifted: false,
            static_stack_bound_bytes: child_stacks[idx], proof_dir,
        })?);
    }
    if parametric_cand_import_id_hex.is_none() {
        obligations.push(BoundObligation::for_composed_nvme_auth_e2e(
            check::ComposedNvmeAuthE2EObligationInput {
                parsed: root_prog, fn_name: root_fn_name, linked_root_bytes,
                child_bytes, static_stack_bound_bytes: root_stack_bytes, proof_dir,
            },
        )?);
    }
    let mut evidences = checker.certify_batch_sharing_cold_base(root_closure, proof_dir, obligations)?;
    if evidences.len() != 5 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_GATE_FAILED",
            format!("expected 5 certified evidences (composed root + 4 children), got {}", evidences.len()),
        ));
    }
    let root_evidence = if parametric_cand_import_id_hex.is_some() {
        evidences.remove(0)
    } else {
        evidences.pop().ok_or_else(|| ReleaseDenial::new("E_RELEASE_GATE_FAILED", "missing composed root evidence"))?
    };
    Ok((root_evidence, evidences))
}
