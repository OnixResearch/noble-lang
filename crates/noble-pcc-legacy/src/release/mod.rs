#![forbid(unsafe_code)]
//! Option A Reflective PCC Release Custody, Checker & Receipt Authority (`crates/noble-pcc-legacy/src/release/`).
//!
//! Relocated out of `noble-pcc` during Wave 15 TCB Diet Phase 8 so `noble-pcc` remains an
//! Option-B-only TCB with zero `.olean` compilation or Lean source generation.

pub mod check;
pub mod custody;
pub mod receipt;
mod runner;

pub use check::{
    BoundObligation, DevDiagnostic, ReleaseChecker, ReleaseEvidence, Subject,
};
pub use custody::{
    AdmittedBaseClosure, ApprovedSourceClosure, CustodyMode, PinnedToolchain, ReleaseBasePin,
    ReleaseDenial, SourceSnapshot, LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_NANODA_STACK_BYTES,
    RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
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
