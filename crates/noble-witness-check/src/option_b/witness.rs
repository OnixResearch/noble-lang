#![forbid(unsafe_code)]
//! Live consumer-owned Option B witness construction binding `CertifiedExecutionBound`
//! cryptographically to a live `ReleaseReceipt.certified_bound_blake3`.

use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::custody::RELEASE_TRUST_MODEL;
use noble_pcc::release::option_b_sandbox::OptionBPinnedBaseClosure;

use super::{certification, OptionBStandaloneRequest, VerifiedOptionBExportWitness};
use crate::{CertifiedExecutionBound, WitnessCheckError, TRIPLE_KERNEL_LIVE_REPLAYED_MODE};

/// Live consumer-owned Option B certification returning BOTH the bound-committed
/// [`noble_pcc::release::ReleaseReceipt`] AND a [`VerifiedOptionBExportWitness`] whose
/// `proven_execution_bound` is cryptographically verified against `receipt.certified_bound_blake3()`.
pub fn certify_option_b_export_witness(
    req: &OptionBStandaloneRequest<'_>,
    nonvacuous_theorem_name: &str,
) -> Result<(VerifiedOptionBExportWitness, noble_pcc::release::ReleaseReceipt), WitnessCheckError> {
    let (receipt, manifest) = certification::certify_with_profile(req, nonvacuous_theorem_name)?;
    let bound = CertifiedExecutionBound::from_store_world_stack_receipt(
        &receipt,
        manifest.max_stack_bytes(),
        req.target_theorem,
    )?;
    bound.verify_commitment()?;
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let decls = receipt.con_ron_declarations_checked();
    let witness = VerifiedOptionBExportWitness {
        status: "certified",
        admitted: true,
        verified: true,
        verification_mode: TRIPLE_KERNEL_LIVE_REPLAYED_MODE,
        verification_depth: receipt.verification_depth(),
        live_replayed: true,
        independent_kernel_verified: true,
        trust_model: Some(RELEASE_TRUST_MODEL),
        target_theorem: req.target_theorem.to_string(),
        spec_id: encode_hex(manifest.spec_id()),
        contract_id: encode_hex(manifest.contract_id()),
        abi_id: encode_hex(manifest.abi_id()),
        candidate_ssa_blake3: req.expected_candidate_ssa_blake3.to_string(),
        artifact_blake3: receipt.artifact_blake3().to_string(),
        manifest_blake3: manifest.manifest_blake3_hex().to_string(),
        export_blake3: receipt.export_blake3().to_string(),
        base_closure_id: pinned_base.closure_id(),
        base_closure_blake3: receipt.base_closure_blake3().to_string(),
        target_theorem_ast_blake3: encode_hex(manifest.target_theorem_ast_blake3()),
        export_format_version: "3.1.0".to_string(),
        dag_decl_count: decls,
        dag_top_level_decl_count: decls,
        axioms: receipt.axioms().to_vec(),
        lms_leaf_index_q: manifest.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes: Some(receipt.nanoda_stack_size_bytes()),
        nanoda_declarations_checked: Some(decls),
        con_ron_declarations_checked: Some(decls),
        leanchecker_paranoid_passed: Some(true),
        proven_execution_bound: Some(bound),
    };
    Ok((witness, receipt))
}
