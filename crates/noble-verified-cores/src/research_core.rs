//! Verus-verified `#![no_std]` Research Certification, Equivalence,
//! RWKV-7 Tensor Error-Bound, and Constrained-Decode/LSP Core (`noble-research`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Fail-closed error codes for `noble-research` pipelines.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResearchCoreError {
    CertifyOrEquivFailed,
    TensorShapeOrErrorBoundExceeded,
    DecodeOrLspInvalid,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_certify_equiv_ok(
    lean_ok: bool,
    axioms_clean: bool,
    diff_mismatches: u64,
) -> bool {
    lean_ok && axioms_clean && diff_mismatches == 0u64
}

pub open spec fn spec_rwkv_tensor_ok(
    dim: u32,
    layers: u32,
    max_dim: u32,
    max_abs_err_ulps: u32,
    max_allowed_ulps: u32,
) -> bool {
    dim > 0u32 && dim <= max_dim && layers > 0u32 && max_abs_err_ulps <= max_allowed_ulps
}

} // verus!

/// Enforce research certification & equivalence gate (clean Lean proof + zero mismatches).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_certify_equiv_ok(lean_ok, axioms_clean, diff_mismatches),
            res == Ok::<(), ResearchCoreError>(()) <==> spec_certify_equiv_ok(lean_ok, axioms_clean, diff_mismatches),
            res == Err::<(), ResearchCoreError>(ResearchCoreError::CertifyOrEquivFailed) <==> !spec_certify_equiv_ok(lean_ok, axioms_clean, diff_mismatches),
    )
)]
pub fn check_certify_and_equiv_gate(
    lean_ok: bool,
    axioms_clean: bool,
    diff_mismatches: u64,
) -> Result<(), ResearchCoreError> {
    if lean_ok && axioms_clean && diff_mismatches == 0 {
        Ok(())
    } else {
        Err(ResearchCoreError::CertifyOrEquivFailed)
    }
}

/// Enforce RWKV-7 tensor dimension ceiling, non-zero layers, and verified error-bound ULP cap.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_rwkv_tensor_ok(dim, layers, max_dim, max_abs_err_ulps, max_allowed_ulps),
            res == Ok::<(), ResearchCoreError>(()) <==> spec_rwkv_tensor_ok(dim, layers, max_dim, max_abs_err_ulps, max_allowed_ulps),
            res == Err::<(), ResearchCoreError>(ResearchCoreError::TensorShapeOrErrorBoundExceeded)
                <==> !spec_rwkv_tensor_ok(dim, layers, max_dim, max_abs_err_ulps, max_allowed_ulps),
    )
)]
pub fn check_rwkv_tensor_shape_and_error_bound(
    dim: u32,
    layers: u32,
    max_dim: u32,
    max_abs_err_ulps: u32,
    max_allowed_ulps: u32,
) -> Result<(), ResearchCoreError> {
    if dim > 0 && dim <= max_dim && layers > 0 && max_abs_err_ulps <= max_allowed_ulps {
        Ok(())
    } else {
        Err(ResearchCoreError::TensorShapeOrErrorBoundExceeded)
    }
}

/// Enforce constrained-decoding token bounds and LSP document URI validity.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> (token_id < vocab_size && mask_valid && uri_valid),
            res == Ok::<(), ResearchCoreError>(()) <==> (token_id < vocab_size && mask_valid && uri_valid),
            res == Err::<(), ResearchCoreError>(ResearchCoreError::DecodeOrLspInvalid) <==> !(token_id < vocab_size && mask_valid && uri_valid),
    )
)]
pub fn check_lsp_and_constrained_decode_step(
    vocab_size: u32,
    token_id: u32,
    mask_valid: bool,
    uri_valid: bool,
) -> Result<(), ResearchCoreError> {
    if token_id < vocab_size && mask_valid && uri_valid {
        Ok(())
    } else {
        Err(ResearchCoreError::DecodeOrLspInvalid)
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub fn witness_research_core_all_invariants() {
    let r1 = check_certify_and_equiv_gate(true, true, 0u64);
    assert(r1 == Ok::<(), ResearchCoreError>(()));
    let r2 = check_certify_and_equiv_gate(true, false, 0u64);
    assert(r2 == Err::<(), ResearchCoreError>(ResearchCoreError::CertifyOrEquivFailed));
    let r3 = check_certify_and_equiv_gate(true, true, 1u64);
    assert(r3 == Err::<(), ResearchCoreError>(ResearchCoreError::CertifyOrEquivFailed));

    let r4 = check_rwkv_tensor_shape_and_error_bound(2048u32, 24u32, 8192u32, 0u32, 4u32);
    assert(r4 == Ok::<(), ResearchCoreError>(()));
    let r5 = check_rwkv_tensor_shape_and_error_bound(0u32, 24u32, 8192u32, 0u32, 4u32);
    assert(r5 == Err::<(), ResearchCoreError>(ResearchCoreError::TensorShapeOrErrorBoundExceeded));
    let r6 = check_rwkv_tensor_shape_and_error_bound(2048u32, 24u32, 8192u32, 5u32, 4u32);
    assert(r6 == Err::<(), ResearchCoreError>(ResearchCoreError::TensorShapeOrErrorBoundExceeded));

    let r7 = check_lsp_and_constrained_decode_step(65536u32, 42u32, true, true);
    assert(r7 == Ok::<(), ResearchCoreError>(()));
    let r8 = check_lsp_and_constrained_decode_step(65536u32, 65536u32, true, true);
    assert(r8 == Err::<(), ResearchCoreError>(ResearchCoreError::DecodeOrLspInvalid));
    let r9 = check_lsp_and_constrained_decode_step(65536u32, 42u32, false, true);
    assert(r9 == Err::<(), ResearchCoreError>(ResearchCoreError::DecodeOrLspInvalid));
}

} // verus!
