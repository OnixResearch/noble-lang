use crate::{req_wc, WitnessCheckError};
use noble_pcc::{pqc_lms::encode_hex, release::receipt::compute_certified_bound_blake3};
pub const CERTIFIED_BOUND_DIGEST_DOMAIN: &str = "noble-certified-execution-bound/v1";
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct CertifiedExecutionBound {
    unit: &'static str,
    expr_json: String,
    execution_model: &'static str,
    accounting_rule: &'static str,
    theorem_ref: String,
    theorem_digest: String,
    certified_bound_blake3: String,
    receipt_blake3: String,
    claim_id: String,
    artifact_blake3: String,
}
impl CertifiedExecutionBound {
    pub fn from_admitted_npkg_v3(
        admitted: &noble_verify_core::npkg_v3_core::NpkgV3Admitted<'_>,
        execution_model: &'static str,
        steps_const: u64,
        theorem_ref: &str,
    ) -> Result<Self, WitnessCheckError> {
        let trimmed = theorem_ref.trim();
        req_wc!(
            steps_const != u64::MAX,
            "E_BOUND_PLACEHOLDER_FORBIDDEN",
            "u64::MAX placeholder forbidden"
        );
        req_wc!(
            !trimmed.is_empty(),
            "E_BOUND_THEOREM_REF_EMPTY",
            "theorem_ref empty"
        );
        let (unit, rule, expr_json, s) = (
            "inclusive_native_instructions",
            "inclusive_native_insn_count",
            format!("{{\"op\":\"const\",\"value\":\"{steps_const}\"}}"),
            admitted.view().structure(),
        );
        let (rc, cl, ar) = (
            *s.header_blake3(),
            *s.proof_table_blake3(),
            *s.artifact_blake3(),
        );
        let mut h = blake3::Hasher::new();
        h.update(CERTIFIED_BOUND_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        for b in [&rc, &cl, &ar] {
            h.update(b);
        }
        crate::npkg::approval::hash_len_prefixed_strs(
            &mut h,
            &[unit, rule, execution_model, &expr_json, trimmed],
        );
        let [td, cb, rh, ch, ah] = [
            *h.finalize().as_bytes(),
            compute_certified_bound_blake3(
                &cl,
                &ar,
                unit,
                rule,
                execution_model,
                &expr_json,
                trimmed,
            ),
            rc,
            cl,
            ar,
        ]
        .map(|b| encode_hex(&b));
        Ok(Self {
            unit,
            expr_json,
            execution_model,
            accounting_rule: rule,
            theorem_ref: trimmed.into(),
            theorem_digest: td,
            certified_bound_blake3: cb,
            receipt_blake3: rh,
            claim_id: ch,
            artifact_blake3: ah,
        })
    }
}
