use crate::{hex32, npkg::approval::hash_len_prefixed_strs, req_all, WRes};
use noble_pcc::release::receipt::compute_certified_bound_blake3 as cb_b3;
type S = String;
type SS = &'static str;
pub const CERTIFIED_BOUND_DIGEST_DOMAIN: SS = "noble-certified-execution-bound/v1";
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct CertifiedExecutionBound {
    unit: SS,
    expr_json: S,
    execution_model: SS,
    accounting_rule: SS,
    theorem_ref: S,
    theorem_digest: S,
    certified_bound_blake3: S,
    receipt_blake3: S,
    claim_id: S,
    artifact_blake3: S,
}
impl CertifiedExecutionBound {
    pub fn from_admitted_npkg_v3(
        adm: &noble_verify_core::npkg_v3_core::NpkgV3Admitted<'_>,
        execution_model: SS,
        steps: u64,
        tref: &str,
    ) -> WRes<Self> {
        let tr = tref.trim();
        req_all(&[
            (steps != u64::MAX, "E_BOUND_PLACEHOLDER_FORBIDDEN"),
            (!tr.is_empty(), "E_BOUND_THEOREM_REF_EMPTY"),
        ])?;
        let (unit, rule, ej, s) = (
            "inclusive_native_instructions",
            "inclusive_native_insn_count",
            format!("{{\"op\":\"const\",\"value\":\"{steps}\"}}"),
            adm.view().structure(),
        );
        let [rc, cl, ar] = [
            *s.header_blake3(),
            *s.proof_table_blake3(),
            *s.artifact_blake3(),
        ];
        let mut h = blake3::Hasher::new();
        h.update(CERTIFIED_BOUND_DIGEST_DOMAIN.as_bytes());
        h.update(&[0]);
        for b in [&rc, &cl, &ar] {
            h.update(b);
        }
        hash_len_prefixed_strs(&mut h, &[unit, rule, execution_model, &ej, tr]);
        let [td, cb, rh, ch, ah] = [
            *h.finalize().as_bytes(),
            cb_b3(&cl, &ar, unit, rule, execution_model, &ej, tr),
            rc,
            cl,
            ar,
        ]
        .map(|b| hex32(&b));
        Ok(Self {
            unit,
            expr_json: ej,
            execution_model,
            accounting_rule: rule,
            theorem_ref: tr.into(),
            theorem_digest: td,
            certified_bound_blake3: cb,
            receipt_blake3: rh,
            claim_id: ch,
            artifact_blake3: ah,
        })
    }
}
