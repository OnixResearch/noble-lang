use crate::{hex32, npkg::approval::hash_len_prefixed_strs, req_all, trim_ascii, WRes};
use alloc::{borrow::ToOwned, string::String};
use noble_pcc::release::receipt::compute_certified_bound_blake3 as cb_b3;
use noble_pcc_elf_core::tcb_parsers::ssa_ast_recipe_core::CoreDomainHasher;
use noble_verify_core::ports::{concat_strs, u64_to_decimal_string, JsonWriter};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type S = String;
type SS = &'static str;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CERTIFIED_BOUND_DIGEST_DOMAIN: SS = "noble-certified-execution-bound/v1";

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedExecutionBound {
    pub unit: SS,
    pub execution_model: SS,
    pub accounting_rule: SS,
    pub expr_json: S,
    pub theorem_ref: S,
    pub theorem_digest: S,
    pub certified_bound_blake3: S,
    pub receipt_blake3: S,
    pub claim_id: S,
    pub artifact_blake3: S,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CertifiedExecutionBound {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        w.begin_obj();
        w.field_str("unit", self.unit);
        w.field_str("execution_model", self.execution_model);
        w.field_str("accounting_rule", self.accounting_rule);
        w.field_str("expr_json", self.expr_json.as_str());
        w.field_str("theorem_ref", self.theorem_ref.as_str());
        w.field_str("theorem_digest", self.theorem_digest.as_str());
        w.field_str(
            "certified_bound_blake3",
            self.certified_bound_blake3.as_str(),
        );
        w.field_str("receipt_blake3", self.receipt_blake3.as_str());
        w.field_str("claim_id", self.claim_id.as_str());
        w.field_str("artifact_blake3", self.artifact_blake3.as_str());
        w.end_obj();
        w.finish()
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_admitted_npkg_v3(
        adm: &noble_verify_core::npkg_v3_core::NpkgV3Admitted<'_>,
        execution_model: SS,
        steps: u64,
        tref: &str,
    ) -> WRes<Self> {
        let tr = trim_ascii(tref);
        req_all(&[
            (steps != u64::MAX, "E_BOUND_PLACEHOLDER_FORBIDDEN"),
            (!tr.is_empty(), "E_BOUND_THEOREM_REF_EMPTY"),
        ])?;
        let unit = "inclusive_native_instructions";
        let rule = "inclusive_native_insn_count";
        let steps_s = u64_to_decimal_string(steps);
        let ej = concat_strs(&["{\"op\":\"const\",\"value\":\"", steps_s.as_str(), "\"}"]);
        let s = adm.view().structure();
        let rc = *s.header_blake3();
        let cl = *s.proof_table_blake3();
        let ar = *s.artifact_blake3();
        let mut h = CoreDomainHasher::new_domain(CERTIFIED_BOUND_DIGEST_DOMAIN.as_bytes());
        h.update_bytes(&rc);
        h.update_bytes(&cl);
        h.update_bytes(&ar);
        hash_len_prefixed_strs(&mut h, &[unit, rule, execution_model, ej.as_str(), tr]);
        let td_b = h.finalize();
        let cb_b = cb_b3(&cl, &ar, unit, rule, execution_model, ej.as_str(), tr);
        Ok(Self {
            unit,
            expr_json: ej,
            execution_model,
            accounting_rule: rule,
            theorem_ref: tr.to_owned(),
            theorem_digest: hex32(&td_b),
            certified_bound_blake3: hex32(&cb_b),
            receipt_blake3: hex32(&rc),
            claim_id: hex32(&cl),
            artifact_blake3: hex32(&ar),
        })
    }
}
