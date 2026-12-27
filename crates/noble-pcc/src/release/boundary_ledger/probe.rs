use super::{dn, validate_vermilion_summary, RRes, VermilionCoreBoundarySummary};
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::probe_api::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_slice_owned(raw: &str, a: usize, b: usize) -> String {
    if a <= b && b <= raw.len() && raw.is_char_boundary(a) && raw.is_char_boundary(b) {
        let (_, tail) = raw.split_at(a);
        let len = b - a;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid.to_owned();
        }
    }
    String::new()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VermilionCoreBoundarySummary {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn mk(
        st: String,
        full: bool,
        z3: Option<bool>,
        pst: String,
        zsmt: Vec<String>,
        ns: [u64; 4],
    ) -> Self {
        Self {
            status: st,
            all_target_modules_fully_verified: full,
            z3_used_for_lean_verified_obligations: z3,
            solver_provenance_status: pst,
            zero_smt_discharge_modules: zsmt,
            total_obligations: ns[0],
            passed_obligations: ns[1],
            audited_verified_functions: ns[2],
            audited_verified_obligations: ns[3],
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn none_reported() -> Self {
        Self::mk(
            ST_NR.to_owned(),
            false,
            None,
            ST_UNK.to_owned(),
            Vec::new(),
            [0u64; 4],
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_vermilion_probe_json(raw: &str) -> RRes<Self> {
        let Vpp {
            witness,
            status_span: (ss, se),
            prov_span: (ps, pe),
            zero_smt_spans: zs,
            zero_smt_len: zl,
        } = match parse_probe(raw.as_bytes()) {
            Ok(v) => v,
            Err(e) => return Err(dn(e.error_code(), e.short_tag().to_owned())),
        };
        let w: Bpw = witness;
        let mut zsmt: Vec<String> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= zl, decreases if zl > i { zl - i } else { 0 }))]
        while i < zl && i < zs.len() {
            let (a, b) = zs[i];
            zsmt.push(str_slice_owned(raw, a, b));
            i = i + 1;
        }
        let ns = [
            w.total_obligations(),
            w.passed_obligations(),
            w.audited_verified_functions(),
            w.audited_verified_obligations(),
        ];
        let out = Self::mk(
            str_slice_owned(raw, ss, se),
            w.all_fully_verified(),
            w.z3_used(),
            str_slice_owned(raw, ps, pe),
            zsmt,
            ns,
        );
        validate_vermilion_summary(&out)?;
        Ok(out)
    }
}
