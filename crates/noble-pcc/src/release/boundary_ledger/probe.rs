use super::{dn, validate_vermilion_summary, RRes, VermilionCoreBoundarySummary};
use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::probe_api::*;
impl VermilionCoreBoundarySummary {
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
    pub fn none_reported() -> Self {
        Self::mk(ST_NR.into(), false, None, ST_UNK.into(), vec![], [0; 4])
    }
    pub fn from_vermilion_probe_json(raw: &str) -> RRes<Self> {
        let Vpp {
            witness,
            status_span: (ss, se),
            prov_span: (ps, pe),
            zero_smt_spans: zs,
            zero_smt_len: zl,
        } = parse_probe(raw.as_bytes()).map_err(|e| dn(e.error_code(), e.short_tag()))?;
        let w: Bpw = witness;
        let zsmt = zs[..zl].iter().map(|&(a, b)| raw[a..b].into()).collect();
        let ns = [
            w.total_obligations(),
            w.passed_obligations(),
            w.audited_verified_functions(),
            w.audited_verified_obligations(),
        ];
        let out = Self::mk(
            raw[ss..se].into(),
            w.all_fully_verified(),
            w.z3_used(),
            raw[ps..pe].into(),
            zsmt,
            ns,
        );
        validate_vermilion_summary(&out)?;
        Ok(out)
    }
}
