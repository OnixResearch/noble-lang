use crate::{claim_registry::*, loader_image::*, pcc_elf::ElfRes, pcc_err};
use alloc::{borrow::ToOwned, string::String, vec::Vec};
use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::rpt_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::rpt_pub::*;
use noble_ssa_ast::{bytes_to_hex as hex, PccElfError as Pe};
use noble_verify_core::{
    option_b_dag::decode_utf8_string,
    ports::{HostIoError, HostIoPort, JsonWriter},
    witness_envelope::mini_json::parse_strict_json,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn re(e: Rce) -> Pe {
    pcc_err(e.error_code(), e.short_tag().to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ioe(e: HostIoError) -> Pe {
    pcc_err(E_IO, e.message)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn cre(e: ClaimRegistryError) -> Pe {
    Pe::new(e.code, e.message)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_slice_sub<'a>(r: &'a str, a: usize, b: usize) -> &'a str {
    if a <= b && b <= r.len() && r.is_char_boundary(a) && r.is_char_boundary(b) {
        let (_, tail) = r.split_at(a);
        let len = b - a;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid;
        }
    }
    ""
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn has_backslash(b: &[u8]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= b@.len(), decreases b@.len() - i))]
    while i < b.len() {
        if b[i] == 0x5Cu8 {
            return true;
        }
        i = i + 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn unq(r: &str, sp: (usize, usize)) -> ElfRes<String> {
    let (a, b) = sp;
    let s = str_slice_sub(r, a, b);
    if has_backslash(s.as_bytes()) {
        let jv = match parse_strict_json(s) {
            Ok(v) => v,
            Err(_) => return Err(pcc_err(E_RP, "json string".to_owned())),
        };
        match jv.as_str() {
            Ok(un) => Ok(un.to_owned()),
            Err(_) => Err(pcc_err(E_RP, "json string".to_owned())),
        }
    } else if a < b && a + 1 <= b && b >= 1 {
        Ok(str_slice_sub(r, a + 1, b - 1).to_owned())
    } else {
        Ok(String::new())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyStaticPvhEntryArgs {
    pub elf_path: String,
    pub vaddr: u64,
    pub len: u64,
    pub generation: u64,
    pub expected_blake3: Option<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StaticPvhEntryReport {
    pub schema: String,
    pub status: String,
    pub image_blake3: String,
    pub range_blake3: String,
    pub verified: bool,
    pub file_backed: bool,
    pub wx_enforced: bool,
    pub image_generation: u64,
    pub vaddr: u64,
    pub file_offset: u64,
    pub len: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StaticPvhEntryReport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("schema", self.schema.as_str());
        w.field_str("status", self.status.as_str());
        w.field_str("image_blake3", self.image_blake3.as_str());
        w.field_str("range_blake3", self.range_blake3.as_str());
        w.field_bool("verified", self.verified);
        w.field_bool("file_backed", self.file_backed);
        w.field_bool("wx_enforced", self.wx_enforced);
        w.field_u64("image_generation", self.image_generation);
        w.field_u64("vaddr", self.vaddr);
        w.field_u64("file_offset", self.file_offset);
        w.field_u64("len", self.len);
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string_pretty(&self) -> String {
        let mut w = JsonWriter::new(true);
        self.write_json(&mut w);
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseKernelQuery {
    pub spec_id: B3,
    pub contract_id: B3,
    pub canonical_ssa_blake3: B3,
    pub artifact_blake3: B3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinedKernelClaimSummary {
    pub source_property_claim_id: String,
    pub byte_refinement_claim_id: String,
    pub entry_symbol: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub canonical_ssa_blake3: String,
    pub artifact_blake3: String,
    pub source_observation_model: String,
    pub target_observation_model: String,
    pub composition_theorem: String,
    pub provenance: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl JoinedKernelClaimSummary {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str(
            "source_property_claim_id",
            self.source_property_claim_id.as_str(),
        );
        w.field_str(
            "byte_refinement_claim_id",
            self.byte_refinement_claim_id.as_str(),
        );
        w.field_str("entry_symbol", self.entry_symbol.as_str());
        w.field_str("spec_id", self.spec_id.as_str());
        w.field_str("contract_id", self.contract_id.as_str());
        w.field_str("abi_id", self.abi_id.as_str());
        w.field_str("canonical_ssa_blake3", self.canonical_ssa_blake3.as_str());
        w.field_str("artifact_blake3", self.artifact_blake3.as_str());
        w.field_str(
            "source_observation_model",
            self.source_observation_model.as_str(),
        );
        w.field_str(
            "target_observation_model",
            self.target_observation_model.as_str(),
        );
        w.field_str("composition_theorem", self.composition_theorem.as_str());
        w.field_str("provenance", self.provenance.as_str());
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseClaimBundleReport {
    pub schema: String,
    pub status: String,
    pub provenance: String,
    pub vault_claim_table: String,
    pub passed: bool,
    pub total_records: usize,
    pub model_theorem_count: usize,
    pub source_property_count: usize,
    pub byte_refinement_count: usize,
    pub image_composition_count: usize,
    pub observed_run_count: usize,
    pub joined_kernels: Vec<JoinedKernelClaimSummary>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleaseClaimBundleReport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("schema", self.schema.as_str());
        w.field_str("status", self.status.as_str());
        w.field_str("provenance", self.provenance.as_str());
        w.field_str("vault_claim_table", self.vault_claim_table.as_str());
        w.field_bool("passed", self.passed);
        w.field_usize("total_records", self.total_records);
        w.field_usize("model_theorem_count", self.model_theorem_count);
        w.field_usize("source_property_count", self.source_property_count);
        w.field_usize("byte_refinement_count", self.byte_refinement_count);
        w.field_usize("image_composition_count", self.image_composition_count);
        w.field_usize("observed_run_count", self.observed_run_count);
        w.field_begin_arr("joined_kernels");
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.joined_kernels@.len(), decreases self.joined_kernels@.len() - i))]
        while i < self.joined_kernels.len() {
            self.joined_kernels[i].write_json(w);
            i = i + 1;
        }
        w.end_arr();
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string_pretty(&self) -> String {
        let mut w = JsonWriter::new(true);
        self.write_json(&mut w);
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckClaimRegistryArgs {
    pub registry_path: String,
    pub required_kernels: Vec<ReleaseKernelQuery>,
    pub out_adoc_path: Option<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_verify_static_pvh_entry<P: HostIoPort>(
    io: &P,
    a: &VerifyStaticPvhEntryArgs,
) -> ElfRes<StaticPvhEntryReport> {
    let exp_bytes = match &a.expected_blake3 {
        Some(s) => Some(s.as_str().as_bytes()),
        None => None,
    };
    let exp = match dec_b3_opt(exp_bytes) {
        Ok(v) => v,
        Err(e) => return Err(re(e)),
    };
    let bytes = match io.read_file(a.elf_path.as_str(), None) {
        Ok(v) => v,
        Err(e) => return Err(ioe(e)),
    };
    let img = match LoaderImage::<StaticPvh>::from_bytes(bytes, a.generation) {
        Ok(v) => v,
        Err(e) => return Err(Pe::new(e.code, e.message)),
    };
    let rx = match img.rx_range(a.vaddr, a.len) {
        Ok(v) => v,
        Err(e) => return Err(Pe::new(e.code, e.message)),
    };
    let h2 = [rx.range_blake3(), rx.image_blake3()];
    let u4 = [
        rx.image_generation(),
        rx.vaddr(),
        rx.file_offset(),
        rx.len(),
    ];
    let w: Prw = match v_pvh_arr(exp, h2, u4) {
        Ok(v) => v,
        Err(e) => return Err(re(e)),
    };
    Ok(StaticPvhEntryReport {
        schema: PCC_STATIC_PVH_ENTRY_SCHEMA.to_owned(),
        status: ST_VER.to_owned(),
        image_blake3: hex(&w.image_blake3()),
        range_blake3: hex(&w.range_blake3()),
        verified: true,
        file_backed: true,
        wx_enforced: true,
        image_generation: w.image_generation(),
        vaddr: w.vaddr(),
        file_offset: w.file_offset(),
        len: w.len(),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_require_kernel_spec(raw: &str) -> ElfRes<ReleaseKernelQuery> {
    let arr = match parse_kspec(raw.as_bytes()) {
        Ok(v) => v,
        Err(e) => return Err(re(e)),
    };
    Ok(ReleaseKernelQuery {
        spec_id: arr[0],
        contract_id: arr[1],
        canonical_ssa_blake3: arr[2],
        artifact_blake3: arr[3],
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn load_claim_registry_json<P: HostIoPort>(io: &P, path: &str) -> ElfRes<ClaimRegistry> {
    let bytes = match io.read_file(path, None) {
        Ok(v) => v,
        Err(e) => return Err(ioe(e)),
    };
    let raw_owned = match decode_utf8_string(bytes.as_slice()) {
        Some(s) => s,
        None => return Err(pcc_err(E_IO, "invalid utf8".to_owned())),
    };
    let raw = raw_owned.as_str();
    let rb = raw.as_bytes();
    let mut reg = ClaimRegistry::new();
    let mut pos = match parse_reg_hdr(rb) {
        Ok(v) => v,
        Err(e) => return Err(re(e)),
    };
    let mut guard: usize = 0;
    let max_recs: usize = 65_536;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant guard <= max_recs, decreases max_recs - guard))]
    while guard < max_recs {
        let r = match next_reg_rec(rb, pos) {
            Ok(Some(v)) => v,
            Ok(None) => break,
            Err(e) => return Err(re(e)),
        };
        let mut assumptions: Vec<String> = Vec::new();
        let mut ap = r.assumptions_arr.0;
        let mut ag: usize = 0;
        let max_a: usize = 4096;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ag <= max_a, decreases max_a - ag))]
        while ag < max_a {
            match next_arr_str(rb, ap, r.assumptions_arr.1) {
                Ok(Some((sp, n))) => {
                    assumptions.push(unq(raw, sp)?);
                    ap = n;
                }
                Ok(None) => break,
                Err(e) => return Err(re(e)),
            }
            ag = ag + 1;
        }
        let mut dependencies: Vec<B3> = Vec::new();
        let mut dp = r.deps_arr.0;
        let mut dg: usize = 0;
        let max_d: usize = 4096;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant dg <= max_d, decreases max_d - dg))]
        while dg < max_d {
            match next_arr_b3(rb, dp, r.deps_arr.1) {
                Ok(Some((d, n))) => {
                    dependencies.push(d);
                    dp = n;
                }
                Ok(None) => break,
                Err(e) => return Err(re(e)),
            }
            dg = dg + 1;
        }
        let comp = match r.comp_span {
            Some(sp) => Some(unq(raw, sp)?),
            None => None,
        };
        match reg.register(ClaimRecord {
            claim_id: r.digests[0],
            kind: r.kind,
            proposition: unq(raw, r.str_spans[0])?,
            artifact_blake3: r.digests[1],
            entry_symbol: unq(raw, r.str_spans[1])?,
            spec_id: r.digests[2],
            contract_id: r.digests[3],
            abi_id: r.digests[4],
            canonical_ssa_blake3: r.digests[5],
            observation_model: unq(raw, r.str_spans[2])?,
            composition_theorem: comp,
            assumptions,
            checker_closure: unq(raw, r.str_spans[3])?,
            dependencies,
        }) {
            Ok(()) => {}
            Err(e) => return Err(cre(e)),
        }
        pos = r.next_pos;
        guard = guard + 1;
    }
    Ok(reg)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn evaluate_release_claim_bundle(
    reg: &ClaimRegistry,
    req: &[ReleaseKernelQuery],
) -> ElfRes<ReleaseClaimBundleReport> {
    let mut joined: Vec<JoinedKernelClaimSummary> = Vec::new();
    let mut all_rep = true;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= req@.len(), decreases req@.len() - i))]
    while i < req.len() {
        let q = &req[i];
        let j = match reg.require_release_kernel(
            q.spec_id,
            q.contract_id,
            q.canonical_ssa_blake3,
            q.artifact_blake3,
        ) {
            Ok(v) => v,
            Err(e) => return Err(cre(e)),
        };
        all_rep = comb_prov(
            all_rep,
            matches!(j.provenance, ClaimProvenance::CheckerReplayed),
        );
        joined.push(JoinedKernelClaimSummary {
            source_property_claim_id: hex(&j.source_property_claim_id),
            byte_refinement_claim_id: hex(&j.byte_refinement_claim_id),
            entry_symbol: j.entry_symbol,
            spec_id: hex(&j.spec_id),
            contract_id: hex(&j.contract_id),
            abi_id: hex(&j.abi_id),
            canonical_ssa_blake3: hex(&j.canonical_ssa_blake3),
            artifact_blake3: hex(&j.artifact_blake3),
            source_observation_model: j.source_observation_model,
            target_observation_model: j.target_observation_model,
            composition_theorem: j.composition_theorem,
            provenance: j.provenance.tag().to_owned(),
        });
        i = i + 1;
    }
    let kc = reg.kind_counts();
    let c6 = [
        kc.total,
        kc.model_theorem,
        kc.source_property,
        kc.byte_refinement,
        kc.image_composition,
        kc.observed_run,
    ];
    let w: Prw = match v_bndl6(req.len(), all_rep, c6) {
        Ok(v) => v,
        Err(e) => return Err(re(e)),
    };
    let kcs = w.kind_counts();
    Ok(ReleaseClaimBundleReport {
        schema: PCC_CLAIM_BUNDLE_REPORT_SCHEMA.to_owned(),
        status: ST_PASS.to_owned(),
        provenance: w.provenance().tag().to_owned(),
        vault_claim_table: reg.render_vault_claim_table(),
        passed: true,
        total_records: w.total_records(),
        model_theorem_count: kcs[0],
        source_property_count: kcs[1],
        byte_refinement_count: kcs[2],
        image_composition_count: kcs[3],
        observed_run_count: kcs[4],
        joined_kernels: joined,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_check_claim_registry<P: HostIoPort>(
    io: &P,
    a: &CheckClaimRegistryArgs,
) -> ElfRes<ReleaseClaimBundleReport> {
    let reg = load_claim_registry_json(io, a.registry_path.as_str())?;
    let rep = evaluate_release_claim_bundle(&reg, a.required_kernels.as_slice())?;
    if let Some(out) = &a.out_adoc_path {
        match io.write_file(
            out.as_str(),
            rep.vault_claim_table.as_str().as_bytes(),
            false,
            None,
        ) {
            Ok(()) => {}
            Err(e) => return Err(ioe(e)),
        }
    }
    Ok(rep)
}
