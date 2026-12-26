use crate::{claim_registry::*, loader_image::*, pcc_elf::ElfRes, pcc_err};
use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::rpt_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_report_custody_core::rpt_pub::*;
use noble_ssa_ast::{bytes_to_hex as hex, PccElfError as Pe};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf as Pb},
};
ta!(
    S = String,
    B3 = [u8; 32],
    U = usize,
    PvhA = VerifyStaticPvhEntryArgs,
    PvhR = StaticPvhEntryReport,
    Rkq = ReleaseKernelQuery,
    Jk = JoinedKernelClaimSummary,
    Rcb = ReleaseClaimBundleReport,
    Ccr = CheckClaimRegistryArgs
);
macro_rules! rs {
    ($(#[$m:meta])* $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        $(#[$m])*
        pub struct $n {
            $($(pub $f: $t,)+)+
        }
    };
    (mk $(#[$m:meta])* $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        rs!($(#[$m])* $n { $($($f),+ : $t;)+ });
        impl $n {
            fn mk($($($f: $t),+),+) -> Self {
                Self { $($($f),+),+ }
            }
        }
    };
}
fn re(e: Rce) -> Pe {
    pcc_err(e.error_code(), e.short_tag())
}
fn ioe(e: std::io::Error) -> Pe {
    pcc_err(E_IO, e.to_string())
}
fn cre(e: ClaimRegistryError) -> Pe {
    Pe::new(e.code, e.message)
}
fn unq(r: &str, (a, b): (U, U)) -> ElfRes<S> {
    let s = &r[a..b];
    if s.contains('\\') {
        serde_json::from_str(s).map_err(|e| pcc_err(E_RP, e.to_string()))
    } else {
        Ok(r[a + 1..b - 1].into())
    }
}
rs!(VerifyStaticPvhEntryArgs {
    elf_path: Pb;
    vaddr, len, generation: u64;
    expected_blake3: Option<S>;
});
rs!(mk #[derive(Serialize, Deserialize)] StaticPvhEntryReport {
    schema, status, image_blake3, range_blake3: S;
    verified, file_backed, wx_enforced: bool;
    image_generation, vaddr, file_offset, len: u64;
});
rs!(mk #[derive(Serialize, Deserialize)] ReleaseKernelQuery {
    spec_id, contract_id, canonical_ssa_blake3, artifact_blake3: B3;
});
rs!(mk #[derive(Serialize, Deserialize)] JoinedKernelClaimSummary {
    source_property_claim_id, byte_refinement_claim_id, entry_symbol, spec_id, contract_id,
        abi_id, canonical_ssa_blake3, artifact_blake3, source_observation_model,
        target_observation_model, composition_theorem, provenance: S;
});
rs!(mk #[derive(Serialize, Deserialize)] ReleaseClaimBundleReport {
    schema, status, provenance, vault_claim_table: S;
    passed: bool;
    total_records, model_theorem_count, source_property_count, byte_refinement_count,
        image_composition_count, observed_run_count: U;
    joined_kernels: Vec<Jk>;
});
rs!(CheckClaimRegistryArgs {
    registry_path: Pb;
    required_kernels: Vec<Rkq>;
    out_adoc_path: Option<Pb>;
});
pub fn run_verify_static_pvh_entry(a: &PvhA) -> ElfRes<PvhR> {
    let exp = dec_b3_opt(a.expected_blake3.as_deref().map(str::as_bytes)).map_err(re)?;
    let bytes = fs::read(&a.elf_path).map_err(ioe)?;
    let rx = LoaderImage::<StaticPvh>::from_bytes(bytes, a.generation)
        .and_then(|img| img.rx_range(a.vaddr, a.len))
        .map_err(|e| Pe::new(e.code, e.message))?;
    let h2 = [rx.range_blake3(), rx.image_blake3()];
    let u4 = [
        rx.image_generation(),
        rx.vaddr(),
        rx.file_offset(),
        rx.len(),
    ];
    let w: Prw = v_pvh_arr(exp, h2, u4).map_err(re)?;
    let (ib, rb) = (hex(&w.image_blake3()), hex(&w.range_blake3()));
    Ok(PvhR::mk(
        PCC_STATIC_PVH_ENTRY_SCHEMA.into(),
        ST_VER.into(),
        ib,
        rb,
        true,
        true,
        true,
        w.image_generation(),
        w.vaddr(),
        w.file_offset(),
        w.len(),
    ))
}
pub fn parse_require_kernel_spec(raw: &str) -> ElfRes<Rkq> {
    let [a, b, c, d] = parse_kspec(raw.as_bytes()).map_err(re)?;
    Ok(Rkq::mk(a, b, c, d))
}
pub fn load_claim_registry_json(path: &Path) -> ElfRes<ClaimRegistry> {
    let raw = fs::read_to_string(path).map_err(ioe)?;
    let (rb, mut reg) = (raw.as_bytes(), ClaimRegistry::new());
    let mut pos = parse_reg_hdr(rb).map_err(re)?;
    while let Some(r) = next_reg_rec(rb, pos).map_err(re)? {
        let [claim_id, artifact_blake3, spec_id, contract_id, abi_id, canonical_ssa_blake3] =
            r.digests;
        let (mut assumptions, mut ap) = (vec![], r.assumptions_arr.0);
        while let Some((sp, n)) = next_arr_str(rb, ap, r.assumptions_arr.1).map_err(re)? {
            assumptions.push(unq(&raw, sp)?);
            ap = n;
        }
        let (mut dependencies, mut dp) = (vec![], r.deps_arr.0);
        while let Some((d, n)) = next_arr_b3(rb, dp, r.deps_arr.1).map_err(re)? {
            dependencies.push(d);
            dp = n;
        }
        let [s0, s1, s2, s3] = r.str_spans;
        reg.register(ClaimRecord {
            claim_id,
            kind: r.kind,
            proposition: unq(&raw, s0)?,
            artifact_blake3,
            entry_symbol: unq(&raw, s1)?,
            spec_id,
            contract_id,
            abi_id,
            canonical_ssa_blake3,
            observation_model: unq(&raw, s2)?,
            composition_theorem: r.comp_span.map(|sp| unq(&raw, sp)).transpose()?,
            assumptions,
            checker_closure: unq(&raw, s3)?,
            dependencies,
        })
        .map_err(cre)?;
        pos = r.next_pos;
    }
    Ok(reg)
}
pub fn evaluate_release_claim_bundle(reg: &ClaimRegistry, req: &[Rkq]) -> ElfRes<Rcb> {
    let (mut joined, mut all_rep) = (Vec::with_capacity(req.len()), true);
    for q in req {
        let j = reg
            .require_release_kernel(
                q.spec_id,
                q.contract_id,
                q.canonical_ssa_blake3,
                q.artifact_blake3,
            )
            .map_err(cre)?;
        all_rep = comb_prov(all_rep, j.provenance == ClaimProvenance::CheckerReplayed);
        joined.push(Jk::mk(
            hex(&j.source_property_claim_id),
            hex(&j.byte_refinement_claim_id),
            j.entry_symbol,
            hex(&j.spec_id),
            hex(&j.contract_id),
            hex(&j.abi_id),
            hex(&j.canonical_ssa_blake3),
            hex(&j.artifact_blake3),
            j.source_observation_model,
            j.target_observation_model,
            j.composition_theorem,
            j.provenance.tag().into(),
        ));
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
    let w: Prw = v_bndl6(req.len(), all_rep, c6).map_err(re)?;
    let [m, s, b, i, o] = w.kind_counts();
    Ok(Rcb::mk(
        PCC_CLAIM_BUNDLE_REPORT_SCHEMA.into(),
        ST_PASS.into(),
        w.provenance().tag().into(),
        reg.render_vault_claim_table(),
        true,
        w.total_records(),
        m,
        s,
        b,
        i,
        o,
        joined,
    ))
}
pub fn run_check_claim_registry(a: &Ccr) -> ElfRes<Rcb> {
    let reg = load_claim_registry_json(&a.registry_path)?;
    let rep = evaluate_release_claim_bundle(&reg, &a.required_kernels)?;
    if let Some(out) = &a.out_adoc_path {
        fs::write(out, &rep.vault_claim_table).map_err(ioe)?;
    }
    Ok(rep)
}
