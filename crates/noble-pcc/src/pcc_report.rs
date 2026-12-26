use crate::{
    claim_registry::*, loader_image::*, pcc_elf::ElfRes, pcc_err, strict_json::parse_strict_json_as,
};
use noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::decode_hex32_nostd;
use noble_ssa_ast::{bytes_to_hex as hex, Blake3Hex, PccElfError};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf},
};
ta!(S = String, B3 = [u8; 32], U = usize);
cs!(pub
    PCC_STATIC_PVH_ENTRY_SCHEMA = "noble-pcc-static-pvh-entry/v1",
    E_LOADER_RANGE_BLAKE3_MISMATCH = "E_LOADER_RANGE_BLAKE3_MISMATCH",
    PCC_CLAIM_BUNDLE_REPORT_SCHEMA = "noble-pcc-claim-bundle-report/v1"
);
macro_rules! rs {
    ($($(#[$m:meta])* $v:vis $n:ident { $($fv:vis $($f:ident),+ : $t:ty;)+ })+) => {
        $(#[derive(Clone, Debug, PartialEq, Eq)] $(#[$m])* $v struct $n { $($($fv $f: $t,)+)+ })+
    };
}
fn b3(raw: &str) -> ElfRes<B3> {
    let h = Blake3Hex::parse(raw).map_err(|_| pcc_err("E_USAGE", raw))?;
    decode_hex32_nostd(h.as_str().as_bytes()).map_err(|_| pcc_err("E_USAGE", "h"))
}
fn ioe(e: std::io::Error) -> PccElfError {
    pcc_err("E_IO", e.to_string())
}
fn cre(e: ClaimRegistryError) -> PccElfError {
    PccElfError::new(e.code, e.message)
}
rs!(
    pub VerifyStaticPvhEntryArgs {
        pub elf_path: PathBuf;
        pub vaddr, len, generation: u64;
        pub expected_blake3: Option<S>;
    }
    #[derive(Serialize, Deserialize)]
    pub StaticPvhEntryReport {
        pub schema, status, image_blake3, range_blake3: S;
        pub verified, file_backed, wx_enforced: bool;
        pub image_generation, vaddr, file_offset, len: u64;
    }
    #[derive(Serialize, Deserialize)]
    pub ReleaseKernelQuery {
        pub spec_id, contract_id, canonical_ssa_blake3, artifact_blake3: B3;
    }
    #[derive(Serialize, Deserialize)]
    pub JoinedKernelClaimSummary {
        pub source_property_claim_id, byte_refinement_claim_id, entry_symbol, spec_id, contract_id,
            abi_id, canonical_ssa_blake3, artifact_blake3, source_observation_model,
            target_observation_model, composition_theorem, provenance: S;
    }
    #[derive(Serialize, Deserialize)]
    pub ReleaseClaimBundleReport {
        pub schema, status, provenance, vault_claim_table: S;
        pub passed: bool;
        pub total_records, model_theorem_count, source_property_count, byte_refinement_count,
            image_composition_count, observed_run_count: U;
        pub joined_kernels: Vec<JoinedKernelClaimSummary>;
    }
    pub CheckClaimRegistryArgs {
        pub registry_path: PathBuf;
        pub required_kernels: Vec<ReleaseKernelQuery>;
        pub out_adoc_path: Option<PathBuf>;
    }
);
st!(#[derive(Deserialize)] #[serde(deny_unknown_fields)] ClaimRecordJson {
    claim_id, kind, proposition, artifact_blake3, entry_symbol, spec_id, contract_id, abi_id,
        canonical_ssa_blake3, observation_model, checker_closure: S;
    composition_theorem: Option<S>;
    assumptions, dependencies: Vec<S>;
});
st!(#[derive(Deserialize)] #[serde(deny_unknown_fields)] ClaimRegistryJsonFile { records: Vec<ClaimRecordJson>; });
pub fn run_verify_static_pvh_entry(a: &VerifyStaticPvhEntryArgs) -> ElfRes<StaticPvhEntryReport> {
    let exp = a.expected_blake3.as_deref().map(b3).transpose()?;
    let rx =
        LoaderImage::<StaticPvh>::from_bytes(fs::read(&a.elf_path).map_err(ioe)?, a.generation)
            .and_then(|img| img.rx_range(a.vaddr, a.len))
            .map_err(|e| PccElfError::new(e.code, e.message))?;
    ensure_err!(
        exp.is_none_or(|ex| rx.range_blake3() == ex),
        pcc_err(E_LOADER_RANGE_BLAKE3_MISMATCH, "mismatch")
    );
    Ok(StaticPvhEntryReport {
        schema: PCC_STATIC_PVH_ENTRY_SCHEMA.into(),
        status: "verified".into(),
        verified: true,
        image_blake3: hex(&rx.image_blake3()),
        image_generation: rx.image_generation(),
        vaddr: rx.vaddr(),
        file_offset: rx.file_offset(),
        len: rx.len(),
        range_blake3: hex(&rx.range_blake3()),
        file_backed: true,
        wx_enforced: true,
    })
}
pub fn parse_require_kernel_spec(raw: &str) -> ElfRes<ReleaseKernelQuery> {
    let [s, c, a, b]: [&str; 4] = raw
        .split(':')
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| pcc_err("E_USAGE", "4 digests"))?;
    Ok(ReleaseKernelQuery {
        spec_id: b3(s)?,
        contract_id: b3(c)?,
        canonical_ssa_blake3: b3(a)?,
        artifact_blake3: b3(b)?,
    })
}
pub fn load_claim_registry_json(path: &Path) -> ElfRes<ClaimRegistry> {
    let ep = "E_CLAIM_REGISTRY_PARSE";
    let file: ClaimRegistryJsonFile = parse_strict_json_as(
        &fs::read_to_string(path).map_err(ioe)?,
        "E_PCC_DUPLICATE_JSON_KEY",
        ep,
        ep,
        "reg",
        pcc_err,
    )?;
    let mut reg = ClaimRegistry::new();
    for r in file.records {
        let kind = ClaimKind::all()
            .into_iter()
            .find(|k| k.tag() == r.kind)
            .ok_or_else(|| pcc_err("E_CLAIM_INVALID_KIND", r.kind))?;
        reg.register(ClaimRecord {
            claim_id: b3(&r.claim_id)?,
            kind,
            proposition: r.proposition,
            artifact_blake3: b3(&r.artifact_blake3)?,
            entry_symbol: r.entry_symbol,
            spec_id: b3(&r.spec_id)?,
            contract_id: b3(&r.contract_id)?,
            abi_id: b3(&r.abi_id)?,
            canonical_ssa_blake3: b3(&r.canonical_ssa_blake3)?,
            observation_model: r.observation_model,
            composition_theorem: r.composition_theorem,
            assumptions: r.assumptions,
            checker_closure: r.checker_closure,
            dependencies: r
                .dependencies
                .iter()
                .map(|d| b3(d))
                .collect::<ElfRes<_>>()?,
        })
        .map_err(cre)?;
    }
    Ok(reg)
}
pub fn evaluate_release_claim_bundle(
    reg: &ClaimRegistry,
    req: &[ReleaseKernelQuery],
) -> ElfRes<ReleaseClaimBundleReport> {
    ensure_err!(
        !req.is_empty(),
        pcc_err("E_CLAIM_NO_REQUIRED_KERNELS", "empty")
    );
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
        all_rep &= j.provenance == ClaimProvenance::CheckerReplayed;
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
            provenance: j.provenance.tag().into(),
        });
    }
    let kc = reg.kind_counts();
    use ClaimProvenance::*;
    let prov = if all_rep {
        CheckerReplayed
    } else {
        DeclarativeDisplayOnly
    };
    Ok(ReleaseClaimBundleReport {
        schema: PCC_CLAIM_BUNDLE_REPORT_SCHEMA.into(),
        status: "passed".into(),
        passed: true,
        provenance: prov.tag().into(),
        total_records: kc.total,
        model_theorem_count: kc.model_theorem,
        source_property_count: kc.source_property,
        byte_refinement_count: kc.byte_refinement,
        image_composition_count: kc.image_composition,
        observed_run_count: kc.observed_run,
        joined_kernels: joined,
        vault_claim_table: reg.render_vault_claim_table(),
    })
}
pub fn run_check_claim_registry(a: &CheckClaimRegistryArgs) -> ElfRes<ReleaseClaimBundleReport> {
    let rep = evaluate_release_claim_bundle(
        &load_claim_registry_json(&a.registry_path)?,
        &a.required_kernels,
    )?;
    if let Some(out) = &a.out_adoc_path {
        fs::write(out, &rep.vault_claim_table).map_err(ioe)?;
    }
    Ok(rep)
}
