use crate::{
    claim_registry::*, loader_image::*, pcc_elf::ElfRes, pcc_err, release::check::decode_hex_32,
    strict_json::parse_strict_json_as,
};
use noble_ssa_ast::{bytes_to_hex as hex, Blake3Hex, PccElfError};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf},
};
type S = String;
type B3 = [u8; 32];
type U = usize;
pub const PCC_STATIC_PVH_ENTRY_SCHEMA: &str = "noble-pcc-static-pvh-entry/v1";
pub const E_LOADER_RANGE_BLAKE3_MISMATCH: &str = "E_LOADER_RANGE_BLAKE3_MISMATCH";
pub const PCC_CLAIM_BUNDLE_REPORT_SCHEMA: &str = "noble-pcc-claim-bundle-report/v1";
fn b3(raw: &str) -> ElfRes<B3> {
    let h = Blake3Hex::parse(raw).map_err(|_| pcc_err("E_USAGE", raw))?;
    decode_hex_32(h.as_str(), "h").map_err(|e| pcc_err("E_USAGE", e.message))
}
fn ioe(e: std::io::Error) -> PccElfError {
    pcc_err("E_IO", e.to_string())
}
fn cre(e: ClaimRegistryError) -> PccElfError {
    PccElfError::new(e.code, e.message)
}
macro_rules! rep_st {
    (js $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        pub struct $n { $($(pub $f: $t,)+)+ }
    };
    (de $n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct $n { $($($f: $t,)+)+ }
    };
    ($n:ident { $($($f:ident),+ : $t:ty;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $n { $($(pub $f: $t,)+)+ }
    };
}
rep_st!(VerifyStaticPvhEntryArgs {
    elf_path: PathBuf;
    vaddr, len, generation: u64;
    expected_blake3: Option<S>;
});
rep_st!(js StaticPvhEntryReport {
    schema, status, image_blake3, range_blake3: S;
    verified, file_backed, wx_enforced: bool;
    image_generation, vaddr, file_offset, len: u64;
});
pub fn run_verify_static_pvh_entry(a: &VerifyStaticPvhEntryArgs) -> ElfRes<StaticPvhEntryReport> {
    let exp = a
        .expected_blake3
        .as_deref()
        .map(|r| Blake3Hex::parse(r).map_err(|_| pcc_err("E_USAGE", "expected-blake3")))
        .transpose()?;
    let rx =
        LoaderImage::<StaticPvh>::from_bytes(fs::read(&a.elf_path).map_err(ioe)?, a.generation)
            .and_then(|img| img.rx_range(a.vaddr, a.len))
            .map_err(|e| PccElfError::new(e.code, e.message))?;
    let range_blake3 = hex(&rx.range_blake3());
    if let Some(ex) = exp {
        ensure_err!(
            range_blake3 == ex.as_str(),
            pcc_err(E_LOADER_RANGE_BLAKE3_MISMATCH, "mismatch")
        );
    }
    Ok(StaticPvhEntryReport {
        schema: PCC_STATIC_PVH_ENTRY_SCHEMA.into(),
        status: "verified".into(),
        verified: true,
        image_blake3: hex(&rx.image_blake3()),
        image_generation: rx.image_generation(),
        vaddr: rx.vaddr(),
        file_offset: rx.file_offset(),
        len: rx.len(),
        range_blake3,
        file_backed: true,
        wx_enforced: true,
    })
}
rep_st!(js ReleaseKernelQuery {
    spec_id, contract_id, canonical_ssa_blake3, artifact_blake3: B3;
});
rep_st!(js JoinedKernelClaimSummary {
    source_property_claim_id, byte_refinement_claim_id, entry_symbol, spec_id, contract_id,
    abi_id, canonical_ssa_blake3, artifact_blake3, source_observation_model,
    target_observation_model, composition_theorem, provenance: S;
});
rep_st!(js ReleaseClaimBundleReport {
    schema, status, provenance, vault_claim_table: S;
    passed: bool;
    total_records, model_theorem_count, source_property_count, byte_refinement_count,
    image_composition_count, observed_run_count: U;
    joined_kernels: Vec<JoinedKernelClaimSummary>;
});
rep_st!(CheckClaimRegistryArgs {
    registry_path: PathBuf;
    required_kernels: Vec<ReleaseKernelQuery>;
    out_adoc_path: Option<PathBuf>;
});
rep_st!(de ClaimRecordJson {
    claim_id, kind, proposition, artifact_blake3, entry_symbol, spec_id, contract_id,
    abi_id, canonical_ssa_blake3, observation_model, checker_closure: S;
    composition_theorem: Option<S>;
    assumptions, dependencies: Vec<S>;
});
rep_st!(de ClaimRegistryJsonFile { records: Vec<ClaimRecordJson>; });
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
    let raw = fs::read_to_string(path).map_err(ioe)?;
    let ep = "E_CLAIM_REGISTRY_PARSE";
    let file: ClaimRegistryJsonFile =
        parse_strict_json_as(&raw, "E_PCC_DUPLICATE_JSON_KEY", ep, ep, "reg", pcc_err)?;
    let mut reg = ClaimRegistry::new();
    for r in file.records {
        let kind = ClaimKind::all()
            .into_iter()
            .find(|k| k.tag() == r.kind)
            .ok_or_else(|| pcc_err("E_CLAIM_INVALID_KIND", r.kind))?;
        let deps = r
            .dependencies
            .iter()
            .map(|d| b3(d))
            .collect::<ElfRes<Vec<_>>>()?;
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
            dependencies: deps,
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
        let [sp, br, s, c, a, cs, ab] = [
            &j.source_property_claim_id,
            &j.byte_refinement_claim_id,
            &j.spec_id,
            &j.contract_id,
            &j.abi_id,
            &j.canonical_ssa_blake3,
            &j.artifact_blake3,
        ]
        .map(|x| hex(x));
        joined.push(JoinedKernelClaimSummary {
            source_property_claim_id: sp,
            byte_refinement_claim_id: br,
            entry_symbol: j.entry_symbol,
            spec_id: s,
            contract_id: c,
            abi_id: a,
            canonical_ssa_blake3: cs,
            artifact_blake3: ab,
            source_observation_model: j.source_observation_model,
            target_observation_model: j.target_observation_model,
            composition_theorem: j.composition_theorem,
            provenance: j.provenance.tag().into(),
        });
    }
    let kc = reg.kind_counts();
    let prov = if all_rep {
        ClaimProvenance::CheckerReplayed
    } else {
        ClaimProvenance::DeclarativeDisplayOnly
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
