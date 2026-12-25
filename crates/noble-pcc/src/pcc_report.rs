use crate::{
    claim_registry::{ClaimKind, ClaimKindCounts, ClaimProvenance, ClaimRecord, ClaimRegistry},
    loader_image::{LoaderImage, StaticPvh},
    release::check::decode_hex_32,
    strict_json::parse_strict_json_as,
};
use noble_ssa_ast::{bytes_to_hex, Blake3Hex, PccElfError};
use serde::{Deserialize, Serialize};
use std::{
    fs,
    path::{Path, PathBuf},
};
pub const PCC_STATIC_PVH_ENTRY_SCHEMA: &str = "noble-pcc-static-pvh-entry/v1";
pub const E_LOADER_RANGE_BLAKE3_MISMATCH: &str = "E_LOADER_RANGE_BLAKE3_MISMATCH";
pub const PCC_CLAIM_BUNDLE_REPORT_SCHEMA: &str = "noble-pcc-claim-bundle-report/v1";
fn pcc_err(code: &'static str, msg: impl Into<String>) -> PccElfError {
    PccElfError::new(code, msg.into())
}
fn parse_b3(raw: &str, f: &str) -> Result<[u8; 32], PccElfError> {
    decode_hex_32(
        Blake3Hex::parse(raw)
            .map_err(|_| pcc_err("E_USAGE", format!("invalid 64-hex `{f}`: `{raw}`")))?
            .as_str(),
        f,
    )
    .map_err(|e| pcc_err("E_USAGE", e.message))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyStaticPvhEntryArgs {
    pub elf_path: PathBuf,
    pub vaddr: u64,
    pub len: u64,
    pub expected_blake3: Option<String>,
    pub generation: u64,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticPvhEntryReport {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub image_blake3: String,
    pub image_generation: u64,
    pub vaddr: u64,
    pub file_offset: u64,
    pub len: u64,
    pub range_blake3: String,
    pub file_backed: bool,
    pub wx_enforced: bool,
}
pub fn run_verify_static_pvh_entry(
    args: &VerifyStaticPvhEntryArgs,
) -> Result<StaticPvhEntryReport, PccElfError> {
    let VerifyStaticPvhEntryArgs {
        elf_path,
        vaddr,
        len,
        expected_blake3,
        generation,
    } = args;
    let exp_hex = expected_blake3
        .as_deref()
        .map(|r| {
            Blake3Hex::parse(r)
                .map_err(|_| pcc_err("E_USAGE", format!("invalid --expected-blake3 `{r}`")))
        })
        .transpose()?;
    let rx = LoaderImage::<StaticPvh>::from_bytes(
        fs::read(elf_path)
            .map_err(|e| pcc_err("E_IO", format!("read ELF `{}`: {e}", elf_path.display())))?,
        *generation,
    )
    .and_then(|img| img.rx_range(*vaddr, *len))
    .map_err(|e| PccElfError::new(e.code, e.message))?;
    let range_blake3 = bytes_to_hex(&rx.range_blake3());
    if let Some(exp) = exp_hex {
        ensure_err!(
            range_blake3 == exp.as_str(),
            pcc_err(
                E_LOADER_RANGE_BLAKE3_MISMATCH,
                format!(
                    "static PVH RX [0x{:x}..+0x{:x}) BLAKE3 `{range_blake3}` != `{}`",
                    rx.vaddr(),
                    rx.len(),
                    exp.as_str()
                )
            )
        );
    }
    Ok(StaticPvhEntryReport {
        schema: PCC_STATIC_PVH_ENTRY_SCHEMA.into(),
        status: "verified".into(),
        verified: true,
        image_blake3: bytes_to_hex(&rx.image_blake3()),
        image_generation: rx.image_generation(),
        vaddr: rx.vaddr(),
        file_offset: rx.file_offset(),
        len: rx.len(),
        range_blake3,
        file_backed: true,
        wx_enforced: true,
    })
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseKernelQuery {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseClaimBundleReport {
    pub schema: String,
    pub status: String,
    pub passed: bool,
    pub provenance: String,
    pub total_records: usize,
    pub model_theorem_count: usize,
    pub source_property_count: usize,
    pub byte_refinement_count: usize,
    pub image_composition_count: usize,
    pub observed_run_count: usize,
    pub joined_kernels: Vec<JoinedKernelClaimSummary>,
    pub vault_claim_table: String,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckClaimRegistryArgs {
    pub registry_path: PathBuf,
    pub required_kernels: Vec<ReleaseKernelQuery>,
    pub out_adoc_path: Option<PathBuf>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRecordJson {
    claim_id: String,
    kind: String,
    proposition: String,
    artifact_blake3: String,
    entry_symbol: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    canonical_ssa_blake3: String,
    observation_model: String,
    composition_theorem: Option<String>,
    assumptions: Vec<String>,
    checker_closure: String,
    dependencies: Vec<String>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRegistryJsonFile {
    records: Vec<ClaimRecordJson>,
}
pub fn parse_require_kernel_spec(raw: &str) -> Result<ReleaseKernelQuery, PccElfError> {
    let [s, c, a, b]: [&str; 4] = raw.split(':').collect::<Vec<_>>().try_into().map_err(|_| {
        pcc_err(
            "E_USAGE",
            format!("--require-kernel expects 4 colon-separated digests, got `{raw}`"),
        )
    })?;
    Ok(ReleaseKernelQuery {
        spec_id: parse_b3(s, "require_kernel.spec_id")?,
        contract_id: parse_b3(c, "require_kernel.contract_id")?,
        canonical_ssa_blake3: parse_b3(a, "require_kernel.canonical_ssa_blake3")?,
        artifact_blake3: parse_b3(b, "require_kernel.artifact_blake3")?,
    })
}
pub fn load_claim_registry_json(path: &Path) -> Result<ClaimRegistry, PccElfError> {
    let (file, mut reg): (ClaimRegistryJsonFile, _) = (
        parse_strict_json_as(
            &fs::read_to_string(path).map_err(|e| {
                pcc_err(
                    "E_IO",
                    format!("read claim registry `{}`: {e}", path.display()),
                )
            })?,
            "E_PCC_DUPLICATE_JSON_KEY",
            "E_CLAIM_REGISTRY_PARSE",
            "E_CLAIM_REGISTRY_PARSE",
            "claim registry",
            pcc_err,
        )?,
        ClaimRegistry::new(),
    );
    for ClaimRecordJson {
        claim_id,
        kind,
        proposition,
        artifact_blake3,
        entry_symbol,
        spec_id,
        contract_id,
        abi_id,
        canonical_ssa_blake3,
        observation_model,
        composition_theorem,
        assumptions,
        checker_closure,
        dependencies,
    } in file.records
    {
        let kind = ClaimKind::all()
            .into_iter()
            .find(|k| k.tag() == kind)
            .ok_or_else(|| {
                pcc_err(
                    "E_CLAIM_INVALID_KIND",
                    format!("unsupported ClaimKind `{kind}`"),
                )
            })?;
        reg.register(ClaimRecord {
            claim_id: parse_b3(&claim_id, "claim.claim_id")?,
            kind,
            proposition,
            artifact_blake3: parse_b3(&artifact_blake3, "claim.artifact_blake3")?,
            entry_symbol,
            spec_id: parse_b3(&spec_id, "claim.spec_id")?,
            contract_id: parse_b3(&contract_id, "claim.contract_id")?,
            abi_id: parse_b3(&abi_id, "claim.abi_id")?,
            canonical_ssa_blake3: parse_b3(&canonical_ssa_blake3, "claim.canonical_ssa_blake3")?,
            observation_model,
            composition_theorem,
            assumptions,
            checker_closure,
            dependencies: dependencies
                .iter()
                .map(|d| parse_b3(d, "claim.dependency"))
                .collect::<Result<Vec<_>, _>>()?,
        })
        .map_err(|e| PccElfError::new(e.code, e.message))?;
    }
    Ok(reg)
}
pub fn evaluate_release_claim_bundle(
    registry: &ClaimRegistry,
    required_kernels: &[ReleaseKernelQuery],
) -> Result<ReleaseClaimBundleReport, PccElfError> {
    ensure_err!(
        !required_kernels.is_empty(),
        pcc_err(
            "E_CLAIM_NO_REQUIRED_KERNELS",
            "requires at least one required kernel"
        )
    );
    let (mut joined_kernels, mut all_replayed) = (Vec::with_capacity(required_kernels.len()), true);
    for &ReleaseKernelQuery {
        spec_id,
        contract_id,
        canonical_ssa_blake3,
        artifact_blake3,
    } in required_kernels
    {
        let j = registry
            .require_release_kernel(spec_id, contract_id, canonical_ssa_blake3, artifact_blake3)
            .map_err(|e| PccElfError::new(e.code, e.message))?;
        all_replayed &= j.provenance == ClaimProvenance::CheckerReplayed;
        joined_kernels.push(JoinedKernelClaimSummary {
            source_property_claim_id: bytes_to_hex(&j.source_property_claim_id),
            byte_refinement_claim_id: bytes_to_hex(&j.byte_refinement_claim_id),
            entry_symbol: j.entry_symbol,
            spec_id: bytes_to_hex(&j.spec_id),
            contract_id: bytes_to_hex(&j.contract_id),
            abi_id: bytes_to_hex(&j.abi_id),
            canonical_ssa_blake3: bytes_to_hex(&j.canonical_ssa_blake3),
            artifact_blake3: bytes_to_hex(&j.artifact_blake3),
            source_observation_model: j.source_observation_model,
            target_observation_model: j.target_observation_model,
            composition_theorem: j.composition_theorem,
            provenance: j.provenance.tag().into(),
        });
    }
    let ClaimKindCounts {
        total: total_records,
        model_theorem: model_theorem_count,
        source_property: source_property_count,
        byte_refinement: byte_refinement_count,
        image_composition: image_composition_count,
        observed_run: observed_run_count,
    } = registry.kind_counts();
    Ok(ReleaseClaimBundleReport {
        schema: PCC_CLAIM_BUNDLE_REPORT_SCHEMA.into(),
        status: "passed".into(),
        passed: true,
        provenance: if all_replayed {
            ClaimProvenance::CheckerReplayed
        } else {
            ClaimProvenance::DeclarativeDisplayOnly
        }
        .tag()
        .into(),
        total_records,
        model_theorem_count,
        source_property_count,
        byte_refinement_count,
        image_composition_count,
        observed_run_count,
        joined_kernels,
        vault_claim_table: registry.render_vault_claim_table(),
    })
}
pub fn run_check_claim_registry(
    args: &CheckClaimRegistryArgs,
) -> Result<ReleaseClaimBundleReport, PccElfError> {
    let CheckClaimRegistryArgs {
        registry_path,
        required_kernels,
        out_adoc_path,
    } = args;
    let report =
        evaluate_release_claim_bundle(&load_claim_registry_json(registry_path)?, required_kernels)?;
    if let Some(out) = out_adoc_path {
        fs::write(out, &report.vault_claim_table).map_err(|e| {
            pcc_err(
                "E_IO",
                format!("write vault table `{}`: {e}", out.display()),
            )
        })?;
    }
    Ok(report)
}
