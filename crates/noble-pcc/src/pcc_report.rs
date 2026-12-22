#![forbid(unsafe_code)]
//! Static-PVH Entry Verifier & Claim Registry Evaluator (`crates/noble-pcc/src/pcc_report.rs`).
//!
//! Legacy R5 Static-PVH Release Profile verifiers (`verify-release-profile`, composed NVMe
//! bridge/linkset/ratchet profiles) live in `crates/noble-pcc-legacy/src/r5_release_profile.rs`.

use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_ssa_ast::{bytes_to_hex, decode_hex_bytes as hex_to_bytes, Blake3Hex, PccElfError};

use crate::strict_json::{parse_strict_json_object, StrictJsonError};

use crate::claim_registry::{
    ClaimKind, ClaimKindCounts, ClaimProvenance, ClaimRecord, ClaimRegistry,
};
use crate::loader_image::{LoaderImage, StaticPvh};

macro_rules! pcc_map { ($res:expr) => { $res.map_err(|e| PccElfError::new(e.code, e.message)) }; }
macro_rules! bail_pcc { ($code:expr, $($arg:tt)+) => { return Err(pcc_err($code, format!($($arg)+))) }; }
macro_rules! ensure_pcc { ($cond:expr, $code:expr, $($arg:tt)+) => { if !($cond) { bail_pcc!($code, $($arg)+); } }; }

fn pcc_err(code: &'static str, msg: impl Into<String>) -> PccElfError { PccElfError::new(code, msg.into()) }
fn read_text(path: &Path, label: &str) -> Result<String, PccElfError> {
    fs::read_to_string(path).map_err(|e| pcc_err("E_IO", format!("failed reading {label} `{}`: {e}", path.display())))
}
fn load_static_pvh_image(elf_path: &Path, generation: u64) -> Result<LoaderImage<StaticPvh>, PccElfError> {
    let bytes = fs::read(elf_path).map_err(|e| pcc_err("E_IO", format!("failed reading ELF `{}`: {e}", elf_path.display())))?;
    pcc_map!(LoaderImage::<StaticPvh>::from_bytes(bytes, generation))
}

/// Reject empty, malformed, uppercase, whitespace-padded, or repeating placeholder 64-hex digests.
pub fn validate_non_placeholder_digest(val: &str, field_name: &str) -> Result<(), PccElfError> {
    ensure_pcc!(
        val.len() == 64 && val.bytes().all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
        "E_PCC_PLACEHOLDER_DIGEST",
        "receipt field `{field_name}` must be an exact 64-lowercase-hex cryptographic digest with no whitespace (got len={})",
        val.len()
    );
    let bytes = val.as_bytes();
    for period in [1usize, 2, 4, 8] {
        let pat = &bytes[..period];
        ensure_pcc!(
            !bytes.chunks_exact(period).all(|c| c == pat),
            "E_PCC_PLACEHOLDER_DIGEST",
            "receipt field `{field_name}` contains a forged/placeholder repeating hex digest `{}`",
            &val[..16]
        );
    }
    Ok(())
}

pub const PCC_STATIC_PVH_ENTRY_SCHEMA: &str = "noble-pcc-static-pvh-entry/v1";
pub const E_LOADER_RANGE_BLAKE3_MISMATCH: &str = "E_LOADER_RANGE_BLAKE3_MISMATCH";
pub const PCC_CLAIM_BUNDLE_REPORT_SCHEMA: &str = "noble-pcc-claim-bundle-report/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyStaticPvhEntryArgs {
    pub elf_path: PathBuf, pub vaddr: u64, pub len: u64,
    pub expected_blake3: Option<String>, pub generation: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StaticPvhEntryReport {
    pub schema: String, pub status: String, pub verified: bool, pub image_blake3: String,
    pub image_generation: u64, pub vaddr: u64, pub file_offset: u64, pub len: u64,
    pub range_blake3: String, pub file_backed: bool, pub wx_enforced: bool,
}

pub fn run_verify_static_pvh_entry(args: &VerifyStaticPvhEntryArgs) -> Result<StaticPvhEntryReport, PccElfError> {
    let VerifyStaticPvhEntryArgs { elf_path, vaddr, len, expected_blake3, generation } = args;
    let expected_hex = match expected_blake3 {
        Some(raw) => Some(Blake3Hex::parse(raw).map_err(|_| pcc_err("E_USAGE", format!("invalid --expected-blake3 `{raw}` (expected 64-hex BLAKE3 digest)")))?),
        None => None,
    };
    let img = load_static_pvh_image(elf_path, *generation)?;
    let rx = pcc_map!(img.rx_range(*vaddr, *len))?;
    let range_blake3 = bytes_to_hex(&rx.range_blake3());
    if let Some(expected) = expected_hex {
        ensure_pcc!(
            range_blake3 == expected.as_str(), E_LOADER_RANGE_BLAKE3_MISMATCH,
            "static PVH RX range [0x{:x}..+0x{:x}) BLAKE3 `{range_blake3}` disagrees with --expected-blake3 `{}`",
            rx.vaddr(), rx.len(), expected.as_str()
        );
    }
    Ok(StaticPvhEntryReport {
        schema: PCC_STATIC_PVH_ENTRY_SCHEMA.to_string(), status: "verified".to_string(), verified: true,
        image_blake3: bytes_to_hex(&rx.image_blake3()), image_generation: rx.image_generation(),
        vaddr: rx.vaddr(), file_offset: rx.file_offset(), len: rx.len(), range_blake3,
        file_backed: true, wx_enforced: true,
    })
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseKernelQuery {
    pub spec_id: [u8; 32], pub contract_id: [u8; 32],
    pub canonical_ssa_blake3: [u8; 32], pub artifact_blake3: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct JoinedKernelClaimSummary {
    pub source_property_claim_id: String, pub byte_refinement_claim_id: String, pub entry_symbol: String,
    pub spec_id: String, pub contract_id: String, pub abi_id: String,
    pub canonical_ssa_blake3: String, pub artifact_blake3: String,
    pub source_observation_model: String, pub target_observation_model: String,
    pub composition_theorem: String, pub provenance: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReleaseClaimBundleReport {
    pub schema: String, pub status: String, pub passed: bool, pub provenance: String,
    pub total_records: usize, pub model_theorem_count: usize, pub source_property_count: usize,
    pub byte_refinement_count: usize, pub image_composition_count: usize, pub observed_run_count: usize,
    pub joined_kernels: Vec<JoinedKernelClaimSummary>, pub vault_claim_table: String,
}

pub fn evaluate_release_claim_bundle(
    registry: &ClaimRegistry, required_kernels: &[ReleaseKernelQuery],
) -> Result<ReleaseClaimBundleReport, PccElfError> {
    ensure_pcc!(!required_kernels.is_empty(), "E_CLAIM_NO_REQUIRED_KERNELS", "evaluate_release_claim_bundle requires at least one required kernel (0 joins cannot pass)");
    let mut joined_kernels = Vec::with_capacity(required_kernels.len());
    let mut all_replayed = true;
    for query in required_kernels {
        let ReleaseKernelQuery { spec_id, contract_id, canonical_ssa_blake3, artifact_blake3 } = query;
        let joined = pcc_map!(registry.require_release_kernel(*spec_id, *contract_id, *canonical_ssa_blake3, *artifact_blake3))?;
        if joined.provenance != ClaimProvenance::CheckerReplayed { all_replayed = false; }
        joined_kernels.push(JoinedKernelClaimSummary {
            source_property_claim_id: bytes_to_hex(&joined.source_property_claim_id),
            byte_refinement_claim_id: bytes_to_hex(&joined.byte_refinement_claim_id),
            entry_symbol: joined.entry_symbol, spec_id: bytes_to_hex(&joined.spec_id),
            contract_id: bytes_to_hex(&joined.contract_id), abi_id: bytes_to_hex(&joined.abi_id),
            canonical_ssa_blake3: bytes_to_hex(&joined.canonical_ssa_blake3),
            artifact_blake3: bytes_to_hex(&joined.artifact_blake3),
            source_observation_model: joined.source_observation_model,
            target_observation_model: joined.target_observation_model,
            composition_theorem: joined.composition_theorem, provenance: joined.provenance.tag().to_string(),
        });
    }
    let vault_claim_table = registry.render_vault_claim_table();
    let ClaimKindCounts {
        total: total_records, model_theorem: model_theorem_count, source_property: source_property_count,
        byte_refinement: byte_refinement_count, image_composition: image_composition_count,
        observed_run: observed_run_count,
    } = registry.kind_counts();
    let bundle_provenance = if all_replayed { ClaimProvenance::CheckerReplayed } else { ClaimProvenance::DeclarativeDisplayOnly };
    Ok(ReleaseClaimBundleReport {
        schema: PCC_CLAIM_BUNDLE_REPORT_SCHEMA.to_string(), status: "passed".to_string(), passed: true,
        provenance: bundle_provenance.tag().to_string(), total_records, model_theorem_count,
        source_property_count, byte_refinement_count, image_composition_count, observed_run_count,
        joined_kernels, vault_claim_table,
    })
}

fn parse_blake3_32(raw: &str, field: &str) -> Result<[u8; 32], PccElfError> {
    let parsed = Blake3Hex::parse(raw).map_err(|_| pcc_err("E_USAGE", format!("invalid 64-hex BLAKE3 digest for `{field}`: `{raw}`")))?;
    let bytes = hex_to_bytes(parsed.as_str()).map_err(|_| pcc_err("E_USAGE", format!("failed decoding 64-hex BLAKE3 digest for `{field}`: `{raw}`")))?;
    bytes.try_into().map_err(|_| pcc_err("E_USAGE", format!("expected 32 bytes for `{field}`")))
}

pub fn parse_require_kernel_spec(raw: &str) -> Result<ReleaseKernelQuery, PccElfError> {
    let parts: Vec<&str> = raw.split(':').collect();
    ensure_pcc!(parts.len() == 4, "E_USAGE", "--require-kernel expects `<spec_id:contract_id:ssa_b3:artifact_b3>` (4 colon-separated 64-hex digests), got `{raw}`");
    Ok(ReleaseKernelQuery {
        spec_id: parse_blake3_32(parts[0], "require_kernel.spec_id")?,
        contract_id: parse_blake3_32(parts[1], "require_kernel.contract_id")?,
        canonical_ssa_blake3: parse_blake3_32(parts[2], "require_kernel.canonical_ssa_blake3")?,
        artifact_blake3: parse_blake3_32(parts[3], "require_kernel.artifact_blake3")?,
    })
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRecordJson {
    claim_id: String, kind: String, proposition: String, artifact_blake3: String, entry_symbol: String,
    spec_id: String, contract_id: String, abi_id: String, canonical_ssa_blake3: String,
    observation_model: String, composition_theorem: Option<String>, assumptions: Vec<String>,
    checker_closure: String, dependencies: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ClaimRegistryJsonFile { records: Vec<ClaimRecordJson> }

fn parse_claim_kind_str(raw: &str) -> Result<ClaimKind, PccElfError> {
    match raw {
        "ModelTheorem" => Ok(ClaimKind::ModelTheorem), "SourceProperty" => Ok(ClaimKind::SourceProperty),
        "ByteRefinement" => Ok(ClaimKind::ByteRefinement), "ImageComposition" => Ok(ClaimKind::ImageComposition),
        "ObservedRun" => Ok(ClaimKind::ObservedRun),
        other => Err(pcc_err("E_CLAIM_INVALID_KIND", format!("unsupported ClaimKind `{other}`"))),
    }
}

pub fn load_claim_registry_json(path: &Path) -> Result<ClaimRegistry, PccElfError> {
    let raw = read_text(path, "claim registry")?;
    let val = parse_strict_json_object(&raw).map_err(|e| match e {
        StrictJsonError::DuplicateKey(k) => pcc_err("E_PCC_DUPLICATE_JSON_KEY", format!("duplicate JSON key `{k}` in claim registry `{}`", path.display())),
        other => pcc_err("E_CLAIM_REGISTRY_PARSE", format!("invalid JSON in claim registry `{}`: {other}", path.display())),
    })?;
    let file: ClaimRegistryJsonFile = serde_json::from_value(val)
        .map_err(|e| pcc_err("E_CLAIM_REGISTRY_PARSE", format!("invalid claim registry schema in `{}`: {e}", path.display())))?;
    let mut registry = ClaimRegistry::new();
    for rec in file.records {
        let ClaimRecordJson {
            claim_id, kind, proposition, artifact_blake3, entry_symbol, spec_id, contract_id,
            abi_id, canonical_ssa_blake3, observation_model, composition_theorem, assumptions,
            checker_closure, dependencies,
        } = rec;
        let dep_ids = dependencies.iter().map(|d| parse_blake3_32(d, "claim.dependency")).collect::<Result<Vec<_>, _>>()?;
        let record = ClaimRecord {
            claim_id: parse_blake3_32(&claim_id, "claim.claim_id")?, kind: parse_claim_kind_str(&kind)?,
            proposition, artifact_blake3: parse_blake3_32(&artifact_blake3, "claim.artifact_blake3")?,
            entry_symbol, spec_id: parse_blake3_32(&spec_id, "claim.spec_id")?,
            contract_id: parse_blake3_32(&contract_id, "claim.contract_id")?,
            abi_id: parse_blake3_32(&abi_id, "claim.abi_id")?,
            canonical_ssa_blake3: parse_blake3_32(&canonical_ssa_blake3, "claim.canonical_ssa_blake3")?,
            observation_model, composition_theorem, assumptions, checker_closure, dependencies: dep_ids,
        };
        pcc_map!(registry.register_declarative(record))?;
    }
    Ok(registry)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckClaimRegistryArgs {
    pub registry_path: PathBuf, pub required_kernels: Vec<ReleaseKernelQuery>, pub out_adoc_path: Option<PathBuf>,
}

pub fn run_check_claim_registry(args: &CheckClaimRegistryArgs) -> Result<ReleaseClaimBundleReport, PccElfError> {
    let CheckClaimRegistryArgs { registry_path, required_kernels, out_adoc_path } = args;
    let registry = load_claim_registry_json(registry_path)?;
    let report = evaluate_release_claim_bundle(&registry, required_kernels)?;
    if let Some(out_path) = out_adoc_path {
        fs::write(out_path, &report.vault_claim_table)
            .map_err(|e| pcc_err("E_IO", format!("failed writing vault claim table `{}`: {e}", out_path.display())))?;
    }
    Ok(report)
}

