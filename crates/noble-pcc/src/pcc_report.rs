#![forbid(unsafe_code)]
//! Static-PVH Entry Verifier & Claim Registry Evaluator (`crates/noble-pcc/src/pcc_report.rs`).
//!
//! Legacy R5 Static-PVH Release Profile verifiers (`verify-release-profile`, composed NVMe
//! bridge/linkset/ratchet profiles) live in `crates/noble-pcc-legacy/src/r5_release_profile.rs`.

use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_ssa::nssa_call_ir::{
    hex_to_bytes, parse_strict_json_object, Blake3Hex, StrictJsonError,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, PccElfError};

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


#[cfg(test)]
mod tests {
    use super::*;
    use crate::loader_image::{
        CandidatePinPolicy, ConnectedEvidenceIdentity, ProfileEntry, ReplayedClaimBinding,
        ReplayedKernelClaim, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE,
        E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
    };
    use crate::pcc_elf::{ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC};
    use crate::release::check::{ReleaseEvidence, Subject, CONNECTED_GPU_E2E_THEOREM};
    use noble_pcc_core::elf64_loader::{PF_R, PF_W, PF_X};
    use noble_pcc_core::pvh_pt_audit::R5_GPU_VADDR;

    const EV_CURRENT: u8 = 1;
    const ET_EXEC: u16 = 2;
    const EM_X86_64: u16 = 62;
    const ELF64_PHDR_SIZE: usize = 56;
    const PT_LOAD: u32 = 1;

    fn build_synthetic_static_pvh_elf(
        p_flags: u32,
        p_filesz: u64,
        p_memsz: u64,
        code: &[u8],
    ) -> Vec<u8> {
        let total_len = 0x2000usize;
        let mut buf = vec![0u8; total_len];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[24..32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&(ELF64_PHDR_SIZE as u16).to_le_bytes());
        buf[56..58].copy_from_slice(&1u16.to_le_bytes());

        let off = ELF64_EHDR_SIZE;
        buf[off..off + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        buf[off + 4..off + 8].copy_from_slice(&p_flags.to_le_bytes());
        buf[off + 8..off + 16].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[off + 16..off + 24].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[off + 24..off + 32].copy_from_slice(&0x10_0000u64.to_le_bytes());
        buf[off + 32..off + 40].copy_from_slice(&p_filesz.to_le_bytes());
        buf[off + 40..off + 48].copy_from_slice(&p_memsz.to_le_bytes());
        buf[off + 48..off + 56].copy_from_slice(&0x1000u64.to_le_bytes());

        buf[0x1000..0x1000 + code.len()].copy_from_slice(code);
        buf
    }

    #[test]
    fn p3_verify_static_pvh_entry_succeeds_and_fails_closed_on_tamper_bss_wx() {
        use crate::loader_image::{
            E_LOADER_NON_FILE_BACKED_RX, E_LOADER_PT_LOAD_GEOMETRY,
        };
        use noble_pcc_core::elf64_loader::PF_R;

        let dir = std::env::temp_dir().join(format!(
            "noble-p3-static-pvh-entry-{}",
            std::process::id()
        ));
        let _ = fs::create_dir_all(&dir);

        let code = [0x48u8, 0x31, 0xC0, 0xC3];
        let expected_b3 = blake3::hash(&code).to_hex().to_string();

        // 1. Valid static PVH ELF64 succeeds with exact range_blake3.
        let valid_path = dir.join("valid.elf");
        let valid_elf = build_synthetic_static_pvh_elf(PF_R | PF_X, 0x40, 0x40, &code);
        fs::write(&valid_path, &valid_elf).unwrap();

        let report = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: valid_path.clone(),
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: Some(expected_b3.clone()),
            generation: 7,
        })
        .expect("valid static PVH entry must verify");
        assert_eq!(report.schema, PCC_STATIC_PVH_ENTRY_SCHEMA);
        assert!(report.verified);
        assert_eq!(report.image_generation, 7);
        assert_eq!(report.vaddr, 0x10_0000);
        assert_eq!(report.file_offset, 0x1000);
        assert_eq!(report.len, 4);
        assert_eq!(report.range_blake3, expected_b3);
        assert!(report.file_backed);
        assert!(report.wx_enforced);

        // 2. 1-bit tamper -> E_LOADER_RANGE_BLAKE3_MISMATCH.
        let mut tampered_elf = valid_elf;
        tampered_elf[0x1000] ^= 0x01;
        let tampered_path = dir.join("tampered.elf");
        fs::write(&tampered_path, &tampered_elf).unwrap();
        let err_tamper = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: tampered_path,
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: Some(expected_b3),
            generation: 7,
        })
        .expect_err("1-bit tampered RX range MUST fail closed");
        assert_eq!(err_tamper.code, E_LOADER_RANGE_BLAKE3_MISMATCH);

        // 3. Non-file-backed p_memsz > p_filesz -> E_LOADER_NON_FILE_BACKED_RX.
        let bss_path = dir.join("bss.elf");
        let bss_elf = build_synthetic_static_pvh_elf(PF_R | PF_X, 0x40, 0x100, &code);
        fs::write(&bss_path, &bss_elf).unwrap();
        let err_bss = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: bss_path,
            vaddr: 0x10_0000,
            len: 0x41,
            expected_blake3: None,
            generation: 1,
        })
        .expect_err("non-file-backed RX range extending into BSS MUST fail closed");
        assert_eq!(err_bss.code, E_LOADER_NON_FILE_BACKED_RX);

        // 4. W+X segment -> E_LOADER_PT_LOAD_GEOMETRY.
        let wx_path = dir.join("wx.elf");
        let wx_elf = build_synthetic_static_pvh_elf(PF_R | PF_W | PF_X, 0x40, 0x40, &code);
        fs::write(&wx_path, &wx_elf).unwrap();
        let err_wx = run_verify_static_pvh_entry(&VerifyStaticPvhEntryArgs {
            elf_path: wx_path,
            vaddr: 0x10_0000,
            len: 4,
            expected_blake3: None,
            generation: 1,
        })
        .expect_err("W+X segment MUST fail closed");
        assert_eq!(err_wx.code, E_LOADER_PT_LOAD_GEOMETRY);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn p3_evaluate_release_claim_bundle_separates_kinds_and_fails_closed() {
        use crate::claim_registry::{
            compute_claim_id, E_CLAIM_ASSUMPTION_MISMATCH, E_CLAIM_MISSING_BYTE_REFINEMENT,
            E_CLAIM_MISSING_COMPOSITION_THEOREM, E_CLAIM_MISSING_SOURCE_PROPERTY,
        };

        let query = ReleaseKernelQuery {
            spec_id: [0x11u8; 32],
            contract_id: [0x22u8; 32],
            canonical_ssa_blake3: [0x33u8; 32],
            artifact_blake3: [0x44u8; 32],
        };

        let mk_rec = |kind: ClaimKind,
                      prop: &str,
                      artifact: [u8; 32],
                      observation_model: &str,
                      composition_theorem: Option<&str>,
                      assumptions: Vec<String>,
                      deps: Vec<[u8; 32]>| {
            let mut rec = ClaimRecord {
                claim_id: [0u8; 32],
                kind,
                proposition: prop.to_string(),
                artifact_blake3: artifact,
                entry_symbol: "os_nvme_queue_exec".to_string(),
                spec_id: query.spec_id,
                contract_id: query.contract_id,
                abi_id: [0xAAu8; 32],
                canonical_ssa_blake3: query.canonical_ssa_blake3,
                observation_model: observation_model.to_string(),
                composition_theorem: composition_theorem.map(str::to_string),
                assumptions,
                checker_closure: "lean-4.35.0+nanoda_bin-8mib+leanchecker-paranoid-fresh"
                    .to_string(),
                dependencies: deps,
            };
            rec.claim_id = compute_claim_id(&rec);
            rec
        };

        // 1. ObservedRun-only fails closed.
        let mut obs_only = ClaimRegistry::new();
        obs_only
            .register_declarative(mk_rec(
                ClaimKind::ObservedRun,
                "zen5 fuzz 5000",
                query.artifact_blake3,
                "live-zen5-silicon-observed",
                None,
                vec!["if=0".to_string()],
                vec![],
            ))
            .unwrap();
        let err_obs = evaluate_release_claim_bundle(&obs_only, std::slice::from_ref(&query))
            .expect_err("ObservedRun-only MUST fail closed");
        assert_eq!(err_obs.code, E_CLAIM_MISSING_BYTE_REFINEMENT);

        // 2. ByteRefinement without SourceProperty fails closed.
        let mut br_only = ClaimRegistry::new();
        br_only
            .register_declarative(mk_rec(
                ClaimKind::ByteRefinement,
                "bytes refine SSA",
                query.artifact_blake3,
                "x86_64-sysv-pvh",
                Some("consumer_sw_pcc_sound_connected_e2e"),
                vec!["if=0".to_string()],
                vec![],
            ))
            .unwrap();
        let err_br = evaluate_release_claim_bundle(&br_only, std::slice::from_ref(&query))
            .expect_err("ByteRefinement without SourceProperty MUST fail closed");
        assert_eq!(err_br.code, E_CLAIM_MISSING_SOURCE_PROPERTY);

        // 3. Separated observation models WITHOUT composition_theorem fail closed.
        let mut missing_thm = ClaimRegistry::new();
        let sp_nt = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            vec!["if=0".to_string()],
            vec![],
        );
        let br_nt = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA without composition theorem",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            None,
            vec!["if=0".to_string()],
            vec![sp_nt.claim_id],
        );
        missing_thm.register_declarative(sp_nt).unwrap();
        missing_thm.register_declarative(br_nt).unwrap();
        let err_nt = evaluate_release_claim_bundle(&missing_thm, std::slice::from_ref(&query))
            .expect_err("missing composition_theorem MUST fail closed");
        assert_eq!(err_nt.code, E_CLAIM_MISSING_COMPOSITION_THEOREM);

        // 4. Mismatched assumptions fail closed.
        let mut mismatch = ClaimRegistry::new();
        let sp_bad = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            vec!["if=0".to_string(), "extra".to_string()],
            vec![],
        );
        let br_bad = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            vec!["if=0".to_string()],
            vec![sp_bad.claim_id],
        );
        mismatch.register_declarative(sp_bad).unwrap();
        mismatch.register_declarative(br_bad).unwrap();
        let err_mismatch = evaluate_release_claim_bundle(&mismatch, std::slice::from_ref(&query))
            .expect_err("mismatched assumptions MUST fail closed");
        assert_eq!(err_mismatch.code, E_CLAIM_ASSUMPTION_MISMATCH);

        // 5. Joined (SourceProperty["noble-storeworld-ssa"] + ByteRefinement["x86_64-sysv-pvh"]
        //    with composition_theorem) + ObservedRun succeeds with typed counts (zero AsciiDoc
        //    parsing!) and explicit DeclarativeDisplayOnly provenance.
        let mut reg = ClaimRegistry::new();
        let assumptions = vec!["if=0".to_string(), "w^x-4kib".to_string()];
        let sp = mk_rec(
            ClaimKind::SourceProperty,
            "SSA satisfies spec",
            [0u8; 32],
            "noble-storeworld-ssa",
            None,
            assumptions.clone(),
            vec![],
        );
        let br = mk_rec(
            ClaimKind::ByteRefinement,
            "bytes refine SSA",
            query.artifact_blake3,
            "x86_64-sysv-pvh",
            Some("consumer_sw_pcc_sound_connected_e2e"),
            assumptions.clone(),
            vec![sp.claim_id],
        );
        let obs = mk_rec(
            ClaimKind::ObservedRun,
            "zen5 fuzz 5000",
            query.artifact_blake3,
            "live-zen5-silicon-observed",
            None,
            assumptions,
            vec![],
        );
        reg.register_declarative(sp).unwrap();
        reg.register_declarative(br).unwrap();
        reg.register_declarative(obs).unwrap();

        let rep1 = evaluate_release_claim_bundle(&reg, std::slice::from_ref(&query))
            .expect("joined pair with separated observation models must pass");
        let rep2 = evaluate_release_claim_bundle(&reg, std::slice::from_ref(&query))
            .expect("joined pair must pass deterministically");
        assert_eq!(rep1, rep2);
        assert_eq!(rep1.schema, PCC_CLAIM_BUNDLE_REPORT_SCHEMA);
        assert!(rep1.passed);
        assert_eq!(rep1.provenance, "declarative-display-only");
        assert_eq!(rep1.total_records, 3);
        assert_eq!(rep1.model_theorem_count, 0);
        assert_eq!(rep1.source_property_count, 1);
        assert_eq!(rep1.byte_refinement_count, 1);
        assert_eq!(rep1.image_composition_count, 0);
        assert_eq!(rep1.observed_run_count, 1);
        assert_eq!(rep1.joined_kernels.len(), 1);
        assert_eq!(
            rep1.joined_kernels[0].source_observation_model,
            "noble-storeworld-ssa"
        );
        assert_eq!(
            rep1.joined_kernels[0].target_observation_model,
            "x86_64-sysv-pvh"
        );
        assert_eq!(
            rep1.joined_kernels[0].composition_theorem,
            "consumer_sw_pcc_sound_connected_e2e"
        );
        assert_eq!(
            rep1.joined_kernels[0].provenance,
            "declarative-display-only"
        );
        assert!(rep1.vault_claim_table.contains("=== SourceProperty"));
        assert!(rep1.vault_claim_table.contains("=== ByteRefinement"));
        assert!(rep1.vault_claim_table.contains("=== ObservedRun"));
    }


    #[test]
    fn generic_non_connected_gpu_evidence_and_legacy_behavioral_only_fail_closed() {
        let gpu_ssa_b3 = *blake3::hash(b"test-gpu-ssa").as_bytes();
        let gpu_art_b3 = *blake3::hash(b"test-gpu-bytes").as_bytes();
        let generic_gpu_ev = ReleaseEvidence::for_unit_test_with_subject_closure_and_stack(
            Subject::StoreWorld {
                fn_name: "os_gpu_compositor_exec".to_string(),
                ssa_blake3: gpu_ssa_b3,
                elf_text_blake3: gpu_art_b3,
                stmt_blake3: [0x11u8; 32],
            },
            vec![
                "sw_store_world_pcc_sound".to_string(),
                "sw_inclusive_resource_sound".to_string(),
                "sw_entry_pre_nonvacuous".to_string(),
            ],
            [0x22u8; 32],
            Some(872),
        );
        let err_generic_gpu = ReplayedKernelClaim::from_release_evidence(
            &generic_gpu_ev,
            ConnectedEvidenceIdentity {
                entry_symbol: "os_gpu_compositor_exec".to_string(),
                slot_vaddr: Some(R5_GPU_VADDR),
                spec_id: [0x33u8; 32],
                contract_id: [0x44u8; 32],
                abi_id: [0x55u8; 32],
                canonical_ssa_blake3: gpu_ssa_b3,
                composition_theorem: CONNECTED_GPU_E2E_THEOREM.to_string(),
            },
        )
        .expect_err("generic non-connected GPU evidence MUST fail closed");
        assert_eq!(err_generic_gpu.code, E_CLAIM_THEOREM_NOT_PROVED_IN_EVIDENCE);

        let elf = build_synthetic_static_pvh_elf(PF_R | PF_X, 0x40, 0x40, &[0x90, 0xC3]);
        let img = LoaderImage::<StaticPvh>::from_bytes(elf, 1).expect("valid synthetic PVH ELF");
        let behavioral_entry = ProfileEntry {
            entry_symbol: "os_nvme_queue_exec".to_string(),
            entry_vaddr: 0x10_0000,
            expected_len: 2,
            expected_spec_id: [0x33u8; 32],
            expected_contract_id: [0x44u8; 32],
            expected_abi_id: [0x55u8; 32],
            candidate_pin: CandidatePinPolicy::BehavioralContractOnly,
            required_source_observation_model: "noble-storeworld-ssa".to_string(),
            required_target_observation_model: "x86_64-sysv-pvh".to_string(),
            required_composition_theorem: "consumer_sw_pcc_sound_connected_e2e".to_string(),
            required_assumptions: vec!["single-core-if=0".to_string()],
            connected_proof_available: true,
            missing_obligation_reason: None,
        };
        let dummy_claim = ReplayedKernelClaim::for_unit_test(
            [0x11; 32],
            [0x22; 32],
            [0x33; 32],
            ReplayedClaimBinding {
                entry_symbol: behavioral_entry.entry_symbol.clone(),
                slot_vaddr: Some(behavioral_entry.entry_vaddr),
                spec_id: behavioral_entry.expected_spec_id,
                contract_id: behavioral_entry.expected_contract_id,
                abi_id: behavioral_entry.expected_abi_id,
                canonical_ssa_blake3: [0x44; 32],
                source_observation_model: behavioral_entry.required_source_observation_model.clone(),
                target_observation_model: behavioral_entry.required_target_observation_model.clone(),
                composition_theorem_name: behavioral_entry.required_composition_theorem.clone(),
                assumptions: behavioral_entry.required_assumptions.clone(),
            },
        )
        .expect("build test claim");
        let err = img
            .admit_entry(&behavioral_entry, &dummy_claim)
            .expect_err("admit_entry MUST refuse BehavioralContractOnly");
        assert_eq!(err.code, E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED);
    }
}
