#![forbid(unsafe_code)]
//! Integration smoke tests for the unified `noble` CLI binary.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_tools::workflow_cli::{
    rewrap_as_unpkg_bytes, E_NPKG_PROOF_REQUIRED, E_UNPKG_NOT_NPKG, UNPKG_MAGIC,
    UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
    NPKG_VERSION_V2,
};
use noble_verify_core::npkg_v3_core::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::npkg_recipe::{
    NpkgCompactWitnessKind, NpkgCompactWitnessV1, NpkgRecipeProvenanceV1, NpkgSliceRecipeEntry,
    MANTLE_CASTORE_ROOT_PREFIX,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, NobleRecipeV1,
    NobleRecipeV1Params, RecipeTransformKind,
};
use serde_json::Value;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("noble-cli-smoke-{label}-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_npkg_fixture(
    magic: [u8; 8],
    version: u32,
    extra_flags: u32,
    spec_id: [u8; 32],
    symtab: &[u8],
    symtab_count: u32,
    metadata: &[u8],
    exec_text: &[u8],
    payload: &[u8],
) -> Vec<u8> {
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(payload);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | extra_flags;
    let contract_id = *blake3::hash(b"smoke-contract-id").as_bytes();
    let abi_id = *blake3::hash(b"smoke-abi-id").as_bytes();
    let payload_b3 = *blake3::hash(payload).as_bytes();
    let symtab_b3 = *blake3::hash(symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&magic);
    out[8..12].copy_from_slice(&version.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&symtab_count.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&empty_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);
    out
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

#[test]
fn noble_version_json_and_text_report_identity_and_pqc_posture() {
    let out = Command::new(noble_bin())
        .args(["version", "--json"])
        .output()
        .expect("run noble version --json");
    assert!(
        out.status.success(),
        "version --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Value = serde_json::from_slice(&out.stdout).expect("valid version JSON");
    assert_eq!(json["tool"], "noble");
    assert_eq!(json["identity_scheme"]["hash"], "BLAKE3-256");
    assert_eq!(
        json["identity_scheme"]["layers"],
        serde_json::json!(["spec_id", "contract_id", "abi_id", "impl_cert"])
    );
    assert_eq!(json["crypto_posture"]["classical_signature_defaults"], false);
    assert!(json["crypto_posture"]["default_signatures"]
        .as_str()
        .unwrap_or("")
        .contains("SP 800-208"));
    let schemas = json["frozen_schemas"]
        .as_array()
        .expect("frozen_schemas array");
    assert_eq!(schemas.len(), 9);

    let text_out = Command::new(noble_bin())
        .arg("version")
        .output()
        .expect("run noble version");
    assert!(text_out.status.success());
    let text = String::from_utf8_lossy(&text_out.stdout);
    assert!(text.contains("BLAKE3-256"));
    assert!(text.contains("SP 800-208"));
}

#[test]
fn noble_schemas_json_validates_all_six_frozen_golden_fixtures() {
    let out = Command::new(noble_bin())
        .args(["schemas", "--json"])
        .output()
        .expect("run noble schemas --json");
    assert!(
        out.status.success(),
        "schemas --json failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let json: Value = serde_json::from_slice(&out.stdout).expect("valid schemas JSON");
    assert_eq!(json["all_golden_fixtures_valid"], true);
    assert_eq!(json["schema_count"], 9);
    let rows = json["schemas"].as_array().expect("schemas array");
    let names: Vec<&str> = rows
        .iter()
        .map(|r| r["schema"].as_str().expect("schema string"))
        .collect();
    assert_eq!(
        names,
        vec![
            "npkg/v2",
            "noble-witness-envelope/v1",
            "noble-pinned-spec-manifest/v2",
            "noble-lean435-nested-detail/v1",
            "mantle-store-state-v2",
            "noble-mantle-output-pathinfo/v1",
            "noble-recipe/v1",
            "noble-npkg-recipe-provenance/v1",
            "noble-npkg-compact-witness/v1",
        ]
    );
    for row in rows {
        assert_eq!(row["fixture_status"], "PASS");
        let digest = row["golden_digest_blake3"]
            .as_str()
            .expect("golden digest hex");
        assert_eq!(digest.len(), 64);
    }
}

fn build_minimal_valid_nld1(dir: &std::path::Path) -> Vec<u8> {
    const BASE_NDJSON: &str = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseTrue\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"BaseId\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":4,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":3,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":3,\"type\":0}}\n",
        "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":4}}\n",
        "{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":2,\"type\":7,\"value\":6}}\n"
    );
    let full_ndjson = format!(
        "{}\
{{\"in\":5,\"str\":{{\"pre\":0,\"str\":\"DeltaSpecThm\"}}}}\n\
{{\"thm\":{{\"levelParams\":[],\"name\":5,\"type\":7,\"value\":6}}}}\n",
        BASE_NDJSON
    );
    let base_p = dir.join("smoke_base.ndjson");
    let full_p = dir.join("smoke_full.ndjson");
    let out_p = dir.join("smoke.nld1");
    fs::write(&base_p, BASE_NDJSON).expect("write smoke base");
    fs::write(&full_p, full_ndjson).expect("write smoke full");
    let enc = Command::new(noble_bin())
        .args(["delta", "encode", "--base"])
        .arg(&base_p)
        .args(["--full"])
        .arg(&full_p)
        .args(["--out"])
        .arg(&out_p)
        .output()
        .expect("encode smoke nld1");
    assert!(
        enc.status.success(),
        "delta encode failed: {}",
        String::from_utf8_lossy(&enc.stderr)
    );
    fs::read(&out_p).expect("read smoke nld1")
}

#[test]
fn noble_inspect_npkg_handles_v1_v2_and_rejects_tampered_bytes_fail_closed() {
    let dir = fresh_temp_dir("inspect-npkg");
    let nld1 = build_minimal_valid_nld1(&dir);

    // 1. Valid synthetic v3 single-ISA npkg (with embedded NPTB + NLD1)
    let spec_v3 = *blake3::hash(b"cli-smoke-spec-v3").as_bytes();
    let v3_single_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: spec_v3,
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: br#"{"schema":"npkg-metadata/v1"}"#,
        exec_text_bytes: &[0x90, 0x90, 0x90, 0xc3],
        payload_bytes: &[0x90, 0x90, 0x90, 0xc3],
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "noble_smoke_k",
            exec_offset: 0,
            size_bytes: 4,
            stack_bound_bytes: 16,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: spec_v3,
            target_root: "Noble.Smoke.k",
            nld1_bytes: &nld1,
        }],
    })
    .expect("build v3 single npkg");
    let v3_path = dir.join("valid_v3.npkg");
    fs::write(&v3_path, &v3_single_bytes).expect("write v3 npkg");

    let out_v3 = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&v3_path)
        .arg("--json")
        .output()
        .expect("inspect v3");
    assert!(
        out_v3.status.success(),
        "inspect-npkg v3 failed: {}",
        String::from_utf8_lossy(&out_v3.stderr)
    );
    let j1: Value = serde_json::from_slice(&out_v3.stdout).expect("v3 inspect JSON");
    assert_eq!(j1["format"], "single_isa_v3");
    assert_eq!(j1["version"], 3);
    assert_eq!(j1["proof_present"], true);
    assert_eq!(j1["proof_table_entries"], 1);
    assert_eq!(j1["admission_status"], "inspected_unauthenticated");
    assert_eq!(j1["authenticated"], false);
    assert_eq!(j1["admitted"], false);
    assert_eq!(j1["symbols"][0]["name"], "noble_smoke_k");

    // 2. Valid synthetic v3 fat multi-ISA npkg
    let spec_v3_fat = *blake3::hash(b"cli-smoke-spec-v3-fat").as_bytes();
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx512Vl, &[0x90, 0x90, 0x90, 0xc3]),
        (
            NpkgCoreIsaProfile::Aarch64Neon,
            &[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6],
        ),
    ]);
    let mut exec_v3_fat = vec![0u8; 4096 + 8];
    exec_v3_fat[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_v3_fat[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
    let v3_fat_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: spec_v3_fat,
        contract_id: [0x22; 32],
        abi_id: [0x33; 32],
        metadata_bytes: br#"{"schema":"npkg-fat-metadata/v1"}"#,
        exec_text_bytes: &exec_v3_fat,
        payload_bytes: &nfat,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[
            NpkgV3BuildSymbol {
                name: "noble_b3",
                exec_offset: 0,
                size_bytes: 4,
                stack_bound_bytes: 8,
                isa_profile: NpkgCoreIsaProfile::X86_64Avx512Vl,
                spec_id: spec_v3_fat,
                target_root: "Noble.B3.x86",
                nld1_bytes: &nld1,
            },
            NpkgV3BuildSymbol {
                name: "noble_b3",
                exec_offset: 4096,
                size_bytes: 8,
                stack_bound_bytes: 8,
                isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
                spec_id: spec_v3_fat,
                target_root: "Noble.B3.arm",
                nld1_bytes: &nld1,
            },
        ],
    })
    .expect("build v3 fat npkg");
    let v3_fat_path = dir.join("valid_v3_fat.npkg");
    fs::write(&v3_fat_path, &v3_fat_bytes).expect("write v3 fat npkg");

    let out_v3_fat = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&v3_fat_path)
        .arg("--json")
        .output()
        .expect("inspect v3 fat");
    assert!(
        out_v3_fat.status.success(),
        "inspect-npkg v3 fat failed: {}",
        String::from_utf8_lossy(&out_v3_fat.stderr)
    );
    let j2: Value = serde_json::from_slice(&out_v3_fat.stdout).expect("v3 fat inspect JSON");
    assert_eq!(j2["format"], "fat_multi_isa_v3");
    assert_eq!(j2["version"], 3);
    assert_eq!(j2["proof_present"], true);
    assert_eq!(j2["proof_table_entries"], 2);
    assert_eq!(j2["is_fat_multi_isa"], true);
    assert_eq!(j2["fat_slices"].as_array().expect("slices").len(), 2);

    // 3. Tampered exec_text byte in v3 -> fail-closed non-zero exit
    let mut tampered = v3_single_bytes.clone();
    let exec_off = j1["sections"]["exec_text"]["offset"].as_u64().expect("off") as usize;
    tampered[exec_off] ^= 0x01;
    let tampered_path = dir.join("tampered.npkg");
    fs::write(&tampered_path, &tampered).expect("write tampered");

    let out_bad = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&tampered_path)
        .output()
        .expect("inspect tampered");
    assert!(!out_bad.status.success(), "tampered npkg v3 must fail closed");

    // 4. Legacy unproved v1/v2 `.npkg` MUST fail closed in `inspect-npkg` with E_NPKG_PROOF_REQUIRED!
    let spec_v1 = *blake3::hash(b"cli-smoke-spec-v1").as_bytes();
    let sym_v1 = make_symtab_entry("noble_smoke_k", 0, 4, 16, "x86_64-baseline");
    let v1_bytes = build_npkg_fixture(
        NPKG_MAGIC,
        NPKG_VERSION,
        0,
        spec_v1,
        &sym_v1,
        1,
        br#"{"schema":"npkg-metadata/v1"}"#,
        &[0x90, 0x90, 0x90, 0xc3],
        b"\x7fELF-smoke-v1-payload",
    );
    let v1_path = dir.join("legacy_v1.npkg");
    fs::write(&v1_path, &v1_bytes).expect("write legacy v1");
    let out_legacy = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&v1_path)
        .output()
        .expect("inspect legacy v1");
    assert!(!out_legacy.status.success());
    assert!(
        String::from_utf8_lossy(&out_legacy.stderr).contains(E_NPKG_PROOF_REQUIRED),
        "legacy v1 must fail with {E_NPKG_PROOF_REQUIRED}"
    );

    // 5. `.unpkg` renamed to `.npkg` MUST fail closed in `inspect-npkg` with E_UNPKG_NOT_NPKG,
    //    and MUST pass `inspect-unpkg` with `kind: "unpkg_unverified", proof_present: false, admitted: false`!
    let (unpkg_bytes, _) = rewrap_as_unpkg_bytes(&v1_bytes).expect("rewrap as unpkg");
    assert_eq!(&unpkg_bytes[0..8], &UNPKG_MAGIC);
    let unpkg_path = dir.join("demo.unpkg");
    let forged_npkg_path = dir.join("forged.npkg");
    fs::write(&unpkg_path, &unpkg_bytes).expect("write unpkg");
    fs::write(&forged_npkg_path, &unpkg_bytes).expect("write forged npkg");

    let out_forged = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&forged_npkg_path)
        .output()
        .expect("inspect forged npkg");
    assert!(!out_forged.status.success());
    assert!(
        String::from_utf8_lossy(&out_forged.stderr).contains(E_UNPKG_NOT_NPKG),
        "forged .unpkg must fail with {E_UNPKG_NOT_NPKG}"
    );

    let out_unpkg = Command::new(noble_bin())
        .args(["inspect-unpkg", "--unpkg"])
        .arg(&unpkg_path)
        .arg("--json")
        .output()
        .expect("inspect-unpkg");
    assert!(
        out_unpkg.status.success(),
        "inspect-unpkg failed: {}",
        String::from_utf8_lossy(&out_unpkg.stderr)
    );
    let ju: Value = serde_json::from_slice(&out_unpkg.stdout).expect("parse inspect-unpkg json");
    assert_eq!(ju["kind"], "unpkg_unverified");
    assert_eq!(ju["proof_present"], false);
    assert_eq!(ju["admitted"], false);
    assert_eq!(
        ju["evidence_depth"],
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_verify_manifest_accepts_v2_and_rejects_v1_and_malformed_fail_closed() {
    let dir = fresh_temp_dir("verify-manifest");

    // 1. Valid v2 manifest (symbol_receipts mode)
    let v2_receipts = r#"{
        "schema": "noble-pinned-spec-manifest/v2",
        "witness": "symbol_receipts",
        "symbol_receipts_blake3": "1111111111111111111111111111111111111111111111111111111111111111",
        "abi_id": "2222222222222222222222222222222222222222222222222222222222222222",
        "symbols": {
            "noble_blake3_compress": {
                "spec_id": "3333333333333333333333333333333333333333333333333333333333333333",
                "artifact_blake3": "4444444444444444444444444444444444444444444444444444444444444444",
                "exec_offset": 0
            }
        }
    }"#;
    let v2_path = dir.join("pins_v2.json");
    fs::write(&v2_path, v2_receipts).expect("write v2 pins");

    let out_v2 = Command::new(noble_bin())
        .args(["verify-manifest", "--manifest"])
        .arg(&v2_path)
        .arg("--json")
        .output()
        .expect("verify v2 manifest");
    assert!(
        out_v2.status.success(),
        "valid v2 manifest failed: {}",
        String::from_utf8_lossy(&out_v2.stderr)
    );
    let jv2: Value = serde_json::from_slice(&out_v2.stdout).expect("valid manifest JSON");
    assert_eq!(jv2["valid"], true);
    assert_eq!(jv2["schema"], "noble-pinned-spec-manifest/v2");
    assert_eq!(jv2["symbol_count"], 1);

    // 2. Rejected v1 spec-only manifest
    let v1_manifest = r#"{
        "schema": "noble-pinned-spec-manifest/v1",
        "symbols": {
            "noble_blake3_compress": "3333333333333333333333333333333333333333333333333333333333333333"
        }
    }"#;
    let v1_path = dir.join("pins_v1.json");
    fs::write(&v1_path, v1_manifest).expect("write v1 pins");

    let out_v1 = Command::new(noble_bin())
        .args(["verify-manifest", "--manifest"])
        .arg(&v1_path)
        .output()
        .expect("verify v1 manifest");
    assert!(!out_v1.status.success(), "v1 manifest must be rejected");
    let stderr_v1 = String::from_utf8_lossy(&out_v1.stderr);
    assert!(
        stderr_v1.contains("E_NPKG_PINNED_SPEC_V1_REJECTED"),
        "expected v1 rejection code, got: {stderr_v1}"
    );

    // 3. Duplicate key manifest rejected fail-closed
    let dup_manifest = r#"{
        "schema": "noble-pinned-spec-manifest/v2",
        "schema": "noble-pinned-spec-manifest/v2",
        "symbols": {}
    }"#;
    let dup_path = dir.join("pins_dup.json");
    fs::write(&dup_path, dup_manifest).expect("write dup pins");
    let out_dup = Command::new(noble_bin())
        .args(["verify-manifest", "--manifest"])
        .arg(&dup_path)
        .output()
        .expect("verify dup manifest");
    assert!(!out_dup.status.success(), "duplicate keys must be rejected");
    let stderr_dup = String::from_utf8_lossy(&out_dup.stderr);
    assert!(
        stderr_dup.contains("E_WITNESS_DUPLICATE_JSON_KEY"),
        "expected duplicate key code, got: {stderr_dup}"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_unknown_subcommand_and_missing_sibling_binary_fail_closed() {
    let unknown = Command::new(noble_bin())
        .arg("nonexistent-subcommand")
        .output()
        .expect("run unknown subcommand");
    assert!(!unknown.status.success());
    assert_eq!(unknown.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("E_NOBLE_CLI_USAGE"));

    let empty_bin_dir = fresh_temp_dir("empty-bin-dir");
    let missing = Command::new(noble_bin())
        .arg("--bin-dir")
        .arg(&empty_bin_dir)
        .args(["build", "--help"])
        .output()
        .expect("run dispatcher with missing binary");
    assert!(!missing.status.success());
    let stderr = String::from_utf8_lossy(&missing.stderr);
    assert!(
        stderr.contains("E_NOBLE_CLI_BIN_NOT_FOUND") && stderr.contains("noble-lower"),
        "expected missing binary diagnostic, got: {stderr}"
    );

    let _ = fs::remove_dir_all(&empty_bin_dir);
}

fn h(label: &[u8]) -> String {
    blake3::hash(label).to_hex().to_string()
}

#[test]
fn noble_recipe_replay_alpha_inspect_verify_and_fail_closed_controls() {
    let dir = fresh_temp_dir("recipe-alpha-verify");
    let src = "\
// Keep %tmp in comment untouched
fn mix_kernel(%a: u64, %b: u64) -> u64 {
  %tmp = i64.add %a, %b
  %tmp2 = i64.xor %tmp, %a
  ret %tmp2
}
";
    let in_path = dir.join("mix_kernel.nssa");
    let alpha_out_path = dir.join("mix_kernel_renamed.nssa");
    let recipe_path = dir.join("alpha_recipe.json");
    let verified_out_path = dir.join("mix_kernel_verified.nssa");
    fs::write(&in_path, src).expect("write input .nssa");

    let contract_id = h(b"cli-smoke/contract/mix/v1");
    let abi_id = h(b"cli-smoke/abi/x86_64/v1");
    let toolchain_b3 = h(b"cli-smoke/toolchain/lean4.35.0");

    // 1. `noble recipe replay-alpha`: produces bit-exact alpha-renamed output + canonical recipe JSON
    let replay = Command::new(noble_bin())
        .args(["recipe", "replay-alpha", "--input"])
        .arg(&in_path)
        .args(["--from", "%tmp", "--to", "%sum", "--contract-id"])
        .arg(&contract_id)
        .args(["--abi-id"])
        .arg(&abi_id)
        .args(["--toolchain-blake3"])
        .arg(&toolchain_b3)
        .args(["--out"])
        .arg(&alpha_out_path)
        .args(["--recipe-out"])
        .arg(&recipe_path)
        .arg("--json")
        .output()
        .expect("run noble recipe replay-alpha");
    assert!(
        replay.status.success(),
        "replay-alpha failed: {}",
        String::from_utf8_lossy(&replay.stderr)
    );
    let rj: Value = serde_json::from_slice(&replay.stdout).expect("valid replay-alpha JSON");
    assert_eq!(rj["schema"], "noble-recipe/v1");
    assert_eq!(rj["raw_bytes_changed"], true);
    assert_eq!(rj["cutoff_decision"], "ast_alpha_identical_skip_all");
    assert_eq!(rj["skip_lean_source_proof"], true);
    assert_eq!(rj["skip_caller_reverify"], true);
    assert_eq!(rj["execution_admitted"], false);

    let renamed_bytes = fs::read(&alpha_out_path).expect("read renamed output");
    let renamed_str = String::from_utf8(renamed_bytes.clone()).expect("UTF-8 renamed");
    assert!(renamed_str.contains("// Keep %tmp in comment untouched"));
    assert!(renamed_str.contains("%sum = i64.add %a, %b"));
    assert!(renamed_str.contains("%tmp2 = i64.xor %sum, %a"));

    // 2. `noble recipe inspect`: verifies recipe_blake3 and reports honest non-admission
    let inspect = Command::new(noble_bin())
        .args(["recipe", "inspect", "--recipe"])
        .arg(&recipe_path)
        .arg("--json")
        .output()
        .expect("run noble recipe inspect");
    assert!(
        inspect.status.success(),
        "recipe inspect failed: {}",
        String::from_utf8_lossy(&inspect.stderr)
    );
    let ij: Value = serde_json::from_slice(&inspect.stdout).expect("valid inspect JSON");
    assert_eq!(ij["verified_recipe_digest"], true);
    assert_eq!(ij["execution_admitted"], false);
    assert_eq!(ij["transform"], "ast_alpha_refactor");
    assert_eq!(ij["rule_count"], 0);
    assert_eq!(ij["recipe_blake3"], rj["recipe_blake3"]);

    // 3. `noble recipe verify` (direct AstAlphaRefactor replay mode): bit-exact reproduction!
    let verify_direct = Command::new(noble_bin())
        .args(["recipe", "verify", "--recipe"])
        .arg(&recipe_path)
        .args(["--input"])
        .arg(&in_path)
        .args(["--toolchain-blake3"])
        .arg(&toolchain_b3)
        .args(["--out"])
        .arg(&verified_out_path)
        .arg("--json")
        .output()
        .expect("run noble recipe verify direct");
    assert!(
        verify_direct.status.success(),
        "recipe verify direct failed: {}",
        String::from_utf8_lossy(&verify_direct.stderr)
    );
    let vj: Value = serde_json::from_slice(&verify_direct.stdout).expect("valid verify JSON");
    assert_eq!(vj["verified"], true);
    assert_eq!(vj["mode"], "replayed_ast_alpha_refactor");
    assert_eq!(vj["verified_recipe_digest"], true);
    assert_eq!(vj["verified_output_blake3"], true);
    assert_eq!(vj["verified_toolchain_blake3"], true);
    assert_eq!(vj["cutoff_decision"], "ast_alpha_identical_skip_all");
    assert_eq!(vj["execution_admitted"], false);
    assert_eq!(
        fs::read(&verified_out_path).expect("read verified out"),
        renamed_bytes
    );

    // 4. `noble recipe verify` (supplied --output mode)
    let verify_supplied = Command::new(noble_bin())
        .args(["recipe", "verify", "--recipe"])
        .arg(&recipe_path)
        .args(["--output"])
        .arg(&alpha_out_path)
        .args(["--toolchain-blake3"])
        .arg(&toolchain_b3)
        .arg("--json")
        .output()
        .expect("run noble recipe verify supplied output");
    assert!(
        verify_supplied.status.success(),
        "recipe verify supplied failed: {}",
        String::from_utf8_lossy(&verify_supplied.stderr)
    );
    let vsj: Value =
        serde_json::from_slice(&verify_supplied.stdout).expect("valid verify supplied JSON");
    assert_eq!(vsj["verified"], true);
    assert_eq!(vsj["mode"], "verified_supplied_output");

    // 5. Negative control A: 1-bit tampered recipe_blake3 fails closed on inspect & verify
    let raw_recipe = fs::read_to_string(&recipe_path).expect("read recipe json");
    let orig_digest = ij["recipe_blake3"].as_str().expect("digest str");
    let mut bad_chars: Vec<char> = orig_digest.chars().collect();
    bad_chars[0] = if bad_chars[0] == '0' { '1' } else { '0' };
    let bad_digest: String = bad_chars.into_iter().collect();
    let tampered_recipe_path = dir.join("tampered_recipe.json");
    fs::write(
        &tampered_recipe_path,
        raw_recipe.replace(orig_digest, &bad_digest),
    )
    .expect("write tampered recipe");

    let bad_inspect = Command::new(noble_bin())
        .args(["recipe", "inspect", "--recipe"])
        .arg(&tampered_recipe_path)
        .output()
        .expect("inspect tampered recipe");
    assert!(!bad_inspect.status.success());
    assert!(
        String::from_utf8_lossy(&bad_inspect.stderr).contains("E_RECIPE_DIGEST_MISMATCH"),
        "expected E_RECIPE_DIGEST_MISMATCH, got: {}",
        String::from_utf8_lossy(&bad_inspect.stderr)
    );

    // 6. Negative control B: 1-bit tampered output fails closed
    let mut tampered_out = renamed_bytes.clone();
    tampered_out[0] ^= 0x01;
    let tampered_out_path = dir.join("tampered_out.nssa");
    fs::write(&tampered_out_path, &tampered_out).expect("write tampered out");
    let bad_out = Command::new(noble_bin())
        .args(["recipe", "verify", "--recipe"])
        .arg(&recipe_path)
        .args(["--output"])
        .arg(&tampered_out_path)
        .args(["--toolchain-blake3"])
        .arg(&toolchain_b3)
        .output()
        .expect("verify tampered output");
    assert!(!bad_out.status.success());
    assert!(
        String::from_utf8_lossy(&bad_out.stderr).contains("E_RECIPE_OUTPUT_MISMATCH"),
        "expected E_RECIPE_OUTPUT_MISMATCH, got: {}",
        String::from_utf8_lossy(&bad_out.stderr)
    );

    // 7. Negative control C: wrong toolchain BLAKE3 fails closed
    let wrong_tc = h(b"cli-smoke/toolchain/untrusted");
    let bad_tc = Command::new(noble_bin())
        .args(["recipe", "verify", "--recipe"])
        .arg(&recipe_path)
        .args(["--input"])
        .arg(&in_path)
        .args(["--toolchain-blake3"])
        .arg(&wrong_tc)
        .output()
        .expect("verify wrong toolchain");
    assert!(!bad_tc.status.success());
    assert!(
        String::from_utf8_lossy(&bad_tc.stderr).contains("E_RECIPE_TOOLCHAIN_MISMATCH"),
        "expected E_RECIPE_TOOLCHAIN_MISMATCH, got: {}",
        String::from_utf8_lossy(&bad_tc.stderr)
    );

    // 8. Negative control D: collision on replay-alpha fails closed
    let bad_coll = Command::new(noble_bin())
        .args(["recipe", "replay-alpha", "--input"])
        .arg(&in_path)
        .args(["--from", "%tmp", "--to", "%tmp2"])
        .output()
        .expect("replay-alpha collision");
    assert!(!bad_coll.status.success());
    assert!(
        String::from_utf8_lossy(&bad_coll.stderr).contains("E_RECIPE_IDENT_COLLISION"),
        "expected E_RECIPE_IDENT_COLLISION, got: {}",
        String::from_utf8_lossy(&bad_coll.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_recipe_cutoff_evaluates_all_four_semantic_early_cutoff_branches() {
    let dir = fresh_temp_dir("recipe-cutoff");
    let tc = h(b"cutoff/tc");

    let make_recipe_file = |name: &str, ssa: &str, contract: &str, abi: &str| -> PathBuf {
        let recipe = NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: h(b"cutoff/parent"),
            parent_canonical_ssa_blake3: h(b"cutoff/ssa-base"),
            parent_contract_id: h(b"cutoff/contract-v1"),
            parent_abi_id: h(b"cutoff/abi-x86"),
            pinned_toolchain_blake3: tc.clone(),
            transform: RecipeTransformKind::LowerX86Regalloc,
            rule_hashes: Vec::new(),
            params_canonical_json: r#"{"kernel":"x86_64_cap_attenuate"}"#.to_string(),
            expected_output_blake3: h(name.as_bytes()),
            expected_canonical_ssa_blake3: ssa.to_string(),
            expected_contract_id: contract.to_string(),
            expected_abi_id: abi.to_string(),
        })
        .expect("build cutoff fixture recipe");
        let p = dir.join(format!("{name}.json"));
        fs::write(&p, recipe.to_canonical_json()).expect("write recipe fixture");
        p
    };

    let ssa1 = h(b"cutoff/ssa-1");
    let ssa2 = h(b"cutoff/ssa-2");
    let c1 = h(b"cutoff/contract-1");
    let c2 = h(b"cutoff/contract-2-timeout");
    let abi_x86 = h(b"cutoff/abi-x86");
    let abi_a64 = h(b"cutoff/abi-a64");

    let r_base = make_recipe_file("base", &ssa1, &c1, &abi_x86);
    let r_alpha = make_recipe_file("alpha", &ssa1, &c1, &abi_x86);
    let r_opt = make_recipe_file("opt", &ssa2, &c1, &abi_x86);
    let r_abi = make_recipe_file("new_abi", &ssa1, &c1, &abi_a64);
    let r_break = make_recipe_file("breaking", &ssa2, &c2, &abi_x86);

    let run_cutoff = |old_p: &PathBuf, new_p: &PathBuf| -> Value {
        let out = Command::new(noble_bin())
            .args(["recipe", "cutoff", "--old"])
            .arg(old_p)
            .args(["--new"])
            .arg(new_p)
            .arg("--json")
            .output()
            .expect("run noble recipe cutoff");
        assert!(
            out.status.success(),
            "recipe cutoff failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice(&out.stdout).expect("valid cutoff JSON")
    };

    let j1 = run_cutoff(&r_base, &r_alpha);
    assert_eq!(j1["decision"], "ast_alpha_identical_skip_all");
    assert_eq!(j1["skip_lean_source_proof"], true);
    assert_eq!(j1["skip_caller_reverify"], true);

    let j2 = run_cutoff(&r_base, &r_opt);
    assert_eq!(j2["decision"], "contract_preserved_reuse_callers");
    assert_eq!(j2["skip_lean_source_proof"], false);
    assert_eq!(j2["skip_caller_reverify"], true);

    let j3 = run_cutoff(&r_base, &r_abi);
    assert_eq!(j3["decision"], "contract_preserved_new_abi");
    assert_eq!(j3["skip_lean_source_proof"], true);
    assert_eq!(j3["skip_caller_reverify"], false);
    assert_eq!(j3["reverify_target_abi"], true);

    let j4 = run_cutoff(&r_base, &r_break);
    assert_eq!(j4["decision"], "full_reverify_required");
    assert_eq!(j4["skip_lean_source_proof"], false);
    assert_eq!(j4["skip_caller_reverify"], false);

    let _ = fs::remove_dir_all(&dir);
}

fn assemble_fat_npkg_v2_with_optional_witness(
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    metadata: &[u8],
    x86_slice: &[u8],
    arm_slice: &[u8],
    witness: Option<&[u8]>,
) -> Vec<u8> {
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);
    let mut exec_text = vec![0u8; 4096 + 8];
    exec_text[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_text[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);

    let mut symtab = Vec::with_capacity(NPKG_SYMTAB_ENTRY_SIZE * 2);
    symtab.extend_from_slice(&make_symtab_entry("noble_k", 0, 4, 8, "x86_64-baseline"));
    symtab.extend_from_slice(&make_symtab_entry("noble_k", 4096, 8, 8, "aarch64-neon"));

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(&exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(&nfat);

    let (witness_off, witness_len, witness_b3, extra_witness_flag) = match witness {
        Some(w) if !w.is_empty() => {
            let off = align_up(out.len(), 8);
            out.resize(off, 0);
            out.extend_from_slice(w);
            (
                off as u64,
                w.len() as u64,
                *blake3::hash(w).as_bytes(),
                NPKG_FLAG_HAS_WITNESS,
            )
        }
        _ => (0u64, 0u64, *blake3::hash(&[]).as_bytes(), 0u32),
    };

    let total_len = out.len() as u64;
    let flags =
        NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA | extra_witness_flag;
    let payload_b3 = *blake3::hash(&nfat).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&2u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(nfat.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&witness_off.to_le_bytes());
    out[216..224].copy_from_slice(&witness_len.to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);
    out
}

fn build_provenanced_cli_npkg(
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    canonical_ssa_blake3: &str,
    toolchain_blake3: &str,
    x86_slice: &[u8],
    arm_slice: &[u8],
    witness_bytes: Option<&[u8]>,
) -> (Vec<u8>, NpkgRecipeProvenanceV1) {
    let contract_hex = encode_hex(&contract_id);
    let abi_hex = encode_hex(&abi_id);
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);
    let rule_hash = h(b"noble-rewrite-rule/v1:NobleRewriteTrace.ruleShiftByOneCompact");

    let x86_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_hex.clone(),
        parent_abi_id: abi_hex.clone(),
        pinned_toolchain_blake3: toolchain_blake3.to_string(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        rule_hashes: vec![rule_hash.clone()],
        params_canonical_json: r#"{"kernel":"x86_64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: blake3::hash(x86_slice).to_hex().to_string(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_hex.clone(),
        expected_abi_id: abi_hex.clone(),
    })
    .expect("x86 recipe");

    let arm_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_hex.clone(),
        parent_abi_id: abi_hex.clone(),
        pinned_toolchain_blake3: toolchain_blake3.to_string(),
        transform: RecipeTransformKind::LowerAarch64Lap,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"kernel":"a64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: blake3::hash(arm_slice).to_hex().to_string(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_hex.clone(),
        expected_abi_id: abi_hex.clone(),
    })
    .expect("arm recipe");

    let pkg_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_hex.clone(),
        parent_abi_id: abi_hex.clone(),
        pinned_toolchain_blake3: toolchain_blake3.to_string(),
        transform: RecipeTransformKind::PackFatNpkgV2,
        rule_hashes: vec![rule_hash],
        params_canonical_json: r#"{"symbol":"noble_k"}"#.to_string(),
        expected_output_blake3: blake3::hash(&nfat).to_hex().to_string(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_hex,
        expected_abi_id: abi_hex,
    })
    .expect("pkg recipe");

    let s_x86 = NpkgSliceRecipeEntry::new(
        "x86_64-baseline",
        blake3::hash(x86_slice).to_hex().to_string(),
        x86_slice.len() as u64,
        x86_recipe,
    )
    .expect("x86 slice");
    let s_arm = NpkgSliceRecipeEntry::new(
        "aarch64-neon",
        blake3::hash(arm_slice).to_hex().to_string(),
        arm_slice.len() as u64,
        arm_recipe,
    )
    .expect("arm slice");

    let prov = NpkgRecipeProvenanceV1::build(pkg_recipe, vec![s_x86, s_arm]).expect("build prov");
    let meta = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        prov.to_canonical_json()
    );
    let npkg = assemble_fat_npkg_v2_with_optional_witness(
        spec_id,
        contract_id,
        abi_id,
        meta.as_bytes(),
        x86_slice,
        arm_slice,
        witness_bytes,
    );
    (npkg, prov)
}

#[test]
fn noble_npkg_diff_handles_alpha_identical_contract_mismatch_and_tamper_controls() {
    let dir = fresh_temp_dir("npkg-diff");
    let spec_id = *blake3::hash(b"cli-npkg-diff/spec").as_bytes();
    let contract_v1 = *blake3::hash(b"cli-npkg-diff/contract/v1").as_bytes();
    let contract_v2 = *blake3::hash(b"cli-npkg-diff/contract/v2-break").as_bytes();
    let abi_id = *blake3::hash(b"cli-npkg-diff/abi/v1").as_bytes();
    let tc = h(b"cli-npkg-diff/toolchain");

    let src_v1 = "fn k(%a: u64, %b: u64) -> u64 {\n  %t = i64.add %a, %b\n  ret %t\n}\n";
    let src_alpha = alpha_rename_nssa_ident(src_v1, "%t", "%sum").expect("alpha-rename");
    let canon_v1 = compute_alpha_canonical_ssa_blake3(src_v1);
    let canon_alpha = compute_alpha_canonical_ssa_blake3(&src_alpha);
    assert_eq!(canon_v1, canon_alpha);

    let x86 = b"\x7fELF-NOBLE-X86-diff-v1";
    let arm = b"\x7fELF-NOBLE-A64-diff-v1";
    let (pkg_old, _) =
        build_provenanced_cli_npkg(spec_id, contract_v1, abi_id, &canon_v1, &tc, x86, arm, None);
    let (pkg_alpha, _) =
        build_provenanced_cli_npkg(spec_id, contract_v1, abi_id, &canon_alpha, &tc, x86, arm, None);
    let (pkg_break, _) = build_provenanced_cli_npkg(
        spec_id,
        contract_v2,
        abi_id,
        &h(b"cli-npkg-diff/ssa-v2"),
        &tc,
        b"\x7fELF-NOBLE-X86-diff-v2",
        arm,
        None,
    );

    let old_path = dir.join("old.npkg");
    let alpha_path = dir.join("alpha.npkg");
    let break_path = dir.join("break.npkg");
    let tamper_path = dir.join("tampered.npkg");
    fs::write(&old_path, &pkg_old).expect("write old");
    fs::write(&alpha_path, &pkg_alpha).expect("write alpha");
    fs::write(&break_path, &pkg_break).expect("write break");
    let mut tampered = pkg_alpha.clone();
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    fs::write(&tamper_path, &tampered).expect("write tampered");

    // 1. Alpha-identical diff -> ReuseCachedNoReprove, execution_admitted: false
    let out_alpha = Command::new(noble_bin())
        .args(["npkg", "diff", "--old"])
        .arg(&old_path)
        .args(["--new"])
        .arg(&alpha_path)
        .args(["--required-contract-id", &encode_hex(&contract_v1), "--json"])
        .output()
        .expect("run noble npkg diff alpha");
    assert!(
        out_alpha.status.success(),
        "npkg diff alpha failed: {}",
        String::from_utf8_lossy(&out_alpha.stderr)
    );
    let ja: Value = serde_json::from_slice(&out_alpha.stdout).expect("valid alpha diff JSON");
    assert_eq!(ja["upgrade_decision"], "reuse_cached_no_reprove");
    assert_eq!(ja["upgrade_decision_variant"], "ReuseCachedNoReprove");
    assert_eq!(ja["compatible"], true);
    assert_eq!(ja["hotswap_compatible"], true);
    assert_eq!(ja["callers_affected"], false);
    assert_eq!(ja["execution_admitted"], false);

    // 2. Contract mismatch -> non-zero exit + E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE + honest JSON
    let out_break = Command::new(noble_bin())
        .args(["npkg", "diff", "--old"])
        .arg(&old_path)
        .args(["--new"])
        .arg(&break_path)
        .arg("--json")
        .output()
        .expect("run noble npkg diff break");
    assert!(!out_break.status.success(), "contract break must exit non-zero");
    assert!(
        String::from_utf8_lossy(&out_break.stderr).contains("E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE"),
        "expected contract incompatibility code, got: {}",
        String::from_utf8_lossy(&out_break.stderr)
    );
    let jb: Value = serde_json::from_slice(&out_break.stdout).expect("valid break diff JSON");
    assert_eq!(jb["compatible"], false);
    assert_eq!(jb["hotswap_compatible"], false);
    assert_eq!(jb["execution_admitted"], false);

    // 3. Tampered .npkg -> non-zero fail-closed exit
    let out_tamper = Command::new(noble_bin())
        .args(["npkg", "diff", "--old"])
        .arg(&old_path)
        .args(["--new"])
        .arg(&tamper_path)
        .output()
        .expect("run noble npkg diff tampered");
    assert!(!out_tamper.status.success(), "tampered npkg must fail closed");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_npkg_reproduce_matches_original_and_alpha_renamed_source_and_rejects_wrong_source() {
    let dir = fresh_temp_dir("npkg-reproduce");
    let spec_id = *blake3::hash(b"cli-npkg-repro/spec").as_bytes();
    let contract_id = *blake3::hash(b"cli-npkg-repro/contract").as_bytes();
    let abi_id = *blake3::hash(b"cli-npkg-repro/abi").as_bytes();
    let tc = h(b"cli-npkg-repro/toolchain");
    let wrong_tc = h(b"cli-npkg-repro/wrong-toolchain");

    let src = "fn qr(%a: u64, %b: u64) -> u64 {\n  %tmp = i64.add %a, %b\n  %res = i64.xor %tmp, %b\n  ret %res\n}\n";
    let src_alpha = alpha_rename_nssa_ident(src, "%tmp", "%sum").expect("alpha-rename");
    let src_wrong = "fn qr(%a: u64, %b: u64) -> u64 {\n  %tmp = i64.sub %a, %b\n  ret %tmp\n}\n";
    let canon = compute_alpha_canonical_ssa_blake3(src);

    let (pkg, prov) = build_provenanced_cli_npkg(
        spec_id,
        contract_id,
        abi_id,
        &canon,
        &tc,
        b"\x7fELF-NOBLE-X86-repro",
        b"\x7fELF-NOBLE-A64-repro",
        None,
    );

    let pkg_path = dir.join("kernel.npkg");
    let src_path = dir.join("kernel.nssa");
    let alpha_path = dir.join("kernel_alpha.nssa");
    let wrong_path = dir.join("kernel_wrong.nssa");
    fs::write(&pkg_path, &pkg).expect("write pkg");
    fs::write(&src_path, src).expect("write src");
    fs::write(&alpha_path, &src_alpha).expect("write alpha");
    fs::write(&wrong_path, src_wrong).expect("write wrong");

    // 1. Exact matching source + toolchain -> matched: true, execution_admitted: false
    let out_ok = Command::new(noble_bin())
        .args(["npkg", "reproduce", "--npkg"])
        .arg(&pkg_path)
        .args(["--source"])
        .arg(&src_path)
        .args(["--toolchain-blake3", &tc, "--json"])
        .output()
        .expect("run npkg reproduce ok");
    assert!(
        out_ok.status.success(),
        "npkg reproduce failed: {}",
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let jok: Value = serde_json::from_slice(&out_ok.stdout).expect("valid reproduce JSON");
    assert_eq!(jok["matched"], true);
    assert_eq!(jok["provenance_blake3_matched"], true);
    assert_eq!(jok["expected_provenance_blake3"], prov.provenance_blake3);
    assert_eq!(jok["reproduced_provenance_blake3"], prov.provenance_blake3);
    assert_eq!(jok["execution_admitted"], false);
    assert_eq!(jok["slices"].as_array().expect("slices").len(), 2);

    // 2. Alpha-renamed source reproduces identically!
    let out_alpha = Command::new(noble_bin())
        .args(["npkg", "reproduce", "--npkg"])
        .arg(&pkg_path)
        .args(["--source"])
        .arg(&alpha_path)
        .args(["--toolchain-blake3", &tc, "--json"])
        .output()
        .expect("run npkg reproduce alpha");
    assert!(
        out_alpha.status.success(),
        "npkg reproduce alpha failed: {}",
        String::from_utf8_lossy(&out_alpha.stderr)
    );
    let jalpha: Value = serde_json::from_slice(&out_alpha.stdout).expect("valid alpha repro JSON");
    assert_eq!(jalpha["matched"], true);
    assert_eq!(jalpha["provenance_blake3_matched"], true);
    assert_eq!(jalpha["execution_admitted"], false);

    // 3. Wrong (semantically different) source -> exits non-zero, matched: false
    let out_wrong = Command::new(noble_bin())
        .args(["npkg", "reproduce", "--npkg"])
        .arg(&pkg_path)
        .args(["--source"])
        .arg(&wrong_path)
        .args(["--toolchain-blake3", &tc, "--json"])
        .output()
        .expect("run npkg reproduce wrong source");
    assert!(!out_wrong.status.success(), "wrong source must exit non-zero");
    assert!(
        String::from_utf8_lossy(&out_wrong.stderr).contains("E_NPKG_REPRODUCE_SOURCE_MISMATCH"),
        "expected source mismatch code, got: {}",
        String::from_utf8_lossy(&out_wrong.stderr)
    );
    let jw: Value = serde_json::from_slice(&out_wrong.stdout).expect("valid wrong repro JSON");
    assert_eq!(jw["matched"], false);
    assert_eq!(jw["source_canonical_ssa_matched"], false);
    assert_eq!(jw["execution_admitted"], false);

    // 4. Wrong toolchain -> exits non-zero, E_RECIPE_TOOLCHAIN_MISMATCH
    let out_tc = Command::new(noble_bin())
        .args(["npkg", "reproduce", "--npkg"])
        .arg(&pkg_path)
        .args(["--source"])
        .arg(&src_path)
        .args(["--toolchain-blake3", &wrong_tc, "--json"])
        .output()
        .expect("run npkg reproduce wrong tc");
    assert!(!out_tc.status.success(), "wrong toolchain must exit non-zero");
    assert!(
        String::from_utf8_lossy(&out_tc.stderr).contains("E_RECIPE_TOOLCHAIN_MISMATCH"),
        "expected toolchain mismatch code, got: {}",
        String::from_utf8_lossy(&out_tc.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_npkg_inspect_witness_verifies_compact_witness_and_rejects_tamper_fail_closed() {
    let dir = fresh_temp_dir("npkg-inspect-witness");
    let spec_id = *blake3::hash(b"cli-npkg-witness/spec").as_bytes();
    let contract_id = *blake3::hash(b"cli-npkg-witness/contract").as_bytes();
    let abi_id = *blake3::hash(b"cli-npkg-witness/abi").as_bytes();
    let tc = h(b"cli-npkg-witness/toolchain");
    let canon = h(b"cli-npkg-witness/ssa");

    let x86_slice = b"\x7fELF-NOBLE-X86-witness-slice-bytes";
    let arm_slice = b"\x7fELF-NOBLE-A64-witness-slice-bytes";
    let x86_b3 = blake3::hash(x86_slice).to_hex().to_string();

    // 1. Valid ProvedRewriteTraceWitness bound to x86_64-baseline slice
    let trace_witness = NpkgCompactWitnessV1::build(
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: h(b"base-slice"),
            optimized_slice_blake3: x86_b3.clone(),
            base_receipt_blake3: h(b"base-receipt"),
            rule_hashes: vec![h(b"noble-rewrite-rule/v1:NobleRewriteTrace.ruleShiftByOneCompact")],
            rule_offsets: vec![0u32],
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: x86_slice.len() as u32,
            byte_len_after: x86_slice.len() as u32,
        },
    )
    .expect("build trace witness");
    let trace_json = trace_witness.to_canonical_json();

    let (pkg_trace, _) = build_provenanced_cli_npkg(
        spec_id,
        contract_id,
        abi_id,
        &canon,
        &tc,
        x86_slice,
        arm_slice,
        Some(trace_json.as_bytes()),
    );
    let trace_path = dir.join("with_trace.npkg");
    fs::write(&trace_path, &pkg_trace).expect("write trace npkg");

    let out_trace = Command::new(noble_bin())
        .args(["npkg", "inspect-witness", "--npkg"])
        .arg(&trace_path)
        .arg("--json")
        .output()
        .expect("inspect trace witness");
    assert!(
        out_trace.status.success(),
        "inspect-witness trace failed: {}",
        String::from_utf8_lossy(&out_trace.stderr)
    );
    let jt: Value = serde_json::from_slice(&out_trace.stdout).expect("valid trace witness JSON");
    assert_eq!(jt["witness_kind"], "proved_rewrite_trace_witness");
    assert_eq!(jt["witness_kind_variant"], "ProvedRewriteTraceWitness");
    assert_eq!(jt["trust_role"], "transport_pointer_or_trace_only");
    assert_eq!(jt["execution_admitted"], false);
    assert_eq!(jt["slice_binding_verified"], true);
    assert_eq!(jt["bound_slice_isa"], "x86_64-baseline");
    assert_eq!(jt["bound_slice_blake3"], x86_b3);
    assert_eq!(jt["provenance_present"], true);

    // 2. Valid ChunkedCastoreManifestRef compact witness
    let chunked_witness = NpkgCompactWitnessV1::build(
        NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: h(b"full-proof"),
            manifest_castore_root: format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", h(b"manifest-root")),
            chunk_count: 16,
            total_logical_bytes: 2_097_152,
            shared_base_chunks: 14,
        },
    )
    .expect("build chunked witness");
    let chunked_json = chunked_witness.to_canonical_json();
    let (pkg_chunked, _) = build_provenanced_cli_npkg(
        spec_id,
        contract_id,
        abi_id,
        &canon,
        &tc,
        x86_slice,
        arm_slice,
        Some(chunked_json.as_bytes()),
    );
    let chunked_path = dir.join("with_chunked.npkg");
    fs::write(&chunked_path, &pkg_chunked).expect("write chunked npkg");

    let out_chunked = Command::new(noble_bin())
        .args(["npkg", "inspect-witness", "--npkg"])
        .arg(&chunked_path)
        .arg("--json")
        .output()
        .expect("inspect chunked witness");
    assert!(
        out_chunked.status.success(),
        "inspect-witness chunked failed: {}",
        String::from_utf8_lossy(&out_chunked.stderr)
    );
    let jc: Value = serde_json::from_slice(&out_chunked.stdout).expect("valid chunked JSON");
    assert_eq!(jc["witness_kind"], "chunked_castore_manifest_ref");
    assert_eq!(jc["trust_role"], "transport_pointer_or_trace_only");
    assert_eq!(jc["execution_admitted"], false);
    assert_eq!(jc["full_witness_reference_bytes"], 2_097_152);
    assert!(jc["compact_witness_bytes"].as_u64().expect("bytes") < 2048);

    // 3. Negative control A: tampered witness_blake3 (re-sealed container) -> E_NPKG_WITNESS_DIGEST_MISMATCH
    let mut bad_chars: Vec<char> = trace_witness.witness_blake3.chars().collect();
    bad_chars[0] = if bad_chars[0] == '0' { '1' } else { '0' };
    let bad_hex: String = bad_chars.into_iter().collect();
    let tampered_witness_json = trace_json.replace(&trace_witness.witness_blake3, &bad_hex);
    let (pkg_bad_digest, _) = build_provenanced_cli_npkg(
        spec_id,
        contract_id,
        abi_id,
        &canon,
        &tc,
        x86_slice,
        arm_slice,
        Some(tampered_witness_json.as_bytes()),
    );
    let bad_digest_path = dir.join("bad_witness_digest.npkg");
    fs::write(&bad_digest_path, &pkg_bad_digest).expect("write bad digest npkg");
    let out_bad_digest = Command::new(noble_bin())
        .args(["npkg", "inspect-witness", "--npkg"])
        .arg(&bad_digest_path)
        .output()
        .expect("inspect tampered witness digest");
    assert!(!out_bad_digest.status.success(), "tampered witness digest must fail closed");
    assert!(
        String::from_utf8_lossy(&out_bad_digest.stderr).contains("E_NPKG_WITNESS_DIGEST_MISMATCH"),
        "expected E_NPKG_WITNESS_DIGEST_MISMATCH, got: {}",
        String::from_utf8_lossy(&out_bad_digest.stderr)
    );

    // 4. Negative control B: ProvedRewriteTraceWitness pointing to non-matching slice digest -> E_NPKG_WITNESS_SLICE_MISMATCH
    let wrong_slice_witness = NpkgCompactWitnessV1::build(
        NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: h(b"base-slice"),
            optimized_slice_blake3: h(b"completely-different-slice"),
            base_receipt_blake3: h(b"base-receipt"),
            rule_hashes: vec![h(b"noble-rewrite-rule/v1:NobleRewriteTrace.ruleShiftByOneCompact")],
            rule_offsets: vec![0u32],
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: x86_slice.len() as u32,
            byte_len_after: x86_slice.len() as u32,
        },
    )
    .expect("build wrong-slice witness");
    let wrong_slice_json = wrong_slice_witness.to_canonical_json();
    let (pkg_wrong_slice, _) = build_provenanced_cli_npkg(
        spec_id,
        contract_id,
        abi_id,
        &canon,
        &tc,
        x86_slice,
        arm_slice,
        Some(wrong_slice_json.as_bytes()),
    );
    let wrong_slice_path = dir.join("wrong_witness_slice.npkg");
    fs::write(&wrong_slice_path, &pkg_wrong_slice).expect("write wrong slice npkg");
    let out_wrong_slice = Command::new(noble_bin())
        .args(["npkg", "inspect-witness", "--npkg"])
        .arg(&wrong_slice_path)
        .output()
        .expect("inspect wrong-slice witness");
    assert!(!out_wrong_slice.status.success(), "mismatched witness slice must fail closed");
    assert!(
        String::from_utf8_lossy(&out_wrong_slice.stderr).contains("E_NPKG_WITNESS_SLICE_MISMATCH"),
        "expected E_NPKG_WITNESS_SLICE_MISMATCH, got: {}",
        String::from_utf8_lossy(&out_wrong_slice.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn noble_npkg_reproduce_rejects_empty_v1_slices_and_mutated_header_abi_id() {
    let dir = fresh_temp_dir("npkg-repro-gate-reg");
    let spec_id = *blake3::hash(b"cli-repro-reg/spec").as_bytes();
    let contract_id = *blake3::hash(b"cli-repro-reg/contract").as_bytes();
    let abi_id = *blake3::hash(b"cli-repro-reg/abi").as_bytes();
    let mutated_abi_id = *blake3::hash(b"cli-repro-reg/abi-mutated").as_bytes();
    let tc = h(b"cli-repro-reg/toolchain");
    let src = "fn qr(%a: u64, %b: u64) -> u64 {\n  %tmp = i64.add %a, %b\n  ret %tmp\n}\n";
    let canon = compute_alpha_canonical_ssa_blake3(src);

    let src_path = dir.join("qr.nssa");
    fs::write(&src_path, src).expect("write src");

    // 1. Mutated header abi_id with stale provenance -> rejected with E_NPKG_RECIPE_SLICE_MISMATCH!
    let x86_slice = b"\x7fELF-NOBLE-X86-repro-reg";
    let arm_slice = b"\x7fELF-NOBLE-A64-repro-reg";
    let (_, prov) = build_provenanced_cli_npkg(
        spec_id,
        contract_id,
        abi_id,
        &canon,
        &tc,
        x86_slice,
        arm_slice,
        None,
    );
    let stale_meta = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        prov.to_canonical_json()
    );
    let mut_abi_pkg = assemble_fat_npkg_v2_with_optional_witness(
        spec_id,
        contract_id,
        mutated_abi_id,
        stale_meta.as_bytes(),
        x86_slice,
        arm_slice,
        None,
    );
    let mut_abi_path = dir.join("mut_abi.npkg");
    fs::write(&mut_abi_path, &mut_abi_pkg).expect("write mut abi pkg");

    let out_mut_abi = Command::new(noble_bin())
        .args(["npkg", "reproduce", "--npkg"])
        .arg(&mut_abi_path)
        .args(["--source"])
        .arg(&src_path)
        .args(["--toolchain-blake3", &tc])
        .output()
        .expect("run reproduce mut abi");
    assert!(!out_mut_abi.status.success(), "mutated header abi_id must fail closed");
    assert!(
        String::from_utf8_lossy(&out_mut_abi.stderr).contains("E_NPKG_RECIPE_SLICE_MISMATCH"),
        "expected E_NPKG_RECIPE_SLICE_MISMATCH, got: {}",
        String::from_utf8_lossy(&out_mut_abi.stderr)
    );

    // 2. SingleIsaV1 container with empty `slice_recipes: []` -> rejected with E_NPKG_RECIPE_MISSING_SLICE!
    let exec_v1 = [0x90u8, 0x90, 0x90, 0xc3];
    let payload_v1 = b"\x7fELF-single-isa-v1-repro-empty";
    let sym_v1 = make_symtab_entry("noble_k", 0, 4, 8, "x86_64-baseline");
    let v1_pkg_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canon.clone(),
        parent_canonical_ssa_blake3: canon.clone(),
        parent_contract_id: encode_hex(&contract_id),
        parent_abi_id: encode_hex(&abi_id),
        pinned_toolchain_blake3: tc.clone(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        rule_hashes: Vec::new(),
        params_canonical_json: r#"{"symbol":"noble_k"}"#.to_string(),
        expected_output_blake3: blake3::hash(payload_v1).to_hex().to_string(),
        expected_canonical_ssa_blake3: canon,
        expected_contract_id: encode_hex(&contract_id),
        expected_abi_id: encode_hex(&abi_id),
    })
    .expect("v1 pkg recipe");
    let v1_empty_prov =
        NpkgRecipeProvenanceV1::build(v1_pkg_recipe, Vec::new()).expect("v1 empty prov");
    let v1_meta = format!(
        "{{\"schema\":\"npkg-metadata/v1\",\"recipe_provenance\":{}}}",
        v1_empty_prov.to_canonical_json()
    );
    let mut v1_pkg = vec![0u8; NPKG_HEADER_SIZE];
    let sym_off = v1_pkg.len() as u64;
    v1_pkg.extend_from_slice(&sym_v1);
    let meta_off = align_up(v1_pkg.len(), 8);
    v1_pkg.resize(meta_off, 0);
    v1_pkg.extend_from_slice(v1_meta.as_bytes());
    let exec_off = align_up(v1_pkg.len(), NPKG_PAGE_SIZE as usize);
    v1_pkg.resize(exec_off, 0);
    v1_pkg.extend_from_slice(&exec_v1);
    let pay_off = align_up(v1_pkg.len(), NPKG_PAGE_SIZE as usize);
    v1_pkg.resize(pay_off, 0);
    v1_pkg.extend_from_slice(payload_v1);
    let total_len = v1_pkg.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN;
    let pay_b3 = *blake3::hash(payload_v1).as_bytes();
    let sym_b3 = *blake3::hash(&sym_v1).as_bytes();
    let meta_b3 = *blake3::hash(v1_meta.as_bytes()).as_bytes();
    let exec_b3 = *blake3::hash(&exec_v1).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();
    v1_pkg[0..8].copy_from_slice(&noble_verify_core::npkg_core::NPKG_MAGIC);
    v1_pkg[8..12].copy_from_slice(&noble_verify_core::npkg_core::NPKG_VERSION.to_le_bytes());
    v1_pkg[12..16].copy_from_slice(&flags.to_le_bytes());
    v1_pkg[16..48].copy_from_slice(&spec_id);
    v1_pkg[48..80].copy_from_slice(&contract_id);
    v1_pkg[80..112].copy_from_slice(&abi_id);
    v1_pkg[112..144].copy_from_slice(&pay_b3);
    v1_pkg[144..152].copy_from_slice(&sym_off.to_le_bytes());
    v1_pkg[152..156].copy_from_slice(&1u32.to_le_bytes());
    v1_pkg[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    v1_pkg[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
    v1_pkg[168..176].copy_from_slice(&(v1_meta.len() as u64).to_le_bytes());
    v1_pkg[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
    v1_pkg[184..192].copy_from_slice(&(payload_v1.len() as u64).to_le_bytes());
    v1_pkg[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
    v1_pkg[200..208].copy_from_slice(&(exec_v1.len() as u64).to_le_bytes());
    v1_pkg[240..248].copy_from_slice(&total_len.to_le_bytes());
    v1_pkg[256..288].copy_from_slice(&sym_b3);
    v1_pkg[288..320].copy_from_slice(&meta_b3);
    v1_pkg[320..352].copy_from_slice(&pay_b3);
    v1_pkg[352..384].copy_from_slice(&exec_b3);
    v1_pkg[384..416].copy_from_slice(&empty_b3);
    v1_pkg[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&v1_pkg[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    v1_pkg[480..512].copy_from_slice(&hdr_b3);

    let v1_empty_path = dir.join("v1_empty_slices.npkg");
    fs::write(&v1_empty_path, &v1_pkg).expect("write v1 empty slices");
    let out_v1_empty = Command::new(noble_bin())
        .args(["npkg", "reproduce", "--npkg"])
        .arg(&v1_empty_path)
        .args(["--source"])
        .arg(&src_path)
        .args(["--toolchain-blake3", &tc])
        .output()
        .expect("run reproduce v1 empty");
    assert!(!out_v1_empty.status.success(), "SingleIsaV1 with empty slice_recipes must fail closed");
    assert!(
        String::from_utf8_lossy(&out_v1_empty.stderr).contains("E_NPKG_RECIPE_MISSING_SLICE"),
        "expected E_NPKG_RECIPE_MISSING_SLICE, got: {}",
        String::from_utf8_lossy(&out_v1_empty.stderr)
    );

    let _ = fs::remove_dir_all(&dir);
}
