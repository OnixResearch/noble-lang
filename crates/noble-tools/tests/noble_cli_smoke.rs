#![forbid(unsafe_code)]
//! Integration smoke tests for the unified `noble` CLI binary.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
    NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED,
    NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE,
    NPKG_VERSION, NPKG_VERSION_V2,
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
    assert_eq!(schemas.len(), 6);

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
    assert_eq!(json["schema_count"], 6);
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

#[test]
fn noble_inspect_npkg_handles_v1_v2_and_rejects_tampered_bytes_fail_closed() {
    let dir = fresh_temp_dir("inspect-npkg");

    // 1. Valid synthetic v1 single-ISA npkg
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
    let v1_path = dir.join("valid_v1.npkg");
    fs::write(&v1_path, &v1_bytes).expect("write v1 npkg");

    let out_v1 = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&v1_path)
        .arg("--json")
        .output()
        .expect("inspect v1");
    assert!(
        out_v1.status.success(),
        "inspect-npkg v1 failed: {}",
        String::from_utf8_lossy(&out_v1.stderr)
    );
    let j1: Value = serde_json::from_slice(&out_v1.stdout).expect("v1 inspect JSON");
    assert_eq!(j1["format"], "single_isa_v1");
    assert_eq!(j1["version"], 1);
    assert_eq!(j1["admission_status"], "inspected_unauthenticated");
    assert_eq!(j1["authenticated"], false);
    assert_eq!(j1["admitted"], false);
    assert_eq!(j1["symbols"][0]["name"], "noble_smoke_k");

    // 2. Valid synthetic v2 fat multi-ISA npkg
    let spec_v2 = *blake3::hash(b"cli-smoke-spec-v2").as_bytes();
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx512Vl, b"x86-slice-payload"),
        (NpkgCoreIsaProfile::Aarch64Neon, b"arm-slice-payload"),
    ]);
    let mut exec_v2 = vec![0u8; 4096 + 8];
    exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_v2[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
    let mut symtab_v2 = Vec::new();
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_b3", 0, 4, 8, "x86_64-avx512vl"));
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_b3", 4096, 8, 8, "aarch64-neon"));
    let v2_bytes = build_npkg_fixture(
        NPKG_MAGIC_V2,
        NPKG_VERSION_V2,
        NPKG_FLAG_FAT_MULTI_ISA,
        spec_v2,
        &symtab_v2,
        2,
        br#"{"schema":"npkg-fat-metadata/v1"}"#,
        &exec_v2,
        &nfat,
    );
    let v2_path = dir.join("valid_v2.npkg");
    fs::write(&v2_path, &v2_bytes).expect("write v2 npkg");

    let out_v2 = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&v2_path)
        .arg("--json")
        .output()
        .expect("inspect v2");
    assert!(
        out_v2.status.success(),
        "inspect-npkg v2 failed: {}",
        String::from_utf8_lossy(&out_v2.stderr)
    );
    let j2: Value = serde_json::from_slice(&out_v2.stdout).expect("v2 inspect JSON");
    assert_eq!(j2["format"], "fat_multi_isa_v2");
    assert_eq!(j2["version"], 2);
    assert_eq!(j2["is_fat_multi_isa"], true);
    assert_eq!(j2["fat_slices"].as_array().expect("slices").len(), 2);

    // 3. Tampered exec_text byte -> fail-closed non-zero exit
    let mut tampered = v1_bytes.clone();
    let exec_off = j1["sections"]["exec_text"]["offset"].as_u64().expect("off") as usize;
    tampered[exec_off] ^= 0x01;
    let tampered_path = dir.join("tampered.npkg");
    fs::write(&tampered_path, &tampered).expect("write tampered");

    let out_bad = Command::new(noble_bin())
        .args(["inspect-npkg", "--npkg"])
        .arg(&tampered_path)
        .output()
        .expect("inspect tampered");
    assert!(!out_bad.status.success(), "tampered npkg must fail closed");
    let stderr = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        stderr.contains("E_NPKG_CORE_SECTION_HASH_MISMATCH"),
        "expected section hash mismatch, got: {stderr}"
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
