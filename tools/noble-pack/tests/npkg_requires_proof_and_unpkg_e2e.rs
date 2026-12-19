#![forbid(unsafe_code)]
//! E2E tests for `.npkg` Mandatory Proof Gate (`E_NPKG_PROOF_REQUIRED`) and `.unpkg` Unverified
//! Container Format (`UNPK\x01\x00\x00\x00`, `E_UNPKG_NOT_NPKG`, `E_UNPKG_CORRUPT`).

use std::env;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_pack::format::{
    pack_npkg, parse_and_verify_npkg_integrity, NpkgError, NpkgMetadata, NpkgMetadataSymbol,
    PackInputs,
};
use noble_pack::isa::ELF_MACHINE_X86_64;
use noble_pack::unpkg::{
    pack_unpkg, parse_and_verify_unpkg_integrity, E_NPKG_PROOF_REQUIRED, E_UNPKG_CORRUPT,
    E_UNPKG_NOT_NPKG, UNPKG_MAGIC, UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
};
use noble_pack::verify::{verify_npkg_bytes, VerifyOptions};
use noble_pcc_core::nld1_nfat_core::{NLD1_HEADER_BYTES, NLD1_HEADER_PREFIX_BYTES};
use noble_pcc_core::npkg_header_core::NPKG_MAGIC_V3;

static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!(
            "noble-pack-unpkg-e2e-{label}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn build_synthetic_elf64_x86(code: &[u8]) -> Vec<u8> {
    let text_off: usize = 4096;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&ELF_MACHINE_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = 120usize;
    let code_len = u64::try_from(code.len()).expect("code len");
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn minimal_valid_nld1_wire() -> Vec<u8> {
    let mut wire = vec![0u8; NLD1_HEADER_BYTES + 4];
    wire[0..4].copy_from_slice(b"NLD1");
    wire[4..6].copy_from_slice(&1u16.to_le_bytes());
    wire[6..8].copy_from_slice(&0u16.to_le_bytes());
    wire[8..40].copy_from_slice(&[0xab; 32]);
    wire[40..44].copy_from_slice(&1u32.to_le_bytes());
    wire[44..48].copy_from_slice(&1u32.to_le_bytes());
    wire[96..100].copy_from_slice(&[0x01, 0x02, 0x03, 0x04]);
    let mut h = blake3::Hasher::new();
    h.update(b"noble-lean-delta-export/v1\0");
    h.update(&wire[0..NLD1_HEADER_PREFIX_BYTES]);
    h.update(&wire[NLD1_HEADER_BYTES..]);
    wire[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES].copy_from_slice(h.finalize().as_bytes());
    wire
}

fn sample_metadata() -> NpkgMetadata {
    NpkgMetadata {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "demo_gate.so".to_string(),
        git_commit: Some("deadbeef".to_string()),
        verification_tier: "AUTHENTICATED_BYTES".to_string(),
        evidence_scope: None,
        semantic_admission: Some(false),
        isa_required: "x86_64-baseline".to_string(),
        spec_id: "aa".repeat(32),
        contract_id: "bb".repeat(32),
        abi_id: "cc".repeat(32),
        text_vaddr: Some(4096),
        max_stack_bound_bytes: Some(32),
        symbols: vec![NpkgMetadataSymbol {
            name: "demo_kernel".to_string(),
            vaddr: Some(4096),
            exec_offset: None,
            size_bytes: 16,
            stack_bound_bytes: 32,
            isa_required: "x86_64-baseline".to_string(),
            artifact_blake3: None,
            nssa_source: None,
            lean_proof: None,
            lean_def: Some("Noble.Spec.demo_kernel".to_string()),
            verification_tier: None,
            evidence_scope: None,
            semantic_admission: Some(false),
        }],
        isa_slices: Vec::new(),
        recipe_provenance: None,
    }
}

#[test]
fn npkg_pack_without_nld1_fails_closed_and_with_nld1_emits_v3() {
    let tmp = TempDirGuard::create("pack-proof-gate");
    let elf = build_synthetic_elf64_x86(&[0xC3u8; 16]);
    let elf_path = tmp.path.join("demo.so");
    let meta_path = tmp.path.join("meta.json");
    let npkg_out = tmp.path.join("demo.npkg");
    fs::write(&elf_path, &elf).expect("write elf");
    fs::write(
        &meta_path,
        serde_json::to_vec_pretty(&sample_metadata()).expect("serialize meta"),
    )
    .expect("write meta");

    // 1. Packing `.npkg` WITHOUT `--nld1-dir` MUST fail closed with E_NPKG_PROOF_REQUIRED!
    let denied = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack", "--elf"])
        .arg(&elf_path)
        .args(["--metadata"])
        .arg(&meta_path)
        .args(["--out"])
        .arg(&npkg_out)
        .output()
        .expect("run unproved pack");
    assert!(
        !denied.status.success(),
        "packing .npkg without NLD1 proofs MUST fail closed"
    );
    let stderr = String::from_utf8_lossy(&denied.stderr);
    assert!(
        stderr.contains(E_NPKG_PROOF_REQUIRED),
        "expected {E_NPKG_PROOF_REQUIRED}, got: {stderr}"
    );
    assert!(
        stderr.contains("pack-unpkg"),
        "error message should guide user to pack-unpkg: {stderr}"
    );
    assert!(
        !npkg_out.exists(),
        "failed pack must not leave an unproved .npkg on disk"
    );

    // 2. Packing `.npkg` WITH empty `--nld1-dir` (missing symbol proof) MUST fail closed!
    let empty_dir = tmp.path.join("empty_nld1");
    fs::create_dir_all(&empty_dir).expect("mkdir empty_nld1");
    let missing = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack", "--elf"])
        .arg(&elf_path)
        .args(["--metadata"])
        .arg(&meta_path)
        .args(["--nld1-dir"])
        .arg(&empty_dir)
        .args(["--out"])
        .arg(&npkg_out)
        .output()
        .expect("run pack with missing nld1");
    assert!(!missing.status.success());
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains(E_NPKG_PROOF_REQUIRED),
        "expected {E_NPKG_PROOF_REQUIRED} when symbol .nld1 is absent"
    );

    // 3. Packing `.npkg` WITH valid per-symbol `.nld1` emits canonical `.npkg` v3 (`NPKG\x03`)!
    let nld1_dir = tmp.path.join("nld1_proofs");
    fs::create_dir_all(&nld1_dir).expect("mkdir nld1_proofs");
    fs::write(nld1_dir.join("demo_kernel.nld1"), minimal_valid_nld1_wire()).expect("write nld1");
    let ok = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack", "--elf"])
        .arg(&elf_path)
        .args(["--metadata"])
        .arg(&meta_path)
        .args(["--nld1-dir"])
        .arg(&nld1_dir)
        .args(["--out"])
        .arg(&npkg_out)
        .output()
        .expect("run v3 pack");
    assert!(
        ok.status.success(),
        "pack with valid NLD1 failed: {}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let out_json: serde_json::Value =
        serde_json::from_slice(&ok.stdout).expect("parse v3 pack json");
    assert_eq!(out_json["format"], "npkg/v3");
    assert_eq!(out_json["version"], 3);
    assert_eq!(out_json["proof_present"], true);
    let written = fs::read(&npkg_out).expect("read v3 npkg");
    assert_eq!(&written[0..8], &NPKG_MAGIC_V3);
}

#[test]
fn unpkg_roundtrip_tamper_rejection_and_forged_npkg_extension_fail_closed() {
    let tmp = TempDirGuard::create("unpkg-forged");
    let elf = build_synthetic_elf64_x86(&[0xC3u8; 16]);
    let elf_path = tmp.path.join("demo.so");
    let meta_path = tmp.path.join("meta.json");
    let unpkg_out = tmp.path.join("demo.unpkg");
    fs::write(&elf_path, &elf).expect("write elf");
    fs::write(
        &meta_path,
        serde_json::to_vec_pretty(&sample_metadata()).expect("serialize meta"),
    )
    .expect("write meta");

    // 1. `pack-unpkg --out evil.npkg` MUST fail closed with E_NPKG_PROOF_REQUIRED!
    let bad_ext = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--elf"])
        .arg(&elf_path)
        .args(["--metadata"])
        .arg(&meta_path)
        .args(["--out"])
        .arg(tmp.path.join("evil.npkg"))
        .output()
        .expect("run pack-unpkg to .npkg");
    assert!(!bad_ext.status.success());
    assert!(
        String::from_utf8_lossy(&bad_ext.stderr).contains(E_NPKG_PROOF_REQUIRED),
        "pack-unpkg to .npkg must fail with {E_NPKG_PROOF_REQUIRED}"
    );

    // 2. `pack-unpkg --out demo.unpkg` succeeds and writes UNPK\x01\x00\x00\x00!
    let pack_res = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["pack-unpkg", "--elf"])
        .arg(&elf_path)
        .args(["--metadata"])
        .arg(&meta_path)
        .args(["--out"])
        .arg(&unpkg_out)
        .output()
        .expect("run pack-unpkg");
    assert!(
        pack_res.status.success(),
        "pack-unpkg failed: {}",
        String::from_utf8_lossy(&pack_res.stderr)
    );
    let pack_json: serde_json::Value =
        serde_json::from_slice(&pack_res.stdout).expect("parse pack-unpkg json");
    assert_eq!(pack_json["kind"], "unpkg_unverified");
    assert_eq!(pack_json["admitted"], false);
    assert_eq!(pack_json["proof_present"], false);
    assert_eq!(
        pack_json["evidence_depth"],
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    );

    let unpkg_bytes = fs::read(&unpkg_out).expect("read unpkg");
    assert_eq!(&unpkg_bytes[0..8], &UNPKG_MAGIC);

    // 3. `parse_and_verify_unpkg_integrity` and `noble-pack inspect-unpkg --unpkg ... --json` pass!
    let integrity =
        parse_and_verify_unpkg_integrity(&unpkg_bytes).expect("verify unpkg integrity");
    assert!(!integrity.admitted());
    assert!(!integrity.proof_present());
    assert_eq!(
        integrity.evidence_depth(),
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    );

    let insp = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["inspect-unpkg", "--unpkg"])
        .arg(&unpkg_out)
        .arg("--json")
        .output()
        .expect("run inspect-unpkg");
    assert!(
        insp.status.success(),
        "inspect-unpkg failed: {}",
        String::from_utf8_lossy(&insp.stderr)
    );
    let insp_json: serde_json::Value =
        serde_json::from_slice(&insp.stdout).expect("parse inspect-unpkg json");
    assert_eq!(insp_json["kind"], "unpkg_unverified");
    assert_eq!(insp_json["admitted"], false);
    assert_eq!(insp_json["proof_present"], false);
    assert_eq!(
        insp_json["evidence_depth"],
        UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
    );
    assert_eq!(insp_json["container_integrity_verified"], true);

    // 4. 1-bit tamper in `.unpkg` MUST fail closed with E_UNPKG_CORRUPT!
    let mut tampered = unpkg_bytes.clone();
    let exec_off = usize::try_from(integrity.header().exec_text_off).expect("exec_off");
    tampered[exec_off] ^= 0x01;
    let err = parse_and_verify_unpkg_integrity(&tampered)
        .expect_err("1-bit tamper must be rejected");
    assert_eq!(err.code(), E_UNPKG_CORRUPT);
    let tampered_path = tmp.path.join("tampered.unpkg");
    fs::write(&tampered_path, &tampered).expect("write tampered unpkg");
    let insp_tampered = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
        .args(["inspect-unpkg", "--unpkg"])
        .arg(&tampered_path)
        .arg("--json")
        .output()
        .expect("run inspect-unpkg on tampered");
    assert!(!insp_tampered.status.success());
    assert!(
        String::from_utf8_lossy(&insp_tampered.stderr).contains(E_UNPKG_CORRUPT),
        "expected {E_UNPKG_CORRUPT}, got: {}",
        String::from_utf8_lossy(&insp_tampered.stderr)
    );

    // 5. Rename `.unpkg` -> `forged.npkg`: MUST fail closed with E_UNPKG_NOT_NPKG everywhere!
    let forged_npkg = tmp.path.join("forged.npkg");
    fs::copy(&unpkg_out, &forged_npkg).expect("copy unpkg to forged.npkg");

    assert_eq!(
        parse_and_verify_npkg_integrity(&unpkg_bytes),
        Err(NpkgError::UnpkgNotNpkg)
    );
    let verify_err = verify_npkg_bytes(
        &unpkg_bytes,
        &VerifyOptions {
            witness_bin: None,
            manifest_path: None,
            lms_pubkey_hex: None,
            symbol_receipts_path: None,
            require_replayed: false,
            auth_only: false,
        },
    )
    .expect_err("verify_npkg_bytes must reject .unpkg");
    assert!(verify_err.contains(E_UNPKG_NOT_NPKG));

    for sub in ["inspect", "verify", "inspect-isa"] {
        let res = Command::new(env!("CARGO_BIN_EXE_noble-pack"))
            .arg(sub)
            .arg(&forged_npkg)
            .output()
            .expect("run npkg subcommand on forged.npkg");
        assert!(
            !res.status.success(),
            "noble-pack {sub} MUST reject forged.npkg (.unpkg magic)"
        );
        let err_s = String::from_utf8_lossy(&res.stderr);
        assert!(
            err_s.contains(E_UNPKG_NOT_NPKG),
            "noble-pack {sub} expected {E_UNPKG_NOT_NPKG}, got: {err_s}"
        );
    }

    // 6. Library `.npkg` bytes MUST be rejected by `parse_and_verify_unpkg_integrity`!
    let (v1_bytes, _) = pack_npkg(PackInputs {
        elf_bytes: &elf,
        metadata: sample_metadata(),
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack_npkg library");
    let unpkg_from_v1 = parse_and_verify_unpkg_integrity(&v1_bytes)
        .expect_err("npkg bytes must be rejected by unpkg parser");
    assert_eq!(unpkg_from_v1.code(), E_UNPKG_CORRUPT);

    // Library `pack_unpkg` matches CLI output invariants!
    let lib_unpkg = pack_unpkg(PackInputs {
        elf_bytes: &elf,
        metadata: sample_metadata(),
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("lib pack_unpkg");
    assert_eq!(lib_unpkg.as_bytes(), unpkg_bytes.as_slice());
}
