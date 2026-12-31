#![forbid(unsafe_code)]
//! End-to-end tests for Track 6:
//! 1. Drop-in keyless BLAKE3-pinned multi-ISA `.npkg` v3 FFI pack manifest emission
//!    (`noble-dropin-ffi-pack/v1` across `noble-crypto`, `noble-parse`, `noble-json`, `noble-sql`).
//! 2. Freestanding zero-libc ISO C89 `tools/noble-stage0-check/stage0_cic.c` (`-std=c89 -O2
//!    -fno-stack-protector`, verified `0` undefined libc symbols via `nm -u`) vs Verus-verified
//!    `#![no_std]` Rust `NoStdLeanKernel` 2-way CIC verdict parity (positive + 1-bit tamper +
//!    forged ill-typed CIC proof negative controls).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
#[cfg(unix)]
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_tools::stdlib_ffi_pack::{
    build_and_verify_stage0_c89_verifier, compute_dropin_manifest_content_blake3,
    crosscheck_nld1_delta_with_stage0_c89, crosscheck_npkg_v3_with_stage0_c89,
    emit_dropin_keyless_ffi_manifest, reject_duplicate_json_keys,
    verify_dropin_keyless_ffi_manifest, DropinFfiPackageName, DropinKeylessFfiManifest,
    Stage0NpkgPins, DROPIN_KEYLESS_FFI_SCHEMA_V1, E_FFI_PACK_BLOB_DIGEST_MISMATCH,
    E_FFI_PACK_FORGED_ADMISSION, E_FFI_PACK_STAGE0_POLICY_INVALID, E_FFI_PACK_SYMLINK_FORBIDDEN,
    E_FFI_PACK_UNKNOWN_PACKAGE,
};
use noble_verify_core::binary_delta_export::MAX_DELTA_WIRE_BYTES;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint, DeltaVerifyPolicy,
    KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-stage0-crosscheck-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_stage0_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("tools")
        .join("noble-stage0-check")
}

/// Hardened W^X ELF64 `ET_DYN` with NX `PT_GNU_STACK` matching `nld1_stage0_check.c` and
/// `noble-verify-core` structural checks.
fn build_hardened_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&3u16.to_le_bytes()); // e_phnum = 3

    // PHDR 0: PT_LOAD RO (headers)
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    elf[p0 + 32..p0 + 40].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 1: PT_LOAD RX (.text)
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 2: PT_GNU_STACK RW (mandatory NX)
    let p2 = p1 + 56;
    elf[p2..p2 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes()); // PT_GNU_STACK
    elf[p2 + 4..p2 + 8].copy_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W (non-exec)
    elf[p2 + 48..p2 + 56].copy_from_slice(&16u64.to_le_bytes());

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16) * 16;
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

/// Base checkpoint containing only `NobleBaseAnchor` so delta closures remain 100% self-contained
/// for both `NoStdLeanKernel` AND freestanding `stage0_cic.c`!
fn build_base_checkpoint() -> (BaseEnvCheckpoint, String) {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseAnchor\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint base env");
    (checkpoint, base_ndjson.to_string())
}

/// Expected theorem statement AST: `forall (P : Prop) (_ : P), P`.
fn prop_id_statement_ast() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::ForallE {
        ty: Box::new(OptionBNoStdExprAst::Sort(0)),
        body: Box::new(OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::BVar(0)),
            body: Box::new(OptionBNoStdExprAst::BVar(1)),
        }),
    }
}

/// Build a 100% self-contained valid (or deliberately ill-typed!) CIC `NLD1` delta anchored to
/// `checkpoint.closure_blake3()` for `root_name`.
fn build_self_contained_nld1(
    checkpoint: &BaseEnvCheckpoint,
    base_ndjson: &str,
    root_name: &str,
    forged_ill_typed: bool,
) -> Vec<u8> {
    let base_decl_names = BTreeSet::from(["NobleBaseAnchor".to_string()]);
    let mut full = String::from(base_ndjson);
    let mut prev_id: u32 = 0;
    for (step, seg) in root_name.split('.').enumerate() {
        let next_id = 10u32 + (step as u32);
        full.push_str(&format!(
            "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
        ));
        prev_id = next_id;
    }
    // Self-contained proof term: `lam (P : Prop) (h : P) => h` (ie=6) has type `ie=4`.
    // Forged ill-typed control: claims `ie=0` (`Prop : Sort 1`) proves `forall (P : Prop), P -> P`!
    let value_ie = if forged_ill_typed { 0 } else { 6 };
    full.push_str(&format!(
        "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":{value_ie}}}}}\n"
    ));
    encode_delta_from_text_export(&full, &base_decl_names, checkpoint.closure_blake3())
        .expect("encode self-contained NLD1")
}

struct FatMultiIsaFixture {
    npkg_bytes: Vec<u8>,
    x86_nld1: Vec<u8>,
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
}

fn build_fat_multi_isa_npkg_v3(
    checkpoint: &BaseEnvCheckpoint,
    base_ndjson: &str,
    pkg_tag: &str,
) -> FatMultiIsaFixture {
    let x86_code: [u8; 4] = [0x31, 0xc0, 0x90, 0xc3]; // xor eax, eax; nop; ret
    let a64_code: [u8; 8] = [0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]; // mov x0, #0; ret
    let rv64_code: [u8; 8] = [0x13, 0x05, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00]; // li a0, 0; ret
    let wasm_code: [u8; 8] = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]; // \0asm v1

    // 16-byte aligned spans inside exec_text (satisfies riscv64 4-byte alignment too)
    let mut exec_text = vec![0u8; 64];
    exec_text[0..4].copy_from_slice(&x86_code);
    exec_text[16..24].copy_from_slice(&a64_code);
    exec_text[32..40].copy_from_slice(&rv64_code);
    exec_text[48..56].copy_from_slice(&wasm_code);

    let x86_elf = build_hardened_elf64(62, &x86_code);
    let a64_elf = build_hardened_elf64(183, &a64_code);
    let rv64_elf = build_hardened_elf64(243, &rv64_code);
    let payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
        (NpkgCoreIsaProfile::Riscv64, &rv64_elf),
        (NpkgCoreIsaProfile::Wasm32, &wasm_code),
    ]);

    let x86_root = format!("Noble.Dropin.{pkg_tag}.X86");
    let a64_root = format!("Noble.Dropin.{pkg_tag}.A64");
    let rv64_root = format!("Noble.Dropin.{pkg_tag}.Rv64");
    let wasm_root = format!("Noble.Dropin.{pkg_tag}.Wasm");

    let x86_nld1 = build_self_contained_nld1(checkpoint, base_ndjson, &x86_root, false);
    let a64_nld1 = build_self_contained_nld1(checkpoint, base_ndjson, &a64_root, false);
    let rv64_nld1 = build_self_contained_nld1(checkpoint, base_ndjson, &rv64_root, false);
    let wasm_nld1 = build_self_contained_nld1(checkpoint, base_ndjson, &wasm_root, false);

    let spec_id = *blake3::hash(format!("spec:{pkg_tag}").as_bytes()).as_bytes();
    let contract_id = *blake3::hash(format!("contract:{pkg_tag}").as_bytes()).as_bytes();
    let abi_id = *blake3::hash(format!("abi:{pkg_tag}").as_bytes()).as_bytes();

    let symbols = [
        NpkgV3BuildSymbol {
            name: "noble_dropin_entry",
            exec_offset: 0,
            size_bytes: x86_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id,
            target_root: &x86_root,
            nld1_bytes: &x86_nld1,
        },
        NpkgV3BuildSymbol {
            name: "noble_dropin_entry",
            exec_offset: 16,
            size_bytes: a64_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id,
            target_root: &a64_root,
            nld1_bytes: &a64_nld1,
        },
        NpkgV3BuildSymbol {
            name: "noble_dropin_entry",
            exec_offset: 32,
            size_bytes: rv64_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Riscv64,
            spec_id,
            target_root: &rv64_root,
            nld1_bytes: &rv64_nld1,
        },
        NpkgV3BuildSymbol {
            name: "noble_dropin_entry",
            exec_offset: 48,
            size_bytes: wasm_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Wasm32,
            spec_id,
            target_root: &wasm_root,
            nld1_bytes: &wasm_nld1,
        },
    ];

    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: pkg_tag.as_bytes(),
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &symbols,
    })
    .expect("build fat multi-ISA .npkg v3");

    let stmt = prop_id_statement_ast();
    let mut expected_statements = BTreeMap::new();
    for profile in [
        NpkgCoreIsaProfile::X86_64Baseline,
        NpkgCoreIsaProfile::Aarch64Neon,
        NpkgCoreIsaProfile::Riscv64,
        NpkgCoreIsaProfile::Wasm32,
    ] {
        expected_statements.insert(
            (
                profile.as_str().to_string(),
                "noble_dropin_entry".to_string(),
            ),
            stmt.clone(),
        );
    }

    FatMultiIsaFixture {
        npkg_bytes,
        x86_nld1,
        expected_statements,
    }
}

#[test]
fn test1_dropin_keyless_multi_isa_ffi_manifests_all_four_packages() {
    let (checkpoint, base_ndjson) = build_base_checkpoint();

    for pkg in DropinFfiPackageName::ALL {
        let slug = pkg.as_str();
        let tag = slug.replace('-', "_");
        let fixture = build_fat_multi_isa_npkg_v3(&checkpoint, &base_ndjson, &tag);
        let npkg_name = format!("{slug}.npkg");
        let spec_manifest = format!("{slug}.pinned-spec.json");
        let policy_json = format!("{slug}.admission-policy.json");

        let manifest = emit_dropin_keyless_ffi_manifest(
            pkg,
            &fixture.npkg_bytes,
            &npkg_name,
            &spec_manifest,
            &policy_json,
        )
        .expect("emit dropin keyless FFI manifest");

        assert_eq!(manifest.schema, DROPIN_KEYLESS_FFI_SCHEMA_V1);
        assert_eq!(manifest.package_name, slug);
        assert_eq!(manifest.is_fat_multi_isa, true);
        assert_eq!(manifest.stage0_c89_crosscheck_supported, true);
        assert_eq!(manifest.execution_admitted, false);
        assert_eq!(manifest.isa_slices.len(), 4);
        assert_eq!(manifest.symbols.len(), 4);

        let isas: Vec<&str> = manifest.isa_slices.iter().map(|s| s.isa.as_str()).collect();
        assert_eq!(isas, vec!["x86_64", "aarch64", "riscv64", "wasm32"]);
        for sl in &manifest.isa_slices {
            assert!(sl.offset > 0, "slice offset must be > 0");
            assert!(sl.byte_len > 0, "slice byte_len must be > 0");
            assert_eq!(sl.artifact_blake3.len(), 64);
            assert_eq!(sl.symbol_count, 1);
        }
        assert!(manifest
            .consumer_verify_command
            .contains("noble-witness-check verify-npkg --release"));
        assert!(manifest
            .consumer_verify_command
            .contains("--pinned-spec-manifest"));
        assert!(manifest
            .consumer_verify_command
            .contains("--admission-policy-json"));

        // Strict JSON roundtrip + duplicate-key check + fail-closed manifest verification
        let encoded = serde_json::to_string_pretty(&manifest).expect("serialize manifest");
        reject_duplicate_json_keys(&encoded, "E_JSON", "E_DUP").expect("no duplicate keys");
        let decoded: DropinKeylessFfiManifest =
            serde_json::from_str(&encoded).expect("deserialize manifest");
        assert_eq!(decoded, manifest);
        verify_dropin_keyless_ffi_manifest(&decoded, &fixture.npkg_bytes)
            .expect("manifest verifies against .npkg v3");

        // Negative control A: forged execution_admitted = true (even with recomputed digest!)
        let mut forged = manifest.clone();
        forged.execution_admitted = true;
        forged.manifest_content_blake3 = compute_dropin_manifest_content_blake3(&forged);
        let err = verify_dropin_keyless_ffi_manifest(&forged, &fixture.npkg_bytes)
            .expect_err("forged execution_admitted=true must fail closed");
        assert_eq!(err.code, E_FFI_PACK_FORGED_ADMISSION);

        // Negative control B: 1-bit tamper in .npkg v3 bytes
        let mut tampered_npkg = fixture.npkg_bytes.clone();
        let mid = tampered_npkg.len() / 2;
        tampered_npkg[mid] ^= 0x01;
        let err = verify_dropin_keyless_ffi_manifest(&manifest, &tampered_npkg)
            .expect_err("tampered .npkg v3 must fail manifest check");
        assert_eq!(err.code, E_FFI_PACK_BLOB_DIGEST_MISMATCH);
    }

    // Negative control C: unknown package name rejected fail-closed
    let unk = DropinFfiPackageName::parse_name("noble-evil-unknown")
        .expect_err("unknown package must fail closed");
    assert_eq!(unk.code, E_FFI_PACK_UNKNOWN_PACKAGE);
}

#[test]
fn test2_stage0_c89_freestanding_zero_libc_and_nostd_rust_parity() {
    let tmp = TempDirGuard::create("parity");
    let stage0_dir = repo_stage0_dir();
    let toolchain = build_and_verify_stage0_c89_verifier(&stage0_dir, tmp.path())
        .expect("build freestanding zero-libc stage0_cic.c + standalone C89 verifier");
    assert!(
        toolchain.freestanding_zero_libc_verified(),
        "freestanding stage0_cic.o must have 0 undefined libc symbols"
    );
    assert!(!toolchain.compiler().is_empty());
    assert!(toolchain.freestanding_obj_path().is_file());
    assert!(toolchain.verifier_bin_path().is_file());
    #[cfg(unix)]
    {
        let mode = fs::symlink_metadata(tmp.path())
            .expect("stat work_dir")
            .permissions()
            .mode();
        assert_eq!(
            mode & 0o077,
            0,
            "stage0 work_dir must be hardened to 0o700, got mode 0o{:o}",
            mode & 0o777
        );
    }

    let (checkpoint, base_ndjson) = build_base_checkpoint();
    let fixture = build_fat_multi_isa_npkg_v3(&checkpoint, &base_ndjson, "CryptoParity");
    let pins = Stage0NpkgPins::from_npkg_v3_bytes(&fixture.npkg_bytes)
        .expect("derive canonical Stage0NpkgPins");
    let limits = KernelCheckLimits::default_nostd();

    // 1. POSITIVE: Fat multi-ISA .npkg v3 (x86_64 + aarch64 + riscv64 + wasm32) with 4 embedded
    //    NLD1 proofs -> BOTH Verus-Rust NoStdLeanKernel AND freestanding C89 stage0_cic.c ACCEPT!
    let pos_report = crosscheck_npkg_v3_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.npkg_bytes,
        &checkpoint,
        &pins,
        &fixture.expected_statements,
        limits,
    )
    .expect("run positive .npkg v3 cross-check");
    assert!(
        pos_report.verdict_parity() && pos_report.rust_accepted() && pos_report.c89_accepted(),
        "positive .npkg v3 parity failed: {pos_report:?}"
    );
    assert_eq!(pos_report.symbols_checked(), 4);
    assert!(pos_report.freestanding_zero_libc_verified());
    assert!(!pos_report.execution_admitted());
    assert!(!pos_report.rust_detail().is_empty());
    assert!(!pos_report.c89_detail().is_empty());

    // 1b. NEGATIVE (H5 pin parity): Wrong --pin-spec / --pin-exec / --pin-artifact -> BOTH REJECT!
    let mut bad_spec_pins = pins.clone();
    bad_spec_pins.spec_id[0] ^= 0x01;
    let bad_spec_rep = crosscheck_npkg_v3_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.npkg_bytes,
        &checkpoint,
        &bad_spec_pins,
        &fixture.expected_statements,
        limits,
    )
    .expect("run bad spec pin cross-check");
    assert!(
        bad_spec_rep.verdict_parity()
            && !bad_spec_rep.rust_accepted()
            && !bad_spec_rep.c89_accepted(),
        "mismatched --pin-spec must be rejected by BOTH kernels: {bad_spec_rep:?}"
    );

    let mut bad_exec_pins = pins.clone();
    bad_exec_pins.exec_text_blake3[0] ^= 0x01;
    let bad_exec_rep = crosscheck_npkg_v3_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.npkg_bytes,
        &checkpoint,
        &bad_exec_pins,
        &fixture.expected_statements,
        limits,
    )
    .expect("run bad exec pin cross-check");
    assert!(
        bad_exec_rep.verdict_parity()
            && !bad_exec_rep.rust_accepted()
            && !bad_exec_rep.c89_accepted(),
        "mismatched --pin-exec must be rejected by BOTH kernels: {bad_exec_rep:?}"
    );

    let mut bad_art_pins = pins.clone();
    bad_art_pins.artifact_blake3[0] ^= 0x01;
    let bad_art_rep = crosscheck_npkg_v3_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.npkg_bytes,
        &checkpoint,
        &bad_art_pins,
        &fixture.expected_statements,
        limits,
    )
    .expect("run bad artifact pin cross-check");
    assert!(
        bad_art_rep.verdict_parity()
            && !bad_art_rep.rust_accepted()
            && !bad_art_rep.c89_accepted(),
        "mismatched --pin-artifact must be rejected by BOTH kernels: {bad_art_rep:?}"
    );

    // 1c. NEGATIVE (H5 fail-closed policy): Empty or missing expected_statements MUST FAIL CLOSED!
    let empty_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let empty_rep = crosscheck_npkg_v3_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.npkg_bytes,
        &checkpoint,
        &pins,
        &empty_stmts,
        limits,
    )
    .expect("run empty expected_statements cross-check");
    assert!(
        !empty_rep.rust_accepted(),
        "empty expected_statements MUST fail closed in Rust helper: {empty_rep:?}"
    );
    assert!(
        empty_rep.rust_detail().contains(E_FFI_PACK_STAGE0_POLICY_INVALID),
        "expected {E_FFI_PACK_STAGE0_POLICY_INVALID}, got: {}",
        empty_rep.rust_detail()
    );

    let mut partial_stmts = fixture.expected_statements.clone();
    let removed = partial_stmts.remove(&(
        NpkgCoreIsaProfile::Wasm32.as_str().to_string(),
        "noble_dropin_entry".to_string(),
    ));
    assert!(removed.is_some());
    let partial_rep = crosscheck_npkg_v3_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.npkg_bytes,
        &checkpoint,
        &pins,
        &partial_stmts,
        limits,
    )
    .expect("run missing-symbol expected_statements cross-check");
    assert!(
        !partial_rep.rust_accepted(),
        "missing expected_statement for any symbol MUST fail closed instead of defaulting to None"
    );
    assert!(partial_rep
        .rust_detail()
        .contains(E_FFI_PACK_STAGE0_POLICY_INVALID));

    // 2. NEGATIVE 1: 1-bit tamper in embedded NLD1 proof table inside .npkg v3 -> BOTH REJECT!
    let mut tampered_npkg = fixture.npkg_bytes.clone();
    let tamper_pos = tampered_npkg.len() - 4;
    tampered_npkg[tamper_pos] ^= 0x01;
    let neg_npkg = crosscheck_npkg_v3_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &tampered_npkg,
        &checkpoint,
        &pins,
        &fixture.expected_statements,
        limits,
    )
    .expect("run tampered .npkg v3 cross-check");
    assert!(
        neg_npkg.verdict_parity() && !neg_npkg.rust_accepted() && !neg_npkg.c89_accepted(),
        "1-bit tampered .npkg v3 must be rejected by BOTH kernels: {neg_npkg:?}"
    );
    assert!(!neg_npkg.execution_admitted());

    // 3. POSITIVE standalone NLD1 + NEGATIVE 2 (1-bit tamper in standalone NLD1) -> BOTH PARITY!
    let policy = DeltaVerifyPolicy {
        target_root: Some("Noble.Dropin.CryptoParity.X86".to_string()),
        expected_statement: Some(prop_id_statement_ast()),
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    let pos_nld1 = crosscheck_nld1_delta_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.x86_nld1,
        &checkpoint,
        &policy,
    )
    .expect("run positive NLD1 cross-check");
    assert!(
        pos_nld1.verdict_parity() && pos_nld1.rust_accepted() && pos_nld1.c89_accepted(),
        "positive standalone NLD1 parity failed: {pos_nld1:?}"
    );

    // 3b. NEGATIVE (H5): Missing expected_statement on NLD1 delta MUST fail closed!
    let missing_stmt_policy = DeltaVerifyPolicy {
        target_root: Some("Noble.Dropin.CryptoParity.X86".to_string()),
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    let missing_stmt_rep = crosscheck_nld1_delta_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &fixture.x86_nld1,
        &checkpoint,
        &missing_stmt_policy,
    )
    .expect("run missing-statement NLD1 cross-check");
    assert!(
        !missing_stmt_rep.rust_accepted(),
        "missing expected_statement on standalone NLD1 MUST fail closed"
    );
    assert!(missing_stmt_rep
        .rust_detail()
        .contains(E_FFI_PACK_STAGE0_POLICY_INVALID));

    let mut tampered_nld1 = fixture.x86_nld1.clone();
    let nld1_flip_idx = tampered_nld1.len() - 1;
    tampered_nld1[nld1_flip_idx] ^= 0x01;
    let neg_nld1 = crosscheck_nld1_delta_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &tampered_nld1,
        &checkpoint,
        &policy,
    )
    .expect("run 1-bit tampered NLD1 cross-check");
    assert!(
        neg_nld1.verdict_parity() && !neg_nld1.rust_accepted() && !neg_nld1.c89_accepted(),
        "1-bit tampered NLD1 must be rejected by BOTH kernels: {neg_nld1:?}"
    );

    // 4. NEGATIVE 3: Forged ILL-TYPED CIC proof with VALID resealed NLD1 BLAKE3 header!
    //    Proves BOTH Verus-Rust NoStdLeanKernel AND freestanding C89 stage0_cic.c execute real
    //    Dependent Type Theory (CIC) typechecking rather than wire-digest checks alone.
    let forged_nld1 = build_self_contained_nld1(
        &checkpoint,
        &base_ndjson,
        "Noble.Dropin.CryptoParity.Forged",
        true,
    );
    let forged_policy = DeltaVerifyPolicy {
        target_root: Some("Noble.Dropin.CryptoParity.Forged".to_string()),
        expected_statement: Some(prop_id_statement_ast()),
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    let neg_forged = crosscheck_nld1_delta_with_stage0_c89(
        &toolchain,
        tmp.path(),
        &forged_nld1,
        &checkpoint,
        &forged_policy,
    )
    .expect("run forged ill-typed CIC cross-check");
    assert!(
        neg_forged.verdict_parity() && !neg_forged.rust_accepted() && !neg_forged.c89_accepted(),
        "forged ill-typed CIC proof must be rejected by BOTH kernels: {neg_forged:?}"
    );
    assert!(!neg_forged.execution_admitted());

    // 5. NEGATIVE 4 (M5): Symlink work_dir MUST be rejected fail-closed before any write!
    #[cfg(unix)]
    {
        let real_target = TempDirGuard::create("symlink_target");
        let symlink_parent = TempDirGuard::create("symlink_parent");
        let symlink_work = symlink_parent.path().join("link_work");
        symlink(real_target.path(), &symlink_work).expect("create symlink work_dir");

        let build_err = build_and_verify_stage0_c89_verifier(&stage0_dir, &symlink_work)
            .expect_err("symlink work_dir must fail build_and_verify_stage0_c89_verifier");
        assert_eq!(build_err.code, E_FFI_PACK_SYMLINK_FORBIDDEN);

        let npkg_err = crosscheck_npkg_v3_with_stage0_c89(
            &toolchain,
            &symlink_work,
            &fixture.npkg_bytes,
            &checkpoint,
            &pins,
            &fixture.expected_statements,
            limits,
        )
        .expect_err("symlink work_dir must fail crosscheck_npkg_v3_with_stage0_c89");
        assert_eq!(npkg_err.code, E_FFI_PACK_SYMLINK_FORBIDDEN);

        let nld1_err = crosscheck_nld1_delta_with_stage0_c89(
            &toolchain,
            &symlink_work,
            &fixture.x86_nld1,
            &checkpoint,
            &policy,
        )
        .expect_err("symlink work_dir must fail crosscheck_nld1_delta_with_stage0_c89");
        assert_eq!(nld1_err.code, E_FFI_PACK_SYMLINK_FORBIDDEN);
    }
}
