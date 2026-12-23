#![forbid(unsafe_code)]
#![cfg(feature = "std")]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::{AbiId, Blake3Hex32, ContractId, SpecId};
use noble_store_core::fleet_ca_store::{
    FleetNpkgV3CaStore, FleetNpkgV3Pin, E_FLEET_CASTORE_ROOT_MISMATCH,
    E_FLEET_CONTRACT_OR_ABI_MISMATCH, E_FLEET_DEV_KEY_FORBIDDEN, E_FLEET_IMPL_CERT_MISMATCH,
    E_FLEET_INVALID_LMS_PUBKEY, E_FLEET_MISSING_REQUIRED_ISA, E_FLEET_SINGLE_ISA_FORBIDDEN,
    E_UNPKG_NOT_NPKG, FLEET_BUNDLE_CRYPTO_TCB, FLEET_BUNDLE_DECISION_ANTILOCKOUT_TCB,
    FLEET_BUNDLE_GATEKEEPER_COMPOSITOR_TCB, FLEET_BUNDLE_STORAGE_SQLITE_TCB,
    FLEET_MANTLE_CASTORE_URI_PREFIX, FLEET_REQUIRED_ISA_AARCH64, FLEET_REQUIRED_ISA_X86_64,
    UNPKG_MAGIC_V1,
};
use noble_store_core::mantle_adapter::MantleStoreConfig;
use noble_store_core::mantle_compat::{
    MantleStoreBackend, MANTLE_CASTORE_ROOT_PREFIX, MANTLE_TRUST_FILE_NAME,
};
use noble_store_core::proof_commit_store::ProofCommitStore;
use noble_store_core::storage_port::StoreError;
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_HEADER_HASH_COVERED, NPKG_MAGIC,
    NPKG_MAGIC_V2, NPKG_VERSION, NPKG_VERSION_V2,
};
use noble_verify_core::npkg_v3_core::{
    compute_v3_ext_header_blake3,
    verify_npkg_v3_and_admit,
    verify_npkg_v3_and_replay_nld1,
    verify_npkg_v3_structural_bytes,
    NpkgV3Auth,
    E_NPKG_V3_BINDING_REQUIRED,
    NpkgV3AdmissionPolicy,
    NpkgV3ReplayPolicy,
    DEV_CI_LMS_PUBKEY_BLAKE3,
    E_NPKG_LEGACY_UNREPLAYED_RETIRED,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    E_NPKG_V3_SPEC_ID_MISMATCH,
    E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_ext::{
    KernelReplayReceipt, OfflineKernelName, PackageLmsAuthDigest, PinnedKernelBinaries,
    ProofCommitBuildInputs, ProofCommitDerivationV1, TripleKernelBundle, UntrustedAutomationKind,
    UntrustedAutomationProvenance, E_PROOF_COMMIT_SORRY_FORBIDDEN,
};

static FLEET_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

const TRUSTED_ED25519_KEY_B64: &str = "ERERERERERERERERERERERERERERERERERERERERERE=";
const ELF_MAGIC: [u8; 4] = *b"\x7fELF";
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;
const ELF64_EHDR_SIZE: u16 = 64;
const ELF64_PHENTSIZE: u16 = 56;
const NPKG_FLAG_HAS_PROOF_TABLE: u32 = 1 << 7;

fn prod_lms_pubkey_blake3() -> [u8; 32] {
    let digest = *blake3::hash(b"onix-fleet-airgapped-hss-h10xh10-prod-root-v1").as_bytes();
    assert_ne!(digest, DEV_CI_LMS_PUBKEY_BLAKE3);
    digest
}

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = FLEET_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-fleet-ca-store-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn provision_casita_trust_file(state_dir: &Path, signer_name: &str, key_b64: &str) {
    fs::create_dir_all(state_dir).expect("create state dir");
    let content = format!(
        "# Trusted Mantle Casita custody keys\n\
         {signer_name}:{key_b64}\n"
    );
    fs::write(state_dir.join(MANTLE_TRUST_FILE_NAME), content).expect("write trust policy");
}

fn open_fleet_ca_store(label: &str, backend: MantleStoreBackend) -> (PathBuf, FleetNpkgV3CaStore) {
    let dir = fresh_temp_dir(label);
    if backend == MantleStoreBackend::Casita {
        provision_casita_trust_file(&dir, "onix-fleet-tcb-signer-1", TRUSTED_ED25519_KEY_B64);
    }
    let store = FleetNpkgV3CaStore::open(MantleStoreConfig {
        state_dir: dir.clone(),
        backend,
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "onix-fleet-tcb-ca-trust-v1".to_string(),
        owner_scope: "onix-fleet-security-tcb".to_string(),
    })
    .expect("open FleetNpkgV3CaStore");
    (dir, store)
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

fn make_mock_elf64(e_machine: u16, code: &[u8], tag: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(&ELF_MAGIC);
    buf[4] = ELFCLASS64;
    buf[5] = ELFDATA2LSB;
    buf[6] = EV_CURRENT;
    buf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&ELF64_EHDR_SIZE.to_le_bytes());
    buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    // PT_LOAD #0: PF_R [0..text_off)
    let p0 = usize::from(ELF64_EHDR_SIZE);
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    buf[p0 + 32..p0 + 40].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let tag_len = tag.len().min(text_off - 256);
    buf[256..256 + tag_len].copy_from_slice(&tag[..tag_len]);

    // PT_LOAD #1: PF_R | PF_X [text_off..text_off + code.len())
    let p1 = p0 + usize::from(ELF64_PHENTSIZE);
    let clen = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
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

fn build_prop_base_and_nld1_deltas(
    theorem_roots: &[String],
) -> (BaseEnvCheckpoint, Vec<(String, Vec<u8>)>) {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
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
    let base_decl_names: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();

    let mut deltas = Vec::with_capacity(theorem_roots.len());
    for root in theorem_roots {
        let mut full = String::from(base_ndjson);
        let mut prev_id: u32 = 0;
        for (step, seg) in root.split('.').enumerate() {
            let next_id = 10u32 + (step as u32);
            full.push_str(&format!(
                "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
            ));
            prev_id = next_id;
        }
        full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
        full.push_str(&format!(
            "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
        ));
        let nld1 =
            encode_delta_from_text_export(&full, &base_decl_names, checkpoint.closure_blake3())
                .expect("encode NLD1 delta");
        deltas.push((root.clone(), nld1));
    }
    (checkpoint, deltas)
}

fn expected_prop_ast() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::ForallE {
        ty: Box::new(OptionBNoStdExprAst::Sort(0)),
        body: Box::new(OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::BVar(0)),
            body: Box::new(OptionBNoStdExprAst::BVar(1)),
        }),
    }
}

struct FatFleetBundleFixture {
    bundle_name: &'static str,
    npkg_bytes: Vec<u8>,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    checkpoint: BaseEnvCheckpoint,
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    sample_nld1: Vec<u8>,
}

fn build_fat_fleet_v3_bundle(bundle_name: &'static str, symbols: &[&str]) -> FatFleetBundleFixture {
    let mut root_names = Vec::with_capacity(symbols.len() * 2);
    for sym in symbols {
        root_names.push(format!("FleetSpec.{sym}_x86_64"));
        root_names.push(format!("FleetSpec.{sym}_aarch64"));
    }
    let (checkpoint, deltas) = build_prop_base_and_nld1_deltas(&root_names);

    // Layout: all x86_64 symbols (each 8 bytes: NOPs + RET), followed directly by all aarch64
    // symbols (each 8 bytes: 4-byte aligned NOP + RET). Zero unverified gap bytes!
    let mut exec_text = Vec::new();
    let mut x86_offsets = Vec::with_capacity(symbols.len());
    for (idx, _sym) in symbols.iter().enumerate() {
        let off = exec_text.len() as u32;
        x86_offsets.push(off);
        // `mov eax, imm32; nop; nop; ret` (8 bytes)
        let imm = (idx as u32).wrapping_add(1).to_le_bytes();
        exec_text.extend_from_slice(&[0xb8, imm[0], imm[1], imm[2], imm[3], 0x90, 0x90, 0xc3]);
    }
    let x86_end = exec_text.len();
    let mut arm_offsets = Vec::with_capacity(symbols.len());
    for _sym in symbols {
        let off = exec_text.len() as u32;
        assert_eq!(off % 4, 0);
        arm_offsets.push(off);
        // AArch64 `nop; ret` (8 bytes, 4-byte aligned)
        exec_text.extend_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
    }

    let x86_elf = make_mock_elf64(
        EM_X86_64,
        &exec_text[..x86_end],
        format!("{bundle_name}:x86_64-slice").as_bytes(),
    );
    let arm_elf = make_mock_elf64(
        EM_AARCH64,
        &exec_text[x86_end..],
        format!("{bundle_name}:aarch64-slice").as_bytes(),
    );
    let payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &arm_elf),
    ]);

    let spec_id = *blake3::hash(format!("fleet-spec:{bundle_name}").as_bytes()).as_bytes();
    let contract_id = *blake3::hash(format!("fleet-contract:{bundle_name}").as_bytes()).as_bytes();
    let abi_id = *blake3::hash(format!("fleet-abi:{bundle_name}").as_bytes()).as_bytes();
    let meta = format!(
        "{{\"schema\":\"npkg-v3-fleet-tcb/v1\",\"bundle\":\"{bundle_name}\",\"isas\":[\"x86_64\",\"aarch64\"]}}"
    );

    let mut build_syms = Vec::with_capacity(symbols.len() * 2);
    let mut expected_statements = BTreeMap::new();
    let prop_ast = expected_prop_ast();

    for (idx, &sym) in symbols.iter().enumerate() {
        let x86_delta = &deltas[idx * 2];
        let arm_delta = &deltas[idx * 2 + 1];
        let sym_spec = *blake3::hash(format!("{bundle_name}:{sym}").as_bytes()).as_bytes();

        build_syms.push(NpkgV3BuildSymbol {
            name: sym,
            exec_offset: x86_offsets[idx],
            size_bytes: 8,
            stack_bound_bytes: 128,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: sym_spec,
            target_root: x86_delta.0.as_str(),
            nld1_bytes: x86_delta.1.as_slice(),
        });
        expected_statements.insert(
            (
                NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
                sym.to_string(),
            ),
            prop_ast.clone(),
        );

        build_syms.push(NpkgV3BuildSymbol {
            name: sym,
            exec_offset: arm_offsets[idx],
            size_bytes: 8,
            stack_bound_bytes: 128,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: sym_spec,
            target_root: arm_delta.0.as_str(),
            nld1_bytes: arm_delta.1.as_slice(),
        });
        expected_statements.insert(
            (
                NpkgCoreIsaProfile::Aarch64Neon.as_str().to_string(),
                sym.to_string(),
            ),
            prop_ast.clone(),
        );
    }

    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta.as_bytes(),
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .expect("build fat x86_64+aarch64 .npkg v3");

    let sample_nld1 = deltas[0].1.clone();

    FatFleetBundleFixture {
        bundle_name,
        npkg_bytes,
        spec_id,
        contract_id,
        abi_id,
        checkpoint,
        expected_statements,
        sample_nld1,
    }
}

fn build_all_four_fleet_tcb_bundles() -> Vec<FatFleetBundleFixture> {
    vec![
        build_fat_fleet_v3_bundle(
            FLEET_BUNDLE_CRYPTO_TCB,
            &[
                "ml_dsa87_verify_gate",
                "mlkem1024_ct_select",
                "mlkem1024_ntt_fast",
                "lms_verify",
                "lms_ct_root_eq",
                "chacha20_poly1305_aead",
                "rfc8439_ct_verify",
                "blake3_streaming_tree",
            ],
        ),
        build_fat_fleet_v3_bundle(
            FLEET_BUNDLE_GATEKEEPER_COMPOSITOR_TCB,
            &[
                "agent_eval_admit",
                "mcp_egress_filter",
                "mcp_json_egress_gatekeeper",
                "os_gpu_compositor_auth",
                "os_cap_arena",
            ],
        ),
        build_fat_fleet_v3_bundle(
            FLEET_BUNDLE_STORAGE_SQLITE_TCB,
            &[
                "os_bao_stream",
                "os_merkle_cafs",
                "os_blake3_auth",
                "sql_vdbe_root_exec",
            ],
        ),
        build_fat_fleet_v3_bundle(
            FLEET_BUNDLE_DECISION_ANTILOCKOUT_TCB,
            &[
                "molten_capability_authority_admit",
                "onixos_generation_seal_check",
                "onix_mesh_lease_drop_guard",
            ],
        ),
    ]
}

fn build_single_isa_npkg_v3() -> Vec<u8> {
    let (_checkpoint, deltas) =
        build_prop_base_and_nld1_deltas(&["FleetSpec.single_x86_only".to_string()]);
    let exec_text = [0x90u8, 0x90, 0x90, 0xc3];
    let x86_elf = make_mock_elf64(EM_X86_64, &exec_text, b"single-isa-x86");
    let sym = NpkgV3BuildSymbol {
        name: "single_only_fn",
        exec_offset: 0,
        size_bytes: 4,
        stack_bound_bytes: 32,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *blake3::hash(b"single-isa-sym").as_bytes(),
        target_root: deltas[0].0.as_str(),
        nld1_bytes: deltas[0].1.as_slice(),
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"single-spec").as_bytes(),
        contract_id: *blake3::hash(b"single-contract").as_bytes(),
        abi_id: *blake3::hash(b"single-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"single-isa/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("valid single-ISA .npkg v3")
}

fn build_fat_x86_only_npkg_v3() -> Vec<u8> {
    let (_checkpoint, deltas) =
        build_prop_base_and_nld1_deltas(&["FleetSpec.fat_missing_arm".to_string()]);
    let exec_text = [0x90u8, 0x90, 0x90, 0xc3];
    let x86_elf = make_mock_elf64(EM_X86_64, &exec_text, b"fat-x86-only");
    let payload = build_nfat_payload(&[(NpkgCoreIsaProfile::X86_64Baseline, &x86_elf)]);
    let sym = NpkgV3BuildSymbol {
        name: "fat_missing_arm_fn",
        exec_offset: 0,
        size_bytes: 4,
        stack_bound_bytes: 32,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *blake3::hash(b"fat-missing-arm-sym").as_bytes(),
        target_root: deltas[0].0.as_str(),
        nld1_bytes: deltas[0].1.as_slice(),
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"fat-x86-spec").as_bytes(),
        contract_id: *blake3::hash(b"fat-x86-contract").as_bytes(),
        abi_id: *blake3::hash(b"fat-x86-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"fat-x86-only/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("fat x86-only .npkg v3")
}

fn strip_proof_table_from_v3(valid_v3: &[u8]) -> Vec<u8> {
    // Strip the proof table flag and zero proof_table_off/len/count while recomputing
    // ext_hdr_blake3 and header_blake3 so the container specifically trips
    // `E_NPKG_V3_MISSING_EMBEDDED_NLD1` rather than header-hash mismatch.
    let proof_off = u64::from_le_bytes(valid_v3[512..520].try_into().expect("u64")) as usize;
    let mut stripped = valid_v3[..proof_off].to_vec();
    let total_len = stripped.len() as u64;
    let old_flags = u32::from_le_bytes(stripped[12..16].try_into().expect("flags"));
    let new_flags = old_flags & !NPKG_FLAG_HAS_PROOF_TABLE;
    stripped[12..16].copy_from_slice(&new_flags.to_le_bytes());
    stripped[240..248].copy_from_slice(&total_len.to_le_bytes());

    let mut ext_hdr = [0u8; 64];
    ext_hdr.copy_from_slice(&stripped[512..576]);
    ext_hdr[0..8].copy_from_slice(&0u64.to_le_bytes()); // proof_table_off = 0
    ext_hdr[8..16].copy_from_slice(&0u64.to_le_bytes()); // proof_table_len = 0
    ext_hdr[16..20].copy_from_slice(&0u32.to_le_bytes()); // proof_table_count = 0
    let empty_b3 = *blake3::hash(&[]).as_bytes();
    ext_hdr[32..64].copy_from_slice(&empty_b3);
    stripped[512..576].copy_from_slice(&ext_hdr);

    let ext_hdr_b3 = compute_v3_ext_header_blake3(&ext_hdr);
    stripped[448..480].copy_from_slice(&ext_hdr_b3);
    let hdr_b3 = *blake3::hash(&stripped[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    stripped[480..512].copy_from_slice(&hdr_b3);
    stripped
}

fn count_castore_envelopes(castore_dir: &Path) -> usize {
    fs::read_dir(castore_dir)
        .expect("read castore dir")
        .filter_map(Result::ok)
        .filter(|entry| {
            entry
                .file_name()
                .to_str()
                .is_some_and(|name| !name.starts_with(".tmp."))
        })
        .count()
}

fn flip_one_byte_on_disk(path: &Path) {
    let mut bytes = fs::read(path).expect("read file to tamper");
    assert!(!bytes.is_empty(), "target file must be non-empty");
    let mid = bytes.len() / 2;
    bytes[mid] ^= 0x01;
    fs::write(path, &bytes).expect("write tampered file");
}

fn hex64(byte: u8) -> String {
    let mut s = String::with_capacity(64);
    for _ in 0..32 {
        s.push_str(&format!("{byte:02x}"));
    }
    s
}

fn test_pinned_kernels() -> PinnedKernelBinaries {
    PinnedKernelBinaries {
        nanoda_bin_blake3: hex64(0x61),
        con_ron_blake3: hex64(0x62),
        leanchecker_paranoid_blake3: hex64(0x63),
    }
}

fn build_clean_proof_commit(
    parent_tree: String,
    code_tag: u8,
    tactic_tag: u8,
    pkg_tag: u8,
    leanexport_bytes: &[u8],
) -> ProofCommitDerivationV1 {
    let export_hex = Blake3Hex32::of_bytes(leanexport_bytes).to_hex();
    let bundle = TripleKernelBundle::new(
        KernelReplayReceipt::verified_offline(
            OfflineKernelName::NanodaBin,
            export_hex.clone(),
            hex64(0x61),
            256,
        ),
        KernelReplayReceipt::verified_offline(
            OfflineKernelName::ConRon,
            export_hex.clone(),
            hex64(0x62),
            256,
        ),
        KernelReplayReceipt::verified_offline(
            OfflineKernelName::LeancheckerParanoid,
            export_hex.clone(),
            hex64(0x63),
            256,
        ),
    );
    ProofCommitDerivationV1::build(ProofCommitBuildInputs {
        parent_verified_tree_id: parent_tree,
        code_recipe_blake3: hex64(code_tag),
        vermilion_tactic_recipe_blake3: hex64(tactic_tag),
        candidate_tree_blake3: hex64(code_tag.wrapping_add(0x10)),
        leanexport_blake3: export_hex,
        verus_verified: true,
        verus_receipt_blake3: hex64(0x88),
        untrusted_automation: vec![UntrustedAutomationProvenance::non_tcb(
            UntrustedAutomationKind::BvDecide,
            hex64(0x71),
        )
        .expect("non_tcb")],
        triple_kernel_bundle: bundle,
        package_lms_auth_digest: PackageLmsAuthDigest::new(hex64(pkg_tag)).expect("pkg"),
    })
    .expect("valid proof commit")
}

fn run_fleet_tcb_ca_store_end_to_end_suite(backend: MantleStoreBackend) {
    let (state_dir, mut ca_store) = open_fleet_ca_store(backend.as_str(), backend);
    assert_eq!(ca_store.backend(), backend);
    let prod_lms_pk = prod_lms_pubkey_blake3();
    let bundles = build_all_four_fleet_tcb_bundles();
    assert_eq!(bundles.len(), 4);

    let mut pins: Vec<FleetNpkgV3Pin> = Vec::with_capacity(bundles.len());

    // 1. Publish all 4 Fleet Security TCB bundles, verify deterministic content-addressing &
    //    deduplication, pin serialization roundtrip, fetch + hostile-store re-verification, and
    //    live `#![no_std]` NoStdLeanKernel CIC replay on fetched bytes!
    for (idx, fixture) in bundles.iter().enumerate() {
        let first_report = ca_store
            .publish_verified_npkg_v3_with_report(
                fixture.bundle_name,
                &fixture.npkg_bytes,
                &prod_lms_pk,
            )
            .expect("publish fat fleet .npkg v3");
        assert!(!first_report.deduplicated_reused);
        assert_eq!(first_report.backend, backend);
        assert_eq!(first_report.symbol_count, first_report.proof_entry_count);
        assert_eq!(
            first_report.pin.bundle_name,
            fixture.bundle_name.to_string()
        );
        assert_eq!(
            first_report.pin.artifact_blake3,
            Blake3Hex32::of_bytes(&fixture.npkg_bytes)
        );
        assert_eq!(
            first_report.pin.spec_id,
            SpecId::from_digest(Blake3Hex32::from_bytes(fixture.spec_id))
        );
        assert_eq!(
            first_report.pin.contract_id,
            ContractId::from_digest(Blake3Hex32::from_bytes(fixture.contract_id))
        );
        assert_eq!(
            first_report.pin.abi_id,
            AbiId::from_digest(Blake3Hex32::from_bytes(fixture.abi_id))
        );
        assert_eq!(
            first_report.pin.required_isas,
            vec![
                FLEET_REQUIRED_ISA_X86_64.to_string(),
                FLEET_REQUIRED_ISA_AARCH64.to_string()
            ]
        );
        assert_eq!(
            first_report.pin.lms_pubkey_blake3,
            Blake3Hex32::from_bytes(prod_lms_pk)
        );
        assert!(
            first_report
                .pin
                .mantle_castore_root
                .starts_with(FLEET_MANTLE_CASTORE_URI_PREFIX),
            "expected mantle:castore:blake3: URI, got {}",
            first_report.pin.mantle_castore_root
        );
        assert!(first_report
            .pin
            .mantle_castore_envelope_root()
            .expect("envelope root")
            .starts_with(MANTLE_CASTORE_ROOT_PREFIX));

        let envelopes_after_first = count_castore_envelopes(ca_store.castore_dir());
        assert_eq!(envelopes_after_first, idx + 1);

        // Re-publishing identical bytes MUST deduplicate to exact same artifact_blake3,
        // mantle_castore_root, impl_cert, and zero additional castore envelopes on disk!
        let second_report = ca_store
            .publish_verified_npkg_v3_with_report(
                fixture.bundle_name,
                &fixture.npkg_bytes,
                &prod_lms_pk,
            )
            .expect("idempotent dedup republish");
        assert!(second_report.deduplicated_reused);
        assert_eq!(second_report.pin, first_report.pin);
        assert_eq!(
            count_castore_envelopes(ca_store.castore_dir()),
            envelopes_after_first,
            "re-publishing identical .npkg v3 must not duplicate CA store envelopes"
        );

        // Direct `publish_verified_npkg_v3` returns the exact identical pin.
        let pin_direct = ca_store
            .publish_verified_npkg_v3(fixture.bundle_name, &fixture.npkg_bytes, &prod_lms_pk)
            .expect("direct publish_verified_npkg_v3");
        assert_eq!(pin_direct, first_report.pin);

        // Canonical JSON pin roundtrip preserves every field identically.
        let pin_json = pin_direct.to_canonical_json_bytes().expect("pin json");
        let parsed_pin = FleetNpkgV3Pin::from_json_bytes(&pin_json).expect("parse pin");
        assert_eq!(parsed_pin, pin_direct);

        // Fetch from CA store and re-verify bit-for-bit equality.
        let fetched = ca_store
            .fetch_and_verify_npkg_v3(&pin_direct)
            .expect("fetch_and_verify_npkg_v3 succeeds");
        assert_eq!(fetched, fixture.npkg_bytes);

        // Run live `#![no_std]` NoStdLeanKernel CIC replay on the fetched bytes with consumer-owned
        // expected_statements. These fixture theorems are `∀ P, P → P`: they replay, but they say
        // nothing about the symbols' bytes, so storage round-trips never turn them into an
        // admission (audit C2). Code-bound admission is covered by `noble-verify-core` and
        // `noble-embed` with real Lean proofs.
        let replay_policy = NpkgV3ReplayPolicy {
            symbol_bindings: None,
            base_checkpoint: &fixture.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(&fixture.expected_statements),
            limits: KernelCheckLimits::default_nostd(),
        };
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(fixture.spec_id),
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };
        let replayed = verify_npkg_v3_and_replay_nld1(&fetched, &auth, &replay_policy)
            .expect("fetched CA store bundle replays via NoStdLeanKernel");
        assert!(replayed.statement_bound());
        assert!(!replayed.code_bound());
        assert!(!replayed.spec_verified());
        assert!(!replayed.admitted());
        assert_eq!(replayed.replayed_symbol_count(), first_report.symbol_count);
        // Admission takes `NpkgV3AdmissionPolicy`, whose statements and bindings are required
        // fields; a binding map that does not cover these symbols is refused at replay.
        let no_bindings = std::collections::BTreeMap::new();
        let fetched_st = verify_npkg_v3_structural_bytes(&fetched).expect("structural");
        let refused = verify_npkg_v3_and_admit(
            &fetched,
            &NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: Some(*fetched_st.exec_text_blake3()),
                expected_artifact_blake3: Some(*fetched_st.artifact_blake3()),
            },
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &fixture.checkpoint,
                expected_symbol_spec_ids: None,
                expected_statements: &fixture.expected_statements,
                symbol_bindings: &no_bindings,
                limits: KernelCheckLimits::default_nostd(),
            },
        )
        .expect_err("statement-only fleet bundle must never be admitted");
        assert_eq!(refused.code, E_NPKG_V3_BINDING_REQUIRED);

        pins.push(pin_direct);
    }

    // 2. Integrate ProofCommitStore chunked LeanExport + NLD1 proof blobs in the SAME CA store!
    let mut proof_store = ProofCommitStore::new(test_pinned_kernels());
    let mut shared_prefix = Vec::new();
    for i in 0..16usize {
        shared_prefix.extend_from_slice(
            format!("{{\"decl\":\"Fleet.Base.lemma_{i:02}\",\"kind\":\"thm\"}}\n").as_bytes(),
        );
    }
    let mut export_a = shared_prefix.clone();
    export_a.extend_from_slice(b"{\"decl\":\"Fleet.Crypto.tcb_sound\",\"v\":1}\n");
    let mut export_b = shared_prefix;
    export_b.extend_from_slice(b"{\"decl\":\"Fleet.Decision.antilockout_sound\",\"v\":2}\n");

    let drv_a = build_clean_proof_commit(hex64(0x01), 0x10, 0x20, 0x90, &export_a);
    let drv_b =
        build_clean_proof_commit(drv_a.verified_tree_id.clone(), 0x11, 0x21, 0x91, &export_b);

    let pc_report_a = ca_store
        .publish_proof_commit(&mut proof_store, &drv_a, &export_a, 128)
        .expect("publish proof commit A into CA store");
    assert_eq!(pc_report_a.backend, backend);
    assert!(pc_report_a.chunk_report.chunks_total >= 2);
    assert!(pc_report_a
        .chunked_blob_manifest_uri
        .starts_with(FLEET_MANTLE_CASTORE_URI_PREFIX));
    assert!(pc_report_a
        .leanexport_manifest_uri
        .starts_with(FLEET_MANTLE_CASTORE_URI_PREFIX));

    let pc_report_b = ca_store
        .publish_proof_commit(&mut proof_store, &drv_b, &export_b, 128)
        .expect("publish proof commit B into CA store");
    assert!(
        pc_report_b.chunk_report.chunks_reused > 0,
        "shared LeanExport prefix chunks must deduplicate in CA store"
    );
    assert!(pc_report_b.proof_store_dedup_reused_chunks > 0);

    let reassembled_a = ca_store
        .fetch_and_verify_proof_commit_leanexport(&pc_report_a)
        .expect("fetch & verify chunked LeanExport A");
    assert_eq!(reassembled_a, export_a);
    let reassembled_b = ca_store
        .fetch_and_verify_proof_commit_leanexport(&pc_report_b)
        .expect("fetch & verify chunked LeanExport B");
    assert_eq!(reassembled_b, export_b);

    // Broken (`sorry`) proof commit MUST fail closed BEFORE touching the CA store!
    let envelopes_before_broken = count_castore_envelopes(ca_store.castore_dir());
    let mut sorry_drv = drv_b.clone();
    sorry_drv.triple_kernel_bundle.receipts[0].sorry_count = 1;
    let sorry_err = ca_store
        .publish_proof_commit(&mut proof_store, &sorry_drv, &export_b, 128)
        .expect_err("sorry proof commit must fail closed");
    assert!(
        sorry_err
            .to_string()
            .contains(E_PROOF_COMMIT_SORRY_FORBIDDEN),
        "expected {E_PROOF_COMMIT_SORRY_FORBIDDEN}, got: {sorry_err}"
    );
    assert_eq!(
        count_castore_envelopes(ca_store.castore_dir()),
        envelopes_before_broken
    );

    // Standalone NLD1 proof blob publish + dedup + tamper negative control in same CA store.
    let nld1_bytes = &bundles[0].sample_nld1;
    let nld1_pin_1 = ca_store
        .publish_nld1_proof_blob(nld1_bytes)
        .expect("publish NLD1 proof blob");
    assert!(!nld1_pin_1.deduplicated_reused);
    let nld1_pin_2 = ca_store
        .publish_nld1_proof_blob(nld1_bytes)
        .expect("republish NLD1 proof blob dedup");
    assert!(nld1_pin_2.deduplicated_reused);
    assert_eq!(
        nld1_pin_1.mantle_castore_root,
        nld1_pin_2.mantle_castore_root
    );
    let fetched_nld1 = ca_store
        .fetch_and_verify_nld1_proof_blob(&nld1_pin_1)
        .expect("fetch & verify NLD1 proof blob");
    assert_eq!(fetched_nld1, *nld1_bytes);

    // Tampering 1 byte of stored standalone NLD1 proof blob on disk MUST fail closed!
    let nld1_root_hex = nld1_pin_1
        .mantle_castore_root
        .strip_prefix(FLEET_MANTLE_CASTORE_URI_PREFIX)
        .expect("nld1 castore uri");
    let nld1_content_path = ca_store.castore_dir().join(nld1_root_hex).join("content");
    let saved_nld1 = fs::read(&nld1_content_path).expect("backup nld1 content");
    flip_one_byte_on_disk(&nld1_content_path);
    let nld1_tamper_err = ca_store
        .fetch_and_verify_nld1_proof_blob(&nld1_pin_1)
        .expect_err("1-byte NLD1 on-disk tamper MUST fail closed");
    assert!(
        nld1_tamper_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "expected casita-envelope-invalid on NLD1 tamper, got: {nld1_tamper_err}"
    );
    fs::write(&nld1_content_path, saved_nld1).expect("restore nld1 content");

    // Tampering 1 byte of stored chunked LeanExport manifest on disk MUST fail closed!
    let pc_manifest_hex = pc_report_a
        .leanexport_manifest_uri
        .strip_prefix(FLEET_MANTLE_CASTORE_URI_PREFIX)
        .expect("manifest uri");
    let pc_manifest_path = ca_store.castore_dir().join(pc_manifest_hex).join("content");
    let saved_pc_manifest = fs::read(&pc_manifest_path).expect("backup pc manifest");
    flip_one_byte_on_disk(&pc_manifest_path);
    let pc_tamper_err = ca_store
        .fetch_and_verify_proof_commit_leanexport(&pc_report_a)
        .expect_err("1-byte LeanExport manifest tamper MUST fail closed");
    assert!(
        pc_tamper_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "expected casita-envelope-invalid on LeanExport manifest tamper, got: {pc_tamper_err}"
    );
    fs::write(&pc_manifest_path, saved_pc_manifest).expect("restore pc manifest");

    // -----------------------------------------------------------------------
    // Fail-Closed Hostile-Store & Policy Negative Controls (Controls 1..=6)
    // -----------------------------------------------------------------------
    let crypto_pin = &pins[0];
    let crypto_root_digest = crypto_pin
        .mantle_castore_root_digest()
        .expect("root digest");

    // Negative Control 1a: Tampering 1 byte of stored `.npkg v3` `content` blob on disk MUST
    //                      cause `fetch_and_verify_npkg_v3` to FAIL CLOSED!
    let content_path = ca_store
        .castore_dir()
        .join(crypto_root_digest.to_hex())
        .join("content");
    let saved_content = fs::read(&content_path).expect("backup castore content");
    flip_one_byte_on_disk(&content_path);
    let tamper_content_err = ca_store
        .fetch_and_verify_npkg_v3(crypto_pin)
        .expect_err("1-byte on-disk content tamper MUST fail closed");
    assert!(
        tamper_content_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "expected casita-envelope-invalid on content tamper, got: {tamper_content_err}"
    );
    fs::write(&content_path, saved_content).expect("restore castore content");

    // Negative Control 1b: Tampering 1 byte of stored `node.postcard` on disk MUST FAIL CLOSED!
    let node_path = ca_store
        .castore_dir()
        .join(crypto_root_digest.to_hex())
        .join("node.postcard");
    let saved_node = fs::read(&node_path).expect("backup node.postcard");
    flip_one_byte_on_disk(&node_path);
    let tamper_node_err = ca_store
        .fetch_and_verify_npkg_v3(crypto_pin)
        .expect_err("1-byte on-disk node.postcard tamper MUST fail closed");
    assert!(
        tamper_node_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "expected casita-envelope-invalid on node tamper, got: {tamper_node_err}"
    );
    fs::write(&node_path, saved_node).expect("restore node.postcard");

    // Verify recovery after restoring clean bytes on disk.
    assert_eq!(
        ca_store
            .fetch_and_verify_npkg_v3(crypto_pin)
            .expect("restored bundle verifies cleanly"),
        bundles[0].npkg_bytes
    );

    // Negative Control 2: Publishing with `DEV_CI_LMS_PUBKEY_BLAKE3` (or all-zero key) MUST
    //                     FAIL CLOSED with zero CA store mutations!
    let envelopes_before_neg = count_castore_envelopes(ca_store.castore_dir());
    let dev_key_err = ca_store
        .publish_verified_npkg_v3(
            FLEET_BUNDLE_CRYPTO_TCB,
            &bundles[0].npkg_bytes,
            &DEV_CI_LMS_PUBKEY_BLAKE3,
        )
        .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 MUST fail closed");
    assert!(
        dev_key_err
            .to_string()
            .contains(E_RELEASE_DEV_KEY_FORBIDDEN)
            && dev_key_err.to_string().contains(E_FLEET_DEV_KEY_FORBIDDEN),
        "expected dev-key rejection code, got: {dev_key_err}"
    );
    let zero_key_err = ca_store
        .publish_verified_npkg_v3(FLEET_BUNDLE_CRYPTO_TCB, &bundles[0].npkg_bytes, &[0u8; 32])
        .expect_err("all-zero LMS key MUST fail closed");
    assert!(
        zero_key_err
            .to_string()
            .contains(E_FLEET_INVALID_LMS_PUBKEY),
        "expected invalid LMS key code, got: {zero_key_err}"
    );

    // Negative Control 3: Publishing a legacy v1 `.npkg`, legacy v2 `.npkg`, or `.unpkg` MUST
    //                     FAIL CLOSED!
    let mut legacy_v1 = vec![0u8; 640];
    legacy_v1[0..8].copy_from_slice(&NPKG_MAGIC);
    legacy_v1[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    let v1_err = ca_store
        .publish_verified_npkg_v3("legacy-v1-bundle", &legacy_v1, &prod_lms_pk)
        .expect_err("legacy v1 .npkg MUST fail closed");
    assert!(
        v1_err
            .to_string()
            .contains(E_NPKG_LEGACY_UNREPLAYED_RETIRED),
        "expected {E_NPKG_LEGACY_UNREPLAYED_RETIRED}, got: {v1_err}"
    );

    let mut legacy_v2 = vec![0u8; 640];
    legacy_v2[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    legacy_v2[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    let v2_err = ca_store
        .publish_verified_npkg_v3("legacy-v2-bundle", &legacy_v2, &prod_lms_pk)
        .expect_err("legacy v2 .npkg MUST fail closed");
    assert!(
        v2_err
            .to_string()
            .contains(E_NPKG_LEGACY_UNREPLAYED_RETIRED),
        "expected {E_NPKG_LEGACY_UNREPLAYED_RETIRED}, got: {v2_err}"
    );

    let mut unpkg = vec![0u8; 640];
    unpkg[0..8].copy_from_slice(&UNPKG_MAGIC_V1);
    let unpkg_err = ca_store
        .publish_verified_npkg_v3("dev-unpkg-bundle", &unpkg, &prod_lms_pk)
        .expect_err(".unpkg MUST fail closed");
    assert!(
        unpkg_err.to_string().contains(E_UNPKG_NOT_NPKG),
        "expected {E_UNPKG_NOT_NPKG}, got: {unpkg_err}"
    );

    // Negative Control 4: Publishing a single-ISA (non-fat) `.npkg v3` OR a fat `.npkg v3`
    //                     missing `aarch64` MUST FAIL CLOSED!
    let single_isa = build_single_isa_npkg_v3();
    let single_err = ca_store
        .publish_verified_npkg_v3("single-isa-v3", &single_isa, &prod_lms_pk)
        .expect_err("single-ISA .npkg v3 MUST fail closed");
    assert!(
        single_err
            .to_string()
            .contains(E_FLEET_SINGLE_ISA_FORBIDDEN),
        "expected {E_FLEET_SINGLE_ISA_FORBIDDEN}, got: {single_err}"
    );

    let fat_x86_only = build_fat_x86_only_npkg_v3();
    let missing_arm_err = ca_store
        .publish_verified_npkg_v3("fat-x86-only-v3", &fat_x86_only, &prod_lms_pk)
        .expect_err("fat .npkg v3 missing aarch64 MUST fail closed");
    assert!(
        missing_arm_err
            .to_string()
            .contains(E_FLEET_MISSING_REQUIRED_ISA),
        "expected {E_FLEET_MISSING_REQUIRED_ISA}, got: {missing_arm_err}"
    );

    // Negative Control 5: Publishing a `.npkg v3` missing `NLD1` proof table MUST FAIL CLOSED!
    let no_proof_v3 = strip_proof_table_from_v3(&bundles[0].npkg_bytes);
    let no_proof_err = ca_store
        .publish_verified_npkg_v3("missing-nld1-v3", &no_proof_v3, &prod_lms_pk)
        .expect_err(".npkg v3 missing NLD1 proof table MUST fail closed");
    assert!(
        no_proof_err
            .to_string()
            .contains(E_NPKG_V3_MISSING_EMBEDDED_NLD1),
        "expected {E_NPKG_V3_MISSING_EMBEDDED_NLD1}, got: {no_proof_err}"
    );

    // Confirm ZERO envelopes were written to the CA store by any rejected publish!
    assert_eq!(
        count_castore_envelopes(ca_store.castore_dir()),
        envelopes_before_neg,
        "rejected publishes must never write envelopes into the CA store"
    );

    // Negative Control 6: Fetching with a mismatched `spec_id`, `contract_id`, `abi_id`,
    //                     `impl_cert`, `artifact_blake3`, or `mantle_castore_root` pin MUST FAIL CLOSED!
    let mut bad_spec_pin = crypto_pin.clone();
    bad_spec_pin.spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"forged-spec-id"));
    let bad_spec_err = ca_store
        .fetch_and_verify_npkg_v3(&bad_spec_pin)
        .expect_err("mismatched spec_id pin MUST fail closed");
    assert!(
        bad_spec_err
            .to_string()
            .contains(E_NPKG_V3_SPEC_ID_MISMATCH),
        "expected {E_NPKG_V3_SPEC_ID_MISMATCH}, got: {bad_spec_err}"
    );

    let mut bad_contract_pin = crypto_pin.clone();
    bad_contract_pin.contract_id =
        ContractId::from_digest(Blake3Hex32::of_bytes(b"forged-contract-id"));
    let bad_contract_err = ca_store
        .fetch_and_verify_npkg_v3(&bad_contract_pin)
        .expect_err("mismatched contract_id pin MUST fail closed");
    assert!(
        bad_contract_err
            .to_string()
            .contains(E_FLEET_CONTRACT_OR_ABI_MISMATCH),
        "expected {E_FLEET_CONTRACT_OR_ABI_MISMATCH}, got: {bad_contract_err}"
    );

    let mut bad_impl_cert_pin = crypto_pin.clone();
    bad_impl_cert_pin.impl_cert = Blake3Hex32::of_bytes(b"forged-impl-cert");
    let bad_impl_cert_err = ca_store
        .fetch_and_verify_npkg_v3(&bad_impl_cert_pin)
        .expect_err("mismatched impl_cert pin MUST fail closed");
    assert!(
        bad_impl_cert_err
            .to_string()
            .contains(E_FLEET_IMPL_CERT_MISMATCH),
        "expected {E_FLEET_IMPL_CERT_MISMATCH}, got: {bad_impl_cert_err}"
    );

    let mut bad_artifact_pin = crypto_pin.clone();
    bad_artifact_pin.artifact_blake3 = Blake3Hex32::of_bytes(b"forged-artifact-blake3");
    let bad_artifact_err = ca_store
        .fetch_and_verify_npkg_v3(&bad_artifact_pin)
        .expect_err("mismatched artifact_blake3 pin MUST fail closed");
    assert!(
        bad_artifact_err
            .to_string()
            .contains("casita-root-missing:")
            || matches!(bad_artifact_err, StoreError::BlobDigestMismatch { .. }),
        "expected missing/mismatch error on forged artifact_blake3, got: {bad_artifact_err}"
    );

    // Cross-bundle artifact_blake3 vs mantle_castore_root swap MUST fail closed!
    let mut swapped_root_pin = crypto_pin.clone();
    swapped_root_pin.mantle_castore_root = pins[1].mantle_castore_root.clone();
    let swapped_root_err = ca_store
        .fetch_and_verify_npkg_v3(&swapped_root_pin)
        .expect_err("cross-bundle mantle_castore_root swap MUST fail closed");
    assert!(
        matches!(swapped_root_err, StoreError::BlobDigestMismatch { .. })
            || swapped_root_err
                .to_string()
                .contains(E_FLEET_CASTORE_ROOT_MISMATCH),
        "expected BlobDigestMismatch or castore root mismatch, got: {swapped_root_err}"
    );

    // Under Casita, deleting `casita-trusted-public-keys` MUST immediately fail closed on fetch!
    if backend == MantleStoreBackend::Casita {
        fs::remove_file(state_dir.join(MANTLE_TRUST_FILE_NAME))
            .expect("remove casita trust policy");
        let missing_policy_err = ca_store
            .fetch_and_verify_npkg_v3(crypto_pin)
            .expect_err("missing casita trust policy MUST fail closed on fetch");
        assert!(
            missing_policy_err
                .to_string()
                .contains("casita-trust-policy-missing:"),
            "expected casita-trust-policy-missing, got: {missing_policy_err}"
        );
    }

    let _ = fs::remove_dir_all(&state_dir);
}

#[test]
fn fleet_npkg_v3_ca_store_snix_end_to_end_and_hostile_controls() {
    run_fleet_tcb_ca_store_end_to_end_suite(MantleStoreBackend::Snix);
}

#[test]
fn fleet_npkg_v3_ca_store_casita_end_to_end_and_hostile_controls() {
    run_fleet_tcb_ca_store_end_to_end_suite(MantleStoreBackend::Casita);
}

#[test]
fn fleet_npkg_v3_pin_json_rejects_dev_key_single_isa_bad_uri_and_duplicate_keys() {
    let fixture = build_fat_fleet_v3_bundle(FLEET_BUNDLE_CRYPTO_TCB, &["ml_dsa87_verify_gate"]);
    let (state_dir, mut ca_store) = open_fleet_ca_store("pin-wire-neg", MantleStoreBackend::Snix);
    let prod_lms_pk = prod_lms_pubkey_blake3();
    let pin = ca_store
        .publish_verified_npkg_v3(fixture.bundle_name, &fixture.npkg_bytes, &prod_lms_pk)
        .expect("publish valid bundle");

    // 1. DEV_CI_LMS_PUBKEY_BLAKE3 in pin fails validate() and fetch_and_verify_npkg_v3()
    let mut dev_pin = pin.clone();
    dev_pin.lms_pubkey_blake3 = Blake3Hex32::from_bytes(DEV_CI_LMS_PUBKEY_BLAKE3);
    assert!(dev_pin.validate().is_err());
    assert!(ca_store.fetch_and_verify_npkg_v3(&dev_pin).is_err());

    // 2. Single-ISA required_isas in pin fails validate()
    let mut single_isa_pin = pin.clone();
    single_isa_pin.required_isas = vec![FLEET_REQUIRED_ISA_X86_64.to_string()];
    assert!(single_isa_pin.validate().is_err());
    assert!(ca_store.fetch_and_verify_npkg_v3(&single_isa_pin).is_err());

    // 3. Invalid mantle_castore_root URI prefix fails validate()
    let mut bad_uri_pin = pin.clone();
    bad_uri_pin.mantle_castore_root = format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", hex64(0xaa));
    assert!(bad_uri_pin.validate().is_err());
    assert!(ca_store.fetch_and_verify_npkg_v3(&bad_uri_pin).is_err());

    // 4. Duplicate JSON key in serialized pin fails closed
    let valid_json = String::from_utf8(pin.to_canonical_json_bytes().expect("json")).expect("utf8");
    let dup_json = valid_json.replacen(
        "\"bundle_name\":",
        "\"bundle_name\":\"evil\",\"bundle_name\":",
        1,
    );
    assert!(FleetNpkgV3Pin::from_json_bytes(dup_json.as_bytes()).is_err());

    // 5. Empty or malformed NLD1 blob rejected fail-closed
    assert!(ca_store.publish_nld1_proof_blob(&[]).is_err());
    assert!(ca_store
        .publish_nld1_proof_blob(b"NOT_NLD1_GARBAGE")
        .is_err());

    let _ = fs::remove_dir_all(&state_dir);
}

#[test]
fn fleet_npkg_v3_ca_store_enforces_snix_vs_casita_backend_isolation() {
    let (state_dir, mut snix_store) = open_fleet_ca_store("backend-iso", MantleStoreBackend::Snix);
    let fixture = build_fat_fleet_v3_bundle(FLEET_BUNDLE_STORAGE_SQLITE_TCB, &["os_bao_stream"]);
    let _ = snix_store
        .publish_verified_npkg_v3(
            fixture.bundle_name,
            &fixture.npkg_bytes,
            &prod_lms_pubkey_blake3(),
        )
        .expect("publish into snix");

    // Re-opening a Snix state_dir with Casita backend MUST fail closed!
    provision_casita_trust_file(
        &state_dir,
        "onix-fleet-tcb-signer-1",
        TRUSTED_ED25519_KEY_B64,
    );
    let mismatch_err = FleetNpkgV3CaStore::open(MantleStoreConfig {
        state_dir: state_dir.clone(),
        backend: MantleStoreBackend::Casita,
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "onix-fleet-tcb-ca-trust-v1".to_string(),
        owner_scope: "onix-fleet-security-tcb".to_string(),
    })
    .expect_err("re-opening Snix store as Casita MUST fail closed");
    assert!(
        mismatch_err.to_string().contains("store-backend-mismatch:"),
        "expected store-backend-mismatch, got: {mismatch_err}"
    );

    let _ = fs::remove_dir_all(&state_dir);
}

#[test]
fn fleet_npkg_v3_ca_store_rejects_asymmetric_per_symbol_dual_isa_bundle() {
    // Regression test: global NFAT slices have both x86_64 & aarch64 AND global proof entries
    // include both x86_64 & aarch64, yet `sym_a` only has x86_64 and `sym_b` only has aarch64.
    // `verify_fat_fleet_npkg_v3` MUST reject this fail-closed with `E_FLEET_MISSING_REQUIRED_ISA`
    // and write zero envelopes to the CA store!
    let (_checkpoint, deltas) = build_prop_base_and_nld1_deltas(&[
        "FleetSpec.sym_a_x86_64".to_string(),
        "FleetSpec.sym_b_aarch64".to_string(),
    ]);
    let mut exec_text = Vec::new();
    exec_text.extend_from_slice(&[0xb8, 1, 0, 0, 0, 0x90, 0x90, 0xc3]); // sym_a x86_64 (8 B)
    exec_text.extend_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]); // sym_b aarch64 (8 B)
    let x86_elf = make_mock_elf64(EM_X86_64, &exec_text[..8], b"asym-x86_64-slice");
    let arm_elf = make_mock_elf64(EM_AARCH64, &exec_text[8..], b"asym-aarch64-slice");
    let payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &arm_elf),
    ]);
    let syms = [
        NpkgV3BuildSymbol {
            name: "sym_a",
            exec_offset: 0,
            size_bytes: 8,
            stack_bound_bytes: 128,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"asym:sym_a").as_bytes(),
            target_root: deltas[0].0.as_str(),
            nld1_bytes: deltas[0].1.as_slice(),
        },
        NpkgV3BuildSymbol {
            name: "sym_b",
            exec_offset: 8,
            size_bytes: 8,
            stack_bound_bytes: 128,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *blake3::hash(b"asym:sym_b").as_bytes(),
            target_root: deltas[1].0.as_str(),
            nld1_bytes: deltas[1].1.as_slice(),
        },
    ];
    let asym_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"asym-spec").as_bytes(),
        contract_id: *blake3::hash(b"asym-contract").as_bytes(),
        abi_id: *blake3::hash(b"asym-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"asym-test/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("structurally valid asymmetric fat .npkg v3");

    let (state_dir, mut ca_store) = open_fleet_ca_store("asym-dual-isa", MantleStoreBackend::Snix);
    let prod_lms_pk = prod_lms_pubkey_blake3();
    let err = ca_store
        .publish_verified_npkg_v3("asymmetric-fleet-bundle", &asym_npkg, &prod_lms_pk)
        .expect_err("asymmetric sym_a@x86_64 + sym_b@aarch64 MUST fail closed");
    assert!(
        err.to_string().contains(E_FLEET_MISSING_REQUIRED_ISA),
        "expected {E_FLEET_MISSING_REQUIRED_ISA}, got: {err}"
    );
    assert_eq!(
        count_castore_envelopes(ca_store.castore_dir()),
        0,
        "rejected asymmetric bundle must write zero envelopes"
    );

    let _ = fs::remove_dir_all(&state_dir);
}
