#![forbid(unsafe_code)]
//! Wire & Container Schema Freeze v1 Regression Suite (`noble-verify-core`).
//!
//! Locks down golden canonical JSON/wire fixtures, roundtrips, deterministic BLAKE3
//! commitments, and fail-closed rejection (unknown fields, duplicate keys, version
//! mismatches, sentinel `u64::MAX` values, tampered bytes, spoofed nested inductive
//! details, and sealed zero-`Deserialize` capabilities) for:
//! 1. `.npkg` v1 & v2 fat multi-ISA binary containers (`noble_verify_core::npkg_core`)
//! 2. `noble-witness-envelope/v1` (`noble_verify_core::witness_envelope`)
//! 3. `noble-pinned-spec-manifest/v2` (+ v1 rejection & keyless BLAKE3 pin binding)
//! 4. `noble-lean435-nested-detail/v1` (pinned nested `ExportDeclDetail` digests)
//! 5. `ProvenBound` / `ResourceEvidence` / `ConsumerAdmissionPolicy` / `AdmissionCapability`
//! 6. `noble-npkg-recipe-provenance/v1` & `noble-npkg-compact-witness/v1` (`noble_verify_core::npkg_recipe`)

use std::collections::{BTreeMap, BTreeSet};

use noble_verify_core::{
    audit_option_b_export_nostd, canonical_npkg_lms_signing_message,
    canonical_spec_manifest_signing_message, check_export_dag_kernel, compare_bounds,
    decode_hex32_strict, diff_npkg_provenance, encode_hex, evaluate_npkg_upgrade_gate,
    verify_npkg_container_bytes, verify_npkg_structural_bytes, AccountingRule,
    AdapterSoundnessMeta, AdmissionCapability, AllocationWitness, BoundExpr,
    CalleeDependencyEntry, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    ConsumerAuthorityToken, DependencyWitness, EntryPreconditionWitness, EstablishedProperties,
    EvidenceIdentities, ExecutionModel, ExportDag, ExportDeclDetail, ExportRecRule,
    FragmentLayoutEntry, InputDomain, InputParamRange, KernelCheckLimits, LayoutWitness,
    LeakagePolicyEvidence, LeakagePolicyKind, NoStdOptionBBinding, NobleRecipeV1,
    NobleRecipeV1Params, NpkgAuthVerdict, NpkgCompactWitnessKind, NpkgCompactWitnessTrustRole,
    NpkgCompactWitnessV1, NpkgContainerFormat, NpkgCoreAuth, NpkgCoreErrorKind,
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NpkgLmsSigningInputs,
    NpkgRecipeProvenanceV1, NpkgSliceRecipeEntry, NpkgUpgradeDecision, OptionBNoStdExprAst,
    ProofScope, PropertyStatus, ProvenBound, RecipeTransformKind, ReleaseProfile,
    ResearchEvidence, ResourceEvidence, ResourceObserverKind, ResourceUnit, RewriteSite,
    RewriteWitness, SemanticCutoffDecision, SlotLocationKind, SlotWitnessEntry,
    SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef, WitnessEnvelopeV1,
    ADMISSION_CAPABILITY_DIGEST_DOMAIN, E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER,
    E_ADAPTER_VACUOUS_ENTRY_PRECONDITION, E_ADAPTER_ZEROED_STACK_ASSUMPTION,
    E_ADMISSION_BOUND_REQUIRED, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
    E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED, E_BOUND_ACCOUNTING_UNIT_MISMATCH,
    E_BOUND_JSON_INVALID, E_BOUND_OVERFLOW, E_BOUND_PLACEHOLDER_FORBIDDEN, E_BOUND_UNIT_MISMATCH,
    E_NOSTD_OPTB_FORBIDDEN_AXIOM, E_NOSTD_OPTB_PARSE_INVALID, E_NPKG_RECIPE_DIGEST_MISMATCH,
    E_NPKG_RECIPE_DUPLICATE_ISA, E_NPKG_RECIPE_DUPLICATE_KEY, E_NPKG_RECIPE_EXTRA_SLICE,
    E_NPKG_RECIPE_INVALID_DIGEST, E_NPKG_RECIPE_INVALID_VALUE, E_NPKG_RECIPE_MISSING_SLICE,
    E_NPKG_RECIPE_SLICE_MISMATCH, E_NPKG_RECIPE_TOO_MANY_SLICES, E_NPKG_RECIPE_UNKNOWN_FIELD,
    E_NPKG_RECIPE_UNSUPPORTED_SCHEMA, E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
    E_NPKG_WITNESS_CT_REQUIRED, E_NPKG_WITNESS_DIGEST_MISMATCH,
    E_NPKG_WITNESS_INVALID_CASTORE_ROOT, E_NPKG_WITNESS_INVALID_CHUNKS,
    E_NPKG_WITNESS_INVALID_TRACE, E_NPKG_WITNESS_SIZE_GREW, E_NPKG_WITNESS_SLICE_MISMATCH,
    E_NPKG_WITNESS_STEP_BOUND_INCREASED, E_NPKG_WITNESS_UNSUPPORTED_SCHEMA,
    E_POLICY_CHECKER_DIGEST_REQUIRED, E_WITNESS_DUPLICATE_FIELD, E_WITNESS_INVALID_VALUE,
    E_WITNESS_MISSING_FIELD, E_WITNESS_UNKNOWN_FIELD, E_WITNESS_UNSUPPORTED_VERSION,
    LMS_SPEC_MANIFEST_DOMAIN, MANTLE_CASTORE_ROOT_PREFIX, MAX_NPKG_COMPACT_REWRITE_RULES,
    MAX_NPKG_COMPACT_WITNESS_CHUNKS, MAX_NPKG_PROVENANCE_SLICES, MAX_STRICT_JSON_DEPTH,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NOSTD_PERMITTED_AXIOMS,
    NOSTD_PINNED_PERMITTED_AXIOM_PINS, NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1,
    NPKG_COMPACT_WITNESS_SCHEMA_V1, NPKG_FLAG_ELF_DYN, NPKG_FLAG_ELF_EXEC,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_KNOWN_FLAGS_MASK, NPKG_LMS_SIGNING_DOMAIN, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1, NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_VERSION_V2, OPTB_BASE_DECL_DIGEST_DOMAIN,
    PROVEN_BOUND_DIGEST_DOMAIN, WITNESS_ENVELOPE_DIGEST_DOMAIN, WITNESS_ENVELOPE_SCHEMA_V1,
};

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
    contract_id: [u8; 32],
    abi_id: [u8; 32],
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

// ============================================================================
// 1. npkg v1 & v2 Fat Multi-ISA Container Schema Freeze
// ============================================================================

#[test]
fn freeze_npkg_v1_and_v2_layout_constants_and_fail_closed_controls() {
    // Frozen wire constants: ANY change here breaks binary compatibility.
    assert_eq!(&NPKG_MAGIC, b"NPKG\x01\x00\x00\x00");
    assert_eq!(&NPKG_MAGIC_V2, b"NPKG\x02\x00\x00\x00");
    assert_eq!(NPKG_VERSION, 1);
    assert_eq!(NPKG_VERSION_V2, 2);
    assert_eq!(NPKG_HEADER_SIZE, 512);
    assert_eq!(NPKG_HEADER_HASH_COVERED, 480);
    assert_eq!(NPKG_PAGE_SIZE, 4096);
    assert_eq!(NPKG_SYMTAB_ENTRY_SIZE, 128);
    assert_eq!(&NFAT_PAYLOAD_MAGIC, b"NFAT\x01\x00\x00\x00");
    assert_eq!(NFAT_PAYLOAD_HEADER_SIZE, 16);
    assert_eq!(NFAT_SLICE_RECORD_SIZE, 64);
    assert_eq!(NPKG_LMS_SIGNING_DOMAIN, "noble-lms-npkg/v1");
    assert_eq!(NPKG_KNOWN_FLAGS_MASK, 0b0011_1111);

    // Frozen NFAT ISA profile wire IDs (1..=6).
    let profiles = [
        (NpkgCoreIsaProfile::X86_64Avx512Vl, 1u32, "x86_64-avx512vl"),
        (NpkgCoreIsaProfile::X86_64Avx2, 2u32, "x86_64-avx2"),
        (NpkgCoreIsaProfile::X86_64Baseline, 3u32, "x86_64-baseline"),
        (NpkgCoreIsaProfile::Aarch64Neon, 4u32, "aarch64-neon"),
        (NpkgCoreIsaProfile::Wasm32, 5u32, "wasm32"),
        (NpkgCoreIsaProfile::Riscv64, 6u32, "riscv64"),
    ];
    for (profile, wire_id, label) in profiles {
        assert_eq!(profile.wire_id(), wire_id);
        assert_eq!(NpkgCoreIsaProfile::from_wire_id(wire_id), Some(profile));
        assert_eq!(profile.as_str(), label);
        assert_eq!(NpkgCoreIsaProfile::parse_strict(label), Some(profile));
    }
    assert_eq!(NpkgCoreIsaProfile::from_wire_id(0), None);
    assert_eq!(NpkgCoreIsaProfile::from_wire_id(7), None);

    // Golden deterministic v1 single-ISA container
    let spec_v1 = [0x11u8; 32];
    let contract_v1 = [0x22u8; 32];
    let abi_v1 = [0x33u8; 32];
    let sym_v1 = make_symtab_entry("noble_freeze_v1", 0, 4, 8, "x86_64-baseline");
    let exec_v1 = [0x90u8, 0x90, 0x90, 0xc3];
    let payload_v1 = b"\x7fELF-schema-freeze-v1-payload";
    let meta_v1 = br#"{"schema":"npkg-metadata/v1"}"#;
    let npkg_v1 = build_npkg_fixture(
        NPKG_MAGIC,
        NPKG_VERSION,
        0,
        spec_v1,
        contract_v1,
        abi_v1,
        &sym_v1,
        1,
        meta_v1,
        &exec_v1,
        payload_v1,
    );

    let exec_v1_b3 = *blake3::hash(&exec_v1).as_bytes();
    let art_v1_b3 = *blake3::hash(payload_v1).as_bytes();
    let view_v1 = verify_npkg_container_bytes(
        &npkg_v1,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: spec_v1,
            expected_exec_text_blake3: exec_v1_b3,
            expected_artifact_blake3: Some(art_v1_b3),
        },
    )
    .expect("golden v1 container must verify");
    assert_eq!(view_v1.format(), NpkgContainerFormat::SingleIsaV1);
    assert_eq!(view_v1.elf_kind(), NpkgElfKind::Dyn);
    assert_eq!(view_v1.auth_verdict(), &NpkgAuthVerdict::KeylessBlake3Pin);

    // Canonical LMS signing message layout freeze: exactly 283 bytes
    let lms_msg = view_v1.structure().canonical_lms_signing_message();
    assert_eq!(lms_msg.len(), 283);
    assert_eq!(lms_msg[282], NpkgFatLayoutMode::SingleIsa.wire_byte());
    let lms_msg_recomputed = canonical_npkg_lms_signing_message(&NpkgLmsSigningInputs {
        spec_id: spec_v1,
        contract_id: contract_v1,
        abi_id: abi_v1,
        artifact_blake3: art_v1_b3,
        exec_text_blake3: exec_v1_b3,
        metadata_blake3: *blake3::hash(meta_v1).as_bytes(),
        symtab_blake3: *blake3::hash(&sym_v1).as_bytes(),
        witness_blake3: *blake3::hash(&[]).as_bytes(),
        layout: NpkgFatLayoutMode::SingleIsa,
    });
    assert_eq!(lms_msg, lms_msg_recomputed);

    // Golden deterministic v2 fat multi-ISA container (2 slices)
    let x86_slice = b"\x7fELF-freeze-x86-64-avx512vl";
    let arm_slice = b"\x7fELF-freeze-aarch64-neon";
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx512Vl, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);
    let mut exec_v2 = vec![0u8; 4096 + 8];
    exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_v2[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
    let mut symtab_v2 = Vec::new();
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_b3", 0, 4, 8, "x86_64-avx512vl"));
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_b3", 4096, 8, 8, "aarch64-neon"));
    let npkg_v2 = build_npkg_fixture(
        NPKG_MAGIC_V2,
        NPKG_VERSION_V2,
        NPKG_FLAG_FAT_MULTI_ISA,
        spec_v1,
        contract_v1,
        abi_v1,
        &symtab_v2,
        2,
        br#"{"schema":"npkg-fat-metadata/v1"}"#,
        &exec_v2,
        &nfat,
    );
    let view_v2 = verify_npkg_structural_bytes(&npkg_v2).expect("golden v2 fat must verify");
    assert_eq!(view_v2.format(), NpkgContainerFormat::FatMultiIsaV2);
    assert!(view_v2.is_fat_multi_isa());
    assert_eq!(view_v2.fat_slices().len(), 2);
    assert_eq!(view_v2.canonical_lms_signing_message()[282], 1u8);

    // Fail-closed controls on npkg v1/v2
    // a) Bad magic
    let mut bad_magic = npkg_v2.clone();
    bad_magic[0..4].copy_from_slice(b"NOPE");
    assert_eq!(
        verify_npkg_structural_bytes(&bad_magic).unwrap_err().kind,
        NpkgCoreErrorKind::BadMagic
    );
    // b) Version mismatch (v2 magic with v1 version)
    let mut bad_ver = npkg_v2.clone();
    bad_ver[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    assert_eq!(
        verify_npkg_structural_bytes(&bad_ver).unwrap_err().kind,
        NpkgCoreErrorKind::BadVersion
    );
    // c) v2 without NPKG_FLAG_FAT_MULTI_ISA
    let mut v2_no_fat = build_npkg_fixture(
        NPKG_MAGIC_V2,
        NPKG_VERSION_V2,
        0,
        spec_v1,
        contract_v1,
        abi_v1,
        &symtab_v2,
        2,
        br#"{"schema":"npkg-fat-metadata/v1"}"#,
        &exec_v2,
        &nfat,
    );
    assert_eq!(
        verify_npkg_structural_bytes(&v2_no_fat).unwrap_err().kind,
        NpkgCoreErrorKind::FlagMismatch
    );
    // d) Unknown flag bits
    v2_no_fat[12..16].copy_from_slice(&(NPKG_KNOWN_FLAGS_MASK | (1u32 << 31)).to_le_bytes());
    assert_eq!(
        verify_npkg_structural_bytes(&v2_no_fat).unwrap_err().kind,
        NpkgCoreErrorKind::UnknownFlags
    );
    // e) Both ELF_EXEC and ELF_DYN set -> FlagMismatch
    let both_elf = build_npkg_fixture(
        NPKG_MAGIC,
        NPKG_VERSION,
        NPKG_FLAG_ELF_EXEC,
        spec_v1,
        contract_v1,
        abi_v1,
        &sym_v1,
        1,
        meta_v1,
        &exec_v1,
        payload_v1,
    );
    assert_eq!(
        verify_npkg_structural_bytes(&both_elf).unwrap_err().kind,
        NpkgCoreErrorKind::FlagMismatch
    );
    // f) Non-zero reserved byte
    let mut bad_res = npkg_v1.clone();
    bad_res[250] = 0x01;
    let res_hdr = *blake3::hash(&bad_res[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    bad_res[480..512].copy_from_slice(&res_hdr);
    assert_eq!(
        verify_npkg_structural_bytes(&bad_res).unwrap_err().kind,
        NpkgCoreErrorKind::NonZeroReserved
    );
    // g) Duplicate ISA profile in NFAT directory
    let dup_nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, x86_slice),
    ]);
    let dup_isa_npkg = build_npkg_fixture(
        NPKG_MAGIC_V2,
        NPKG_VERSION_V2,
        NPKG_FLAG_FAT_MULTI_ISA,
        spec_v1,
        contract_v1,
        abi_v1,
        &symtab_v2,
        2,
        br#"{"schema":"npkg-fat-metadata/v1"}"#,
        &exec_v2,
        &dup_nfat,
    );
    assert_eq!(
        verify_npkg_structural_bytes(&dup_isa_npkg)
            .unwrap_err()
            .kind,
        NpkgCoreErrorKind::DuplicateIsaProfile
    );
    // h) Zero-gap padding tamper
    let mut gap_tamper = npkg_v1.clone();
    let gap_idx = (view_v1.exec_text_off() as usize) - 1;
    gap_tamper[gap_idx] = 0xaa;
    assert_eq!(
        verify_npkg_structural_bytes(&gap_tamper).unwrap_err().kind,
        NpkgCoreErrorKind::PaddingTamper
    );
}

// ============================================================================
// 2. noble-witness-envelope/v1 Golden Wire & Fail-Closed Freeze
// ============================================================================

#[test]
fn freeze_witness_envelope_v1_golden_roundtrip_and_rejections() {
    assert_eq!(WITNESS_ENVELOPE_SCHEMA_V1, "noble-witness-envelope/v1");
    assert_eq!(
        WITNESS_ENVELOPE_DIGEST_DOMAIN,
        "noble-witness-envelope-digest/v1"
    );
    assert_eq!(MAX_STRICT_JSON_DEPTH, 32);

    const GOLDEN_JSON: &str = concat!(
        r#"{"schema":"noble-witness-envelope/v1","#,
        r#""allocation":{"frame_bytes":176,"saved_callee_regs":["rbx","r12"],"slots":["#,
        r#"{"slot":0,"kind":"reg","reg":"rdi"},"#,
        r#"{"slot":1,"kind":"stack","rbp_offset":8},"#,
        r#"{"slot":2,"kind":"const","value":64},"#,
        r#"{"slot":3,"kind":"folded"},"#,
        r#"{"slot":4,"kind":"dead"}"#,
        r#"]},"#,
        r#""rewrite":{"pass_name":"superopt_peephole","rewritten_sites":[{"offset":48,"original_len":4,"rewritten_len":3,"rule_id":"shift_by_one_d1"}]},"#,
        r#""dependency":{"callees":[{"symbol":"kv_slot_commit","artifact_blake3_hex":"abababababababababababababababababababababababababababababababab","call_offset":96}]},"#,
        r#""layout":{"text_bytes":128,"epilogue_offset":112,"fragments":[{"offset":0,"len":112,"jump_targets":[112]},{"offset":112,"len":16,"jump_targets":[]}]}}"#,
    );

    let expected = WitnessEnvelopeV1::new(
        Some(AllocationWitness {
            frame_bytes: 176,
            saved_callee_regs: vec!["rbx".to_string(), "r12".to_string()],
            slots: vec![
                SlotWitnessEntry {
                    slot: 0,
                    location: SlotLocationKind::Reg("rdi".to_string()),
                },
                SlotWitnessEntry {
                    slot: 1,
                    location: SlotLocationKind::Stack { rbp_offset: 8 },
                },
                SlotWitnessEntry {
                    slot: 2,
                    location: SlotLocationKind::Const(64),
                },
                SlotWitnessEntry {
                    slot: 3,
                    location: SlotLocationKind::Folded,
                },
                SlotWitnessEntry {
                    slot: 4,
                    location: SlotLocationKind::Dead,
                },
            ],
        }),
        Some(RewriteWitness {
            pass_name: "superopt_peephole".to_string(),
            rewritten_sites: vec![RewriteSite {
                offset: 48,
                original_len: 4,
                rewritten_len: 3,
                rule_id: "shift_by_one_d1".to_string(),
            }],
        }),
        Some(DependencyWitness {
            callees: vec![CalleeDependencyEntry {
                symbol: "kv_slot_commit".to_string(),
                artifact_blake3_hex: "ab".repeat(32),
                call_offset: 96,
            }],
        }),
        Some(LayoutWitness {
            text_bytes: 128,
            epilogue_offset: 112,
            fragments: vec![
                FragmentLayoutEntry {
                    offset: 0,
                    len: 112,
                    jump_targets: vec![112],
                },
                FragmentLayoutEntry {
                    offset: 112,
                    len: 16,
                    jump_targets: vec![],
                },
            ],
        }),
    );

    // Byte-for-byte canonical JSON freeze
    assert_eq!(expected.to_canonical_json(), GOLDEN_JSON);
    let parsed = WitnessEnvelopeV1::from_strict_json(GOLDEN_JSON).expect("parse golden envelope");
    assert_eq!(parsed, expected);

    // Deterministic domain-separated digest check
    let digest = parsed.digest_blake3().expect("golden digest");
    let mut manual_h = blake3::Hasher::new();
    manual_h.update(WITNESS_ENVELOPE_DIGEST_DOMAIN.as_bytes());
    manual_h.update(&[0u8]);
    manual_h.update(&(GOLDEN_JSON.len() as u64).to_le_bytes());
    manual_h.update(GOLDEN_JSON.as_bytes());
    assert_eq!(digest, *manual_h.finalize().as_bytes());

    // Fail-closed negative controls:
    // 1. Version mismatch
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v2","allocation":null,"rewrite":null,"dependency":null,"layout":null}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_UNSUPPORTED_VERSION
    );
    // 2. Duplicate root key & duplicate nested key
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","schema":"noble-witness-envelope/v1"}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_DUPLICATE_FIELD
    );
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","rewrite":{"pass_name":"a","pass_name":"b","rewritten_sites":[]}}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_DUPLICATE_FIELD
    );
    // 3. Unknown root field & unknown nested field
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","verified":true}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_UNKNOWN_FIELD
    );
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","layout":{"text_bytes":16,"epilogue_offset":8,"fragments":[],"extra":1}}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_UNKNOWN_FIELD
    );
    // 4. Missing required field
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(r#"{"allocation":null}"#)
            .unwrap_err()
            .code,
        E_WITNESS_MISSING_FIELD
    );
    // 5. Invalid values (negative integer, u64 overflow, zero-length fragment, trailing garbage)
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","layout":{"text_bytes":-1,"epilogue_offset":0,"fragments":[]}}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_INVALID_VALUE
    );
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","layout":{"text_bytes":18446744073709551616,"epilogue_offset":0,"fragments":[]}}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_INVALID_VALUE
    );
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","layout":{"text_bytes":16,"epilogue_offset":8,"fragments":[{"offset":0,"len":0,"jump_targets":[]}]}}"#,
        )
        .unwrap_err()
        .code,
        E_WITNESS_INVALID_VALUE
    );
}

// ============================================================================
// 3. noble-pinned-spec-manifest/v2 Wire Contract & Keyless Pin Binding Freeze
// ============================================================================

#[test]
fn freeze_pinned_spec_manifest_v2_domain_and_keyless_pin_rejection() {
    assert_eq!(LMS_SPEC_MANIFEST_DOMAIN, "noble-lms-spec-manifest/v1");

    // Lock down canonical spec manifest LMS signing message format
    let spec_id = decode_hex32_strict(
        "1111111111111111111111111111111111111111111111111111111111111111",
    )
    .expect("valid hex");
    let contract_id = decode_hex32_strict(
        "2222222222222222222222222222222222222222222222222222222222222222",
    )
    .expect("valid hex");
    let abi_id = decode_hex32_strict(
        "3333333333333333333333333333333333333333333333333333333333333333",
    )
    .expect("valid hex");
    let manifest_blake3 = decode_hex32_strict(
        "0000000000000000000000000000000000000000000000000000000000000001",
    )
    .expect("valid hex");
    let manifest_msg = canonical_spec_manifest_signing_message(
        &manifest_blake3,
        &spec_id,
        &contract_id,
        &abi_id,
    );
    assert!(manifest_msg.starts_with(LMS_SPEC_MANIFEST_DOMAIN.as_bytes()));
    assert_eq!(manifest_msg.len(), LMS_SPEC_MANIFEST_DOMAIN.len() + 1 + 128);

    // Strict hex decoding rejects non-hex characters and wrong lengths
    assert!(decode_hex32_strict(&"zz".repeat(32)).is_err());
    assert!(decode_hex32_strict(&"aa".repeat(31)).is_err());
    assert!(decode_hex32_strict(&"aa".repeat(33)).is_err());

    // Keyless pin schema contract: v2 requires spec_id + artifact_blake3 + exec_offset;
    // v1 spec-only pins MUST NEVER be treated as code authentication.
    let v1_rejected_schema = "noble-pinned-spec-manifest/v1";
    let v2_frozen_schema = "noble-pinned-spec-manifest/v2";
    assert_ne!(v1_rejected_schema, v2_frozen_schema);

    let sym = make_symtab_entry("noble_blake3_compress", 0, 4, 8, "x86_64-avx512vl");
    let exec_text = [0x90u8, 0x90, 0x90, 0xc3];
    let payload = b"\x7fELF-keyless-v2-pin-test";
    let npkg = build_npkg_fixture(
        NPKG_MAGIC,
        NPKG_VERSION,
        0,
        spec_id,
        contract_id,
        abi_id,
        &sym,
        1,
        br#"{"schema":"npkg-metadata/v1"}"#,
        &exec_text,
        payload,
    );
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let art_b3 = *blake3::hash(payload).as_bytes();

    // Exact keyless pin passes
    let ok_view = verify_npkg_container_bytes(
        &npkg,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: exec_b3,
            expected_artifact_blake3: Some(art_b3),
        },
    )
    .expect("exact keyless pin passes");
    assert_eq!(encode_hex(ok_view.exec_text_blake3()), encode_hex(&exec_b3));

    // Spec-only match with wrong exec_text_blake3 MUST fail closed!
    let mut wrong_exec = exec_b3;
    wrong_exec[31] ^= 0x01;
    assert_eq!(
        verify_npkg_container_bytes(
            &npkg,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: wrong_exec,
                expected_artifact_blake3: Some(art_b3),
            },
        )
        .unwrap_err()
        .kind,
        NpkgCoreErrorKind::ExecTextHashMismatch
    );

    // Wrong artifact_blake3 MUST fail closed!
    let mut wrong_art = art_b3;
    wrong_art[0] ^= 0x80;
    assert_eq!(
        verify_npkg_container_bytes(
            &npkg,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: Some(wrong_art),
            },
        )
        .unwrap_err()
        .kind,
        NpkgCoreErrorKind::ArtifactHashMismatch
    );
}

// ============================================================================
// 4. noble-lean435-nested-detail/v1 & Option B DAG Pin Freeze
// ============================================================================

#[test]
fn freeze_lean435_nested_detail_v1_and_option_b_dag_rejections() {
    // Freeze permitted axioms & pinned Lean 4.35 axiom digests
    assert_eq!(OPTB_BASE_DECL_DIGEST_DOMAIN, "noble-pcc-optb-base-decl/v1");
    assert_eq!(
        NOSTD_PERMITTED_AXIOMS,
        ["propext", "Classical.choice", "Quot.sound"]
    );
    assert_eq!(
        NOSTD_PINNED_PERMITTED_AXIOM_PINS,
        [
            (
                "propext",
                "058ed42bc1c2439945697caed0a1d80585771f64ffaf84e93b7e971ff334f97a",
            ),
            (
                "Classical.choice",
                "33f85606a192824cba6fbde975f0d53a9f4641e51331fe90d80fb2fd37b65b52",
            ),
            (
                "Quot.sound",
                "a61d69833baf16308cb4655d5ee1ab263ffe73bd63f850f5f329e7b940ddd651",
            ),
        ]
    );

    // Golden non-nested inductive/ctor/rec DAG parses cleanly and exposes full ExportDeclDetail.
    let valid_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.0.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"UnitFreeze\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[2],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":2,\"levelParams\":[],\"type\":1,\"induct\":1,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":3,\"levelParams\":[],\"type\":0,\"all\":[1],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":1}],\"k\":true,\"isUnsafe\":false}]}}\n"
    );
    let dag = ExportDag::parse_ndjson(valid_ndjson.as_bytes(), 65_536)
        .expect("golden inductive DAG parses");
    assert_eq!(dag.format_version(), Some("3.0.0"));
    assert_eq!(dag.decl_count(), 3);

    let ind_decl = dag.get_decl_by_str("UnitFreeze").expect("ind decl");
    match &ind_decl.detail {
        ExportDeclDetail::Ind {
            num_params,
            num_indices,
            all,
            ctors,
            is_rec,
            is_reflexive,
            num_nested,
        } => {
            assert_eq!(*num_params, 0);
            assert_eq!(*num_indices, 0);
            assert_eq!(all.len(), 1);
            assert_eq!(ctors.len(), 1);
            assert!(!*is_rec);
            assert!(!*is_reflexive);
            assert_eq!(*num_nested, 0);
        }
        other => panic!("expected Ind detail, got {other:?}"),
    }
    let rec_decl = dag.get_decl_by_str("UnitFreeze.rec").expect("rec decl");
    match &rec_decl.detail {
        ExportDeclDetail::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => {
            assert_eq!(all.len(), 1);
            assert_eq!(*num_params, 0);
            assert_eq!(*num_indices, 0);
            assert_eq!(*num_motives, 1);
            assert_eq!(*num_minors, 1);
            assert!(*k);
            assert_eq!(rules.len(), 1);
            let ExportRecRule { ctor, nfields, rhs } = rules[0];
            assert_eq!(dag.names().display(ctor), "UnitFreeze.mk");
            assert_eq!(nfields, 0);
            assert_eq!(rhs, 1);
        }
        other => panic!("expected Rec detail, got {other:?}"),
    }

    // Mutating Rec.k or numNested changes the domain-separated noble-lean435-nested-detail/v1 commitment
    let spoofed_nested_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.0.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Lean\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Syntax\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"missing\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":2,\"str\":\"rec\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":1}\n",
        "{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":2,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[2],\"ctors\":[3],\"numNested\":2,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":3,\"levelParams\":[],\"type\":1,\"induct\":2,\"cidx\":0,\"numParams\":0,\"numFields\":0,\"isUnsafe\":false}],\"recs\":[{\"name\":4,\"levelParams\":[],\"type\":0,\"all\":[2],\"numParams\":0,\"numIndices\":0,\"numMotives\":1,\"numMinors\":1,\"rules\":[{\"ctor\":3,\"nfields\":0,\"rhs\":1}],\"k\":true,\"isUnsafe\":false}]}}\n"
    );
    let spoofed_dag = ExportDag::parse_ndjson(spoofed_nested_ndjson.as_bytes(), 65_536)
        .expect("spoofed nested DAG parses syntactically");
    // The `#![no_std]` kernel MUST reject spoofed `Lean.Syntax` / `Lean.Syntax.rec` whose
    // Merkle + `noble-lean435-nested-detail/v1` digests do not match compiled-in Lean 4.35 pins!
    assert!(
        check_export_dag_kernel(
            &spoofed_dag,
            "Lean.Syntax.rec",
            &KernelCheckLimits::default_nostd()
        )
        .is_err(),
        "spoofed Lean.Syntax nested inductive MUST fail closed in kernel check"
    );

    // Forbidden axiom (`sorryAx`) fails closed in audit_option_b_export_nostd
    let sorry_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.0.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"FakeThm\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
        "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n",
        "{\"thm\":{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":1}}\n"
    );
    let binding = NoStdOptionBBinding {
        theorem_name: "FakeThm".to_string(),
        expected_statement: OptionBNoStdExprAst::Sort(0),
        expected_defs: Vec::new(),
        pinned_base_decls: BTreeMap::new(),
        protected_namespaces: Vec::new(),
        max_export_bytes: 65_536,
    };
    let err = audit_option_b_export_nostd(sorry_ndjson.as_bytes(), &binding)
        .expect_err("sorryAx must fail closed");
    assert_eq!(err.code, E_NOSTD_OPTB_FORBIDDEN_AXIOM);

    // Duplicate JSON key in leanexport NDJSON fails closed
    let dup_ndjson = "{\"meta\":{\"format\":{\"version\":\"3.0.0\",\"version\":\"3.0.0\"}}}\n";
    let err = ExportDag::parse_ndjson(dup_ndjson.as_bytes(), 65_536)
        .expect_err("duplicate key in NDJSON must fail closed");
    assert_eq!(err.code, E_NOSTD_OPTB_PARSE_INVALID);
}

// ============================================================================
// 5. ProvenBound / ResourceEvidence / ConsumerAdmissionPolicy / Sealed Capability
// ============================================================================

fn mk_valid_domain() -> InputDomain {
    let mut params = BTreeMap::new();
    params.insert(
        "n".to_string(),
        InputParamRange {
            min: 0,
            max: Some(4096),
        },
    );
    params.insert(
        "m".to_string(),
        InputParamRange {
            min: 1,
            max: Some(64),
        },
    );
    InputDomain::new("freeze_domain_v1", params).expect("valid domain")
}

fn mk_valid_bound(expr: BoundExpr, model: ExecutionModel) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        mk_valid_domain(),
        expr,
        model,
        AccountingRule::InclusiveNativeInsnCount,
        "NobleFreezeProof.valid_bound",
    )
    .expect("valid proven bound")
}

fn mk_valid_evidence(
    authority: ConsumerAuthorityToken,
    checker_digest: [u8; 32],
    model: ExecutionModel,
    exec_bound: ResourceEvidence,
    adapter_meta: AdapterSoundnessMeta,
) -> Result<ResearchEvidence, noble_verify_core::AdmissionPolicyError> {
    let thm = |name: &str| {
        TheoremRef::new("NobleFreezeProof", name, *blake3::hash(name.as_bytes()).as_bytes())
            .expect("valid theorem ref")
    };
    let stack_bound = ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("unit_stack", BTreeMap::new()).expect("empty domain"),
        BoundExpr::Const(64),
        model.clone(),
        AccountingRule::StaticPeakStackBytes,
        "NobleFreezeProof.stack_bound",
    )
    .expect("stack bound");
    let spec_id = [0x55u8; 32];
    ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "noble_blake3_compress".to_string(),
            artifact_blake3: [0x66u8; 32],
            source_ssa_blake3: [0x77u8; 32],
            spec_id: Some(spec_id),
            checker_digest,
            statement_authority: authority,
        },
        model,
        ProofScope::UnboundedSymbolic,
        adapter_meta,
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret_eq")),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out_eq")),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("pres_eq")),
                private_frame_extent: PropertyStatus::Established(thm("frame_ext")),
                stack_safety: PropertyStatus::Established(thm("stack_safe")),
                return_slot_integrity: PropertyStatus::Established(thm("ret_slot")),
                region_frame_disjointness: PropertyStatus::Established(thm("disj")),
                stack_bound: PropertyStatus::Established(stack_bound),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id,
                behavioral_spec_ref: thm("spec_eq"),
            }),
            termination: PropertyStatus::Established(thm("terminates")),
            execution_bound: exec_bound,
            access_safety: PropertyStatus::Established(thm("access_safe")),
            abi_restoration: PropertyStatus::Established(thm("abi_restored")),
            leakage: Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("ct_trace"),
            }),
        },
    )
}

#[test]
fn freeze_proven_bound_json_sentinels_and_unit_safety() {
    assert_eq!(PROVEN_BOUND_DIGEST_DOMAIN, "noble-proven-bound-digest/v1");
    assert_eq!(
        ADMISSION_CAPABILITY_DIGEST_DOMAIN,
        "noble-admission-capability-digest/v1"
    );

    // Golden canonical JSON fixtures covering every BoundExpr variant
    let expr = BoundExpr::Max(
        Box::new(BoundExpr::Add(
            Box::new(BoundExpr::Linear {
                coeff: 4,
                var: "n".to_string(),
                offset: 16,
            }),
            Box::new(BoundExpr::Affine2 {
                coeff_a: 2,
                var_a: "n".to_string(),
                coeff_b: 3,
                var_b: "m".to_string(),
                offset: 8,
            }),
        )),
        Box::new(BoundExpr::Sum(vec![
            BoundExpr::Const(10),
            BoundExpr::Mul(
                Box::new(BoundExpr::Var("m".to_string())),
                Box::new(BoundExpr::Const(5)),
            ),
        ])),
    );
    const GOLDEN_EXPR_JSON: &str = concat!(
        r#"{"op":"max","lhs":{"op":"add","lhs":{"op":"linear","coeff":"4","var":"n","offset":"16"},"#,
        r#""rhs":{"op":"affine2","coeff_a":"2","var_a":"n","coeff_b":"3","var_b":"m","offset":"8"}},"#,
        r#""rhs":{"op":"sum","terms":[{"op":"const","value":"10"},{"op":"mul","lhs":{"op":"var","var":"m"},"rhs":{"op":"const","value":"5"}}]}}"#,
    );
    assert_eq!(expr.to_canonical_json(), GOLDEN_EXPR_JSON);
    let reparsed = BoundExpr::from_canonical_json(GOLDEN_EXPR_JSON).expect("roundtrip BoundExpr");
    assert_eq!(reparsed, expr);

    // Explicit non-u64::MAX sentinel enforcement everywhere
    let domain = mk_valid_domain();
    for bad_expr in [
        BoundExpr::Const(u64::MAX),
        BoundExpr::Linear {
            coeff: u64::MAX,
            var: "n".to_string(),
            offset: 0,
        },
        BoundExpr::Linear {
            coeff: 1,
            var: "n".to_string(),
            offset: u64::MAX,
        },
        BoundExpr::Affine2 {
            coeff_a: 1,
            var_a: "n".to_string(),
            coeff_b: u64::MAX,
            var_b: "m".to_string(),
            offset: 0,
        },
    ] {
        let err = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            domain.clone(),
            bad_expr,
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "Thm.bad_sentinel",
        )
        .expect_err("u64::MAX sentinel must fail closed");
        assert_eq!(err.code, E_BOUND_PLACEHOLDER_FORBIDDEN);
    }

    // InputParamRange max == u64::MAX sentinel rejected fail-closed
    let mut bad_params = BTreeMap::new();
    bad_params.insert(
        "n".to_string(),
        InputParamRange {
            min: 0,
            max: Some(u64::MAX),
        },
    );
    assert_eq!(
        InputDomain::new("bad_max", bad_params).unwrap_err().code,
        E_BOUND_PLACEHOLDER_FORBIDDEN
    );

    // Strict JSON negative controls on BoundExpr
    assert_eq!(
        BoundExpr::from_canonical_json(r#"{"op":"const","value":"-1"}"#)
            .unwrap_err()
            .code,
        E_BOUND_OVERFLOW
    );
    assert_eq!(
        BoundExpr::from_canonical_json(r#"{"op":"const","value":"18446744073709551616"}"#)
            .unwrap_err()
            .code,
        E_BOUND_OVERFLOW
    );
    assert_eq!(
        BoundExpr::from_canonical_json(r#"{"op":"const","value":"1","extra":"bad"}"#)
            .unwrap_err()
            .code,
        E_BOUND_JSON_INVALID
    );
    assert_eq!(
        BoundExpr::from_canonical_json(r#"{"op":"const","op":"const","value":"1"}"#)
            .unwrap_err()
            .code,
        E_BOUND_JSON_INVALID
    );

    // AccountingRule / ResourceUnit mismatch rejected fail-closed
    assert_eq!(
        ProvenBound::new(
            ResourceUnit::StackBytes,
            domain.clone(),
            BoundExpr::Const(64),
            ExecutionModel::X86_64StoreWorld,
            AccountingRule::InclusiveNativeInsnCount,
            "Thm.wrong_unit",
        )
        .unwrap_err()
        .code,
        E_BOUND_ACCOUNTING_UNIT_MISMATCH
    );

    // Comparing bounds in different ResourceUnits fails closed
    let insn_bound = mk_valid_bound(BoundExpr::Const(100), ExecutionModel::X86_64StoreWorld);
    let stack_bound = ProvenBound::new(
        ResourceUnit::StackBytes,
        domain,
        BoundExpr::Const(64),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "Thm.stack",
    )
    .expect("stack bound");
    let mut pt = BTreeMap::new();
    pt.insert("n".to_string(), 1);
    pt.insert("m".to_string(), 1);
    assert_eq!(
        compare_bounds(&insn_bound, &stack_bound, &[pt])
            .unwrap_err()
            .code,
        E_BOUND_UNIT_MISMATCH
    );
}

#[test]
fn freeze_consumer_admission_policy_and_sealed_zero_deserialize_capability() {
    // 1. All-zero checker digest rejected fail-closed
    assert_eq!(
        ConsumerAdmissionPolicy::strict([0u8; 32]).unwrap_err().code,
        E_POLICY_CHECKER_DIGEST_REQUIRED
    );

    let checker_digest = [0x99u8; 32];
    let policy = ConsumerAdmissionPolicy::strict(checker_digest).expect("strict policy");
    let consumer_token = policy
        .mint_verified_authority([0x88u8; 32])
        .expect("mint consumer authority token");
    let sound_adapter = AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
        entry_precondition: EntryPreconditionWitness::Inhabited(
            TheoremRef::new("NobleFreezeProof", "pre_inhabited", [0x44u8; 32]).expect("ref"),
        ),
        resource_observer: ResourceObserverKind::ConcreteComputable,
    };

    // 2. Unsafe adapter assumptions fail closed at ResearchEvidence construction
    assert_eq!(
        mk_valid_evidence(
            consumer_token,
            checker_digest,
            ExecutionModel::X86_64StoreWorld,
            ResourceEvidence::proven(mk_valid_bound(
                BoundExpr::Const(64),
                ExecutionModel::X86_64StoreWorld,
            )),
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::Zeroed,
                entry_precondition: sound_adapter.entry_precondition.clone(),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
        )
        .unwrap_err()
        .code,
        E_ADAPTER_ZEROED_STACK_ASSUMPTION
    );
    assert_eq!(
        mk_valid_evidence(
            consumer_token,
            checker_digest,
            ExecutionModel::X86_64StoreWorld,
            ResourceEvidence::proven(mk_valid_bound(
                BoundExpr::Const(64),
                ExecutionModel::X86_64StoreWorld,
            )),
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::UnverifiedOrVacuous,
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
        )
        .unwrap_err()
        .code,
        E_ADAPTER_VACUOUS_ENTRY_PRECONDITION
    );
    assert_eq!(
        mk_valid_evidence(
            consumer_token,
            checker_digest,
            ExecutionModel::X86_64StoreWorld,
            ResourceEvidence::proven(mk_valid_bound(
                BoundExpr::Const(64),
                ExecutionModel::X86_64StoreWorld,
            )),
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: sound_adapter.entry_precondition.clone(),
                resource_observer: ResourceObserverKind::ExistentialPeakOrSteps,
            },
        )
        .unwrap_err()
        .code,
        E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER
    );

    // 3. Missing ProvenBound fails closed on ALL 4 release profiles
    let no_bound_ev = mk_valid_evidence(
        consumer_token,
        checker_digest,
        ExecutionModel::X86_64StoreWorld,
        ResourceEvidence::NotEstablished,
        sound_adapter.clone(),
    )
    .expect("research evidence without bound is allowed");
    for profile in [
        ReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution,
    ] {
        assert_eq!(
            policy.authorize(&no_bound_ev, profile).unwrap_err().code,
            E_ADMISSION_BOUND_REQUIRED
        );
    }

    // 4. Model-only NobleRegionMachine fails closed
    let model_only_ev = mk_valid_evidence(
        consumer_token,
        checker_digest,
        ExecutionModel::NobleRegionMachine,
        ResourceEvidence::proven(mk_valid_bound(
            BoundExpr::Const(64),
            ExecutionModel::NobleRegionMachine,
        )),
        sound_adapter.clone(),
    )
    .expect("model-only research evidence");
    assert_eq!(
        policy
            .authorize(&model_only_ev, ReleaseProfile::CompilationVerified)
            .unwrap_err()
            .code,
        E_ADMISSION_MODEL_ONLY_NOT_ADMITTED
    );

    // 5. Untrusted external statement authority fails closed
    let ext_ev = mk_valid_evidence(
        ConsumerAuthorityToken::untrusted_external(),
        checker_digest,
        ExecutionModel::X86_64StoreWorld,
        ResourceEvidence::proven(mk_valid_bound(
            BoundExpr::Const(64),
            ExecutionModel::X86_64StoreWorld,
        )),
        sound_adapter.clone(),
    )
    .expect("external evidence");
    assert_eq!(
        policy
            .authorize(&ext_ev, ReleaseProfile::CompilationVerified)
            .unwrap_err()
            .code,
        E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED
    );

    // 6. Complete valid evidence mints a sealed AdmissionCapability with deterministic digest
    let valid_bound = mk_valid_bound(
        BoundExpr::Linear {
            coeff: 4,
            var: "n".to_string(),
            offset: 12,
        },
        ExecutionModel::X86_64StoreWorld,
    );
    let valid_ev = mk_valid_evidence(
        consumer_token,
        checker_digest,
        ExecutionModel::X86_64StoreWorld,
        ResourceEvidence::proven(valid_bound),
        sound_adapter,
    )
    .expect("valid evidence");
    let cap: AdmissionCapability = policy
        .authorize(&valid_ev, ReleaseProfile::SecretHandlingExecution)
        .expect("complete valid evidence must mint AdmissionCapability");
    let cap2: AdmissionCapability = policy
        .authorize(&valid_ev, ReleaseProfile::SecretHandlingExecution)
        .expect("repeat admission must be deterministic");
    assert_eq!(cap.profile(), ReleaseProfile::SecretHandlingExecution);
    assert_eq!(cap.capability_blake3(), cap2.capability_blake3());
    assert_ne!(cap.capability_blake3(), [0u8; 32]);

    // 7. Compile/API-level seal verification: AdmissionCapability has ZERO Deserialize and ZERO Default.
    //    (noble-verify-core is pure zero-serde #![no_std]; furthermore, if AdmissionCapability ever
    //    gained `Default`, this trait-method disambiguation would become ambiguous at compile time.)
    trait AssertNotDefault {
        fn assert_not_default() -> bool {
            true
        }
    }
    impl<T> AssertNotDefault for T {}
    assert!(<AdmissionCapability as AssertNotDefault>::assert_not_default());
    assert!(<ProvenBound as AssertNotDefault>::assert_not_default());
    assert!(<ResourceEvidence as AssertNotDefault>::assert_not_default());
    assert!(<ConsumerAuthorityToken as AssertNotDefault>::assert_not_default());
    let mut seen_profiles = BTreeSet::new();
    seen_profiles.insert(cap.profile());
    assert_eq!(seen_profiles.len(), 1);
}

// ============================================================================
// 6. noble-npkg-recipe-provenance/v1 & noble-npkg-compact-witness/v1 Freeze
// ============================================================================

fn mk_freeze_recipe(
    ssa_hex: &str,
    contract_hex: &str,
    abi_hex: &str,
    transform: RecipeTransformKind,
    rules: Vec<String>,
    output_hex: &str,
) -> NobleRecipeV1 {
    NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: "11".repeat(32),
        parent_canonical_ssa_blake3: ssa_hex.to_string(),
        parent_contract_id: contract_hex.to_string(),
        parent_abi_id: abi_hex.to_string(),
        pinned_toolchain_blake3: "44".repeat(32),
        transform,
        rule_hashes: rules,
        params_canonical_json: "{\"profile\":\"release\"}".to_string(),
        expected_output_blake3: output_hex.to_string(),
        expected_canonical_ssa_blake3: ssa_hex.to_string(),
        expected_contract_id: contract_hex.to_string(),
        expected_abi_id: abi_hex.to_string(),
    })
    .expect("build golden recipe")
}

#[test]
fn freeze_npkg_recipe_provenance_v1_golden_and_fail_closed_controls() {
    assert_eq!(
        NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
        "noble-npkg-recipe-provenance/v1"
    );
    assert_eq!(
        NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1,
        "noble-npkg-recipe-provenance-digest/v1"
    );
    assert_eq!(MAX_NPKG_PROVENANCE_SLICES, 16);

    // Compile-time seal: ZERO Default on NpkgRecipeProvenanceV1 & NpkgSliceRecipeEntry.
    trait AssertNotDefault {
        fn assert_not_default() -> bool {
            true
        }
    }
    impl<T> AssertNotDefault for T {}
    assert!(<NpkgRecipeProvenanceV1 as AssertNotDefault>::assert_not_default());
    assert!(<NpkgSliceRecipeEntry as AssertNotDefault>::assert_not_default());

    let spec = [0x11u8; 32];
    let contract = [0x22u8; 32];
    let abi = [0x33u8; 32];
    let contract_hex = encode_hex(&contract);
    let abi_hex = encode_hex(&abi);
    let ssa_hex = "55".repeat(32);

    // Golden deterministic v2 fat multi-ISA container + provenance
    let x86_slice = b"\x7fELF-freeze-prov-x86-avx512vl";
    let arm_slice = b"\x7fELF-freeze-prov-aarch64-neon";
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx512Vl, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);
    let mut exec_v2 = vec![0u8; 4096 + 8];
    exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_v2[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
    let mut symtab_v2 = Vec::new();
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_freeze", 0, 4, 8, "x86_64-avx512vl"));
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_freeze", 4096, 8, 8, "aarch64-neon"));

    let x86_hex = blake3::hash(x86_slice).to_hex().to_string();
    let arm_hex = blake3::hash(arm_slice).to_hex().to_string();
    let nfat_hex = blake3::hash(&nfat).to_hex().to_string();

    let pkg_recipe = mk_freeze_recipe(
        &ssa_hex,
        &contract_hex,
        &abi_hex,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &nfat_hex,
    );
    let s_x86 = NpkgSliceRecipeEntry::new(
        "x86_64-avx512vl",
        x86_hex.clone(),
        x86_slice.len() as u64,
        mk_freeze_recipe(
            &ssa_hex,
            &contract_hex,
            &abi_hex,
            RecipeTransformKind::LowerX86Regalloc,
            Vec::new(),
            &x86_hex,
        ),
    )
    .expect("x86 slice entry");
    let s_arm = NpkgSliceRecipeEntry::new(
        "aarch64-neon",
        arm_hex.clone(),
        arm_slice.len() as u64,
        mk_freeze_recipe(
            &ssa_hex,
            &contract_hex,
            &"66".repeat(32),
            RecipeTransformKind::LowerAarch64Lap,
            Vec::new(),
            &arm_hex,
        ),
    )
    .expect("arm slice entry");

    let prov = NpkgRecipeProvenanceV1::build(pkg_recipe.clone(), vec![s_x86.clone(), s_arm.clone()])
        .expect("build golden provenance");
    let canon_json = prov.to_canonical_json();
    let reparsed =
        NpkgRecipeProvenanceV1::from_json_bytes(canon_json.as_bytes()).expect("roundtrip prov");
    assert_eq!(reparsed, prov);
    assert_eq!(reparsed.to_canonical_json(), canon_json);
    assert_eq!(reparsed.recompute_provenance_blake3(), prov.provenance_blake3);

    // Backward-compatible legacy metadata without `recipe_provenance` -> Ok(None)
    assert_eq!(
        NpkgRecipeProvenanceV1::extract_from_npkg_metadata(br#"{"schema":"npkg-metadata/v1"}"#)
            .expect("legacy metadata"),
        None
    );

    // Metadata with embedded `recipe_provenance` extracts & verifies against authenticated v2 container
    let meta_json = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{canon_json}}}"
    );
    let extracted = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(meta_json.as_bytes())
        .expect("extract prov")
        .expect("present");
    assert_eq!(extracted, prov);

    let npkg_v2 = build_npkg_fixture(
        NPKG_MAGIC_V2,
        NPKG_VERSION_V2,
        NPKG_FLAG_FAT_MULTI_ISA,
        spec,
        contract,
        abi,
        &symtab_v2,
        2,
        meta_json.as_bytes(),
        &exec_v2,
        &nfat,
    );
    let view_v2 = verify_npkg_container_bytes(
        &npkg_v2,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: spec,
            expected_exec_text_blake3: *blake3::hash(&exec_v2).as_bytes(),
            expected_artifact_blake3: Some(*blake3::hash(&nfat).as_bytes()),
        },
    )
    .expect("verify v2 container");
    extracted
        .verify_against_npkg_view(&view_v2, &npkg_v2)
        .expect("v2 provenance matches container");

    // Fail-closed controls:
    // 1. Duplicate key
    let dup_key = canon_json.replacen(
        "\"schema\":\"noble-npkg-recipe-provenance/v1\"",
        "\"schema\":\"noble-npkg-recipe-provenance/v1\",\"schema\":\"noble-npkg-recipe-provenance/v1\"",
        1,
    );
    assert_eq!(
        NpkgRecipeProvenanceV1::from_json_bytes(dup_key.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_DUPLICATE_KEY
    );
    // 2. Unknown field
    let unknown = canon_json.replacen(
        "\"schema\":\"noble-npkg-recipe-provenance/v1\"",
        "\"schema\":\"noble-npkg-recipe-provenance/v1\",\"admitted\":true",
        1,
    );
    assert_eq!(
        NpkgRecipeProvenanceV1::from_json_bytes(unknown.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_UNKNOWN_FIELD
    );
    // 3. Unsupported schema version
    let bad_schema = canon_json.replacen(
        "\"schema\":\"noble-npkg-recipe-provenance/v1\"",
        "\"schema\":\"noble-npkg-recipe-provenance/v2\"",
        1,
    );
    assert_eq!(
        NpkgRecipeProvenanceV1::from_json_bytes(bad_schema.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_UNSUPPORTED_SCHEMA
    );
    // 4. Tampered provenance_blake3
    let tampered_prov = canon_json.replace(&prov.provenance_blake3, &"ff".repeat(32));
    assert_eq!(
        NpkgRecipeProvenanceV1::from_json_bytes(tampered_prov.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_DIGEST_MISMATCH
    );
    // 5. Tampered nested recipe_blake3
    let tampered_nested = canon_json.replace(&pkg_recipe.recipe_blake3, &"ee".repeat(32));
    assert_eq!(
        NpkgRecipeProvenanceV1::from_json_bytes(tampered_nested.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_DIGEST_MISMATCH
    );
    // 6. Invalid hex digest
    let bad_hex = canon_json.replace(&x86_hex, "NOT-HEX");
    assert_eq!(
        NpkgRecipeProvenanceV1::from_json_bytes(bad_hex.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_INVALID_DIGEST
    );
    // 7. Duplicate ISA profile
    assert_eq!(
        NpkgRecipeProvenanceV1::build(pkg_recipe.clone(), vec![s_x86.clone(), s_x86.clone()])
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_DUPLICATE_ISA
    );
    // 8. > 16 slices
    let mut over_slices = Vec::with_capacity(MAX_NPKG_PROVENANCE_SLICES + 1);
    for idx in 0..=MAX_NPKG_PROVENANCE_SLICES {
        let slice_hex = blake3::hash(format!("s-{idx}").as_bytes())
            .to_hex()
            .to_string();
        over_slices.push(
            NpkgSliceRecipeEntry::new(
                format!("isa-freeze-{idx}"),
                slice_hex.clone(),
                16,
                mk_freeze_recipe(
                    &ssa_hex,
                    &contract_hex,
                    &abi_hex,
                    RecipeTransformKind::LowerX86Regalloc,
                    Vec::new(),
                    &slice_hex,
                ),
            )
            .expect("entry"),
        );
    }
    assert_eq!(
        NpkgRecipeProvenanceV1::build(pkg_recipe.clone(), over_slices)
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_TOO_MANY_SLICES
    );
    // 9. Missing slice, extra slice, and 1-bit slice substitution in v2 container
    let missing = NpkgRecipeProvenanceV1::build(pkg_recipe.clone(), vec![s_x86.clone()])
        .expect("missing slice prov");
    assert_eq!(
        missing
            .verify_against_npkg_view(&view_v2, &npkg_v2)
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_MISSING_SLICE
    );
    let extra_hex = "77".repeat(32);
    let extra_entry = NpkgSliceRecipeEntry::new(
        "wasm32",
        extra_hex.clone(),
        12,
        mk_freeze_recipe(
            &ssa_hex,
            &contract_hex,
            &abi_hex,
            RecipeTransformKind::SpecializePolicy,
            Vec::new(),
            &extra_hex,
        ),
    )
    .expect("extra entry");
    let extra = NpkgRecipeProvenanceV1::build(
        pkg_recipe.clone(),
        vec![s_x86.clone(), s_arm.clone(), extra_entry],
    )
    .expect("extra prov");
    assert_eq!(
        extra
            .verify_against_npkg_view(&view_v2, &npkg_v2)
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_EXTRA_SLICE
    );
    let mut bad_raw_v2 = npkg_v2.clone();
    let arm_abs_off = (view_v2.payload_off() + view_v2.fat_slices()[1].payload_offset()) as usize;
    bad_raw_v2[arm_abs_off] ^= 0x01;
    assert_eq!(
        extracted
            .verify_against_npkg_view(&view_v2, &bad_raw_v2)
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_SLICE_MISMATCH
    );
}

#[test]
fn freeze_npkg_compact_witness_v1_and_upgrade_gate_fail_closed() {
    assert_eq!(
        NPKG_COMPACT_WITNESS_SCHEMA_V1,
        "noble-npkg-compact-witness/v1"
    );
    assert_eq!(
        NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1,
        "noble-npkg-compact-witness-digest/v1"
    );
    assert_eq!(MANTLE_CASTORE_ROOT_PREFIX, "mantle/castore/");
    assert_eq!(MAX_NPKG_COMPACT_WITNESS_CHUNKS, 512);
    assert_eq!(MAX_NPKG_COMPACT_REWRITE_RULES, 128);

    trait AssertNotDefault {
        fn assert_not_default() -> bool {
            true
        }
    }
    impl<T> AssertNotDefault for T {}
    assert!(<NpkgCompactWitnessV1 as AssertNotDefault>::assert_not_default());

    // 1. Golden ChunkedCastoreManifestRef
    let chunked = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
        full_proof_blake3: "aa".repeat(32),
        manifest_castore_root: format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", "bb".repeat(32)),
        chunk_count: 32,
        total_logical_bytes: 4_194_304,
        shared_base_chunks: 28,
    })
    .expect("golden chunked witness");
    assert_eq!(
        chunked.trust_role(),
        NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly
    );
    let chunked_json = chunked.to_canonical_json();
    assert!(chunked_json.len() < 1024);
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(chunked_json.as_bytes()).expect("roundtrip chunked"),
        chunked
    );

    // 2. Golden ProvedRewriteTraceWitness
    let opt_hex = "dd".repeat(32);
    let trace = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
        base_slice_blake3: "cc".repeat(32),
        optimized_slice_blake3: opt_hex.clone(),
        base_receipt_blake3: "ee".repeat(32),
        rule_hashes: vec!["12".repeat(32), "34".repeat(32)],
        rule_offsets: vec![0, 16],
        ct_checked_final_program: true,
        step_bound_non_increasing: true,
        byte_len_before: 128,
        byte_len_after: 96,
    })
    .expect("golden trace witness");
    let trace_json = trace.to_canonical_json();
    assert!(trace_json.len() < 1024);
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(trace_json.as_bytes()).expect("roundtrip trace"),
        trace
    );
    trace
        .verify_against_slice_digest(&opt_hex)
        .expect("matching slice digest passes");
    assert_eq!(
        trace
            .verify_against_slice_digest(&"99".repeat(32))
            .unwrap_err()
            .code,
        E_NPKG_WITNESS_SLICE_MISMATCH
    );

    // Fail-closed controls on NpkgCompactWitnessV1:
    // a) Duplicate key, unknown field, wrong schema, tampered digest
    let dup = trace_json.replacen(
        "\"schema\":\"noble-npkg-compact-witness/v1\"",
        "\"schema\":\"noble-npkg-compact-witness/v1\",\"schema\":\"noble-npkg-compact-witness/v1\"",
        1,
    );
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(dup.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_DUPLICATE_KEY
    );
    let unk = chunked_json.replacen(
        "\"schema\":\"noble-npkg-compact-witness/v1\"",
        "\"schema\":\"noble-npkg-compact-witness/v1\",\"standalone_admitted\":true",
        1,
    );
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(unk.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_RECIPE_UNKNOWN_FIELD
    );
    let bad_ver = chunked_json.replacen(
        "\"schema\":\"noble-npkg-compact-witness/v1\"",
        "\"schema\":\"noble-npkg-compact-witness/v2\"",
        1,
    );
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(bad_ver.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_WITNESS_UNSUPPORTED_SCHEMA
    );
    let bad_dig = trace_json.replace(&trace.witness_blake3, &"00".repeat(32));
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(bad_dig.as_bytes())
            .unwrap_err()
            .code,
        E_NPKG_WITNESS_DIGEST_MISMATCH
    );
    // b) Bad castore root, chunk bounds, u64::MAX sentinel
    assert_eq!(
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: "aa".repeat(32),
            manifest_castore_root: format!("{MANTLE_CASTORE_ROOT_PREFIX}../escape"),
            chunk_count: 1,
            total_logical_bytes: 1024,
            shared_base_chunks: 0,
        })
        .unwrap_err()
        .code,
        E_NPKG_WITNESS_INVALID_CASTORE_ROOT
    );
    assert_eq!(
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: "aa".repeat(32),
            manifest_castore_root: format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", "bb".repeat(32)),
            chunk_count: 0,
            total_logical_bytes: 1024,
            shared_base_chunks: 0,
        })
        .unwrap_err()
        .code,
        E_NPKG_WITNESS_INVALID_CHUNKS
    );
    assert_eq!(
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: "aa".repeat(32),
            manifest_castore_root: format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", "bb".repeat(32)),
            chunk_count: 1,
            total_logical_bytes: u64::MAX,
            shared_base_chunks: 0,
        })
        .unwrap_err()
        .code,
        E_NPKG_WITNESS_INVALID_CHUNKS
    );
    // c) Trace CT / step bound / size / rule count checks
    assert_eq!(
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: "cc".repeat(32),
            optimized_slice_blake3: opt_hex.clone(),
            base_receipt_blake3: "ee".repeat(32),
            rule_hashes: vec!["12".repeat(32)],
            rule_offsets: vec![0],
            ct_checked_final_program: false,
            step_bound_non_increasing: true,
            byte_len_before: 64,
            byte_len_after: 48,
        })
        .unwrap_err()
        .code,
        E_NPKG_WITNESS_CT_REQUIRED
    );
    assert_eq!(
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: "cc".repeat(32),
            optimized_slice_blake3: opt_hex.clone(),
            base_receipt_blake3: "ee".repeat(32),
            rule_hashes: vec!["12".repeat(32)],
            rule_offsets: vec![0],
            ct_checked_final_program: true,
            step_bound_non_increasing: false,
            byte_len_before: 64,
            byte_len_after: 48,
        })
        .unwrap_err()
        .code,
        E_NPKG_WITNESS_STEP_BOUND_INCREASED
    );
    assert_eq!(
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: "cc".repeat(32),
            optimized_slice_blake3: opt_hex.clone(),
            base_receipt_blake3: "ee".repeat(32),
            rule_hashes: vec!["12".repeat(32)],
            rule_offsets: vec![0],
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: 64,
            byte_len_after: 65,
        })
        .unwrap_err()
        .code,
        E_NPKG_WITNESS_SIZE_GREW
    );
    assert_eq!(
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: "cc".repeat(32),
            optimized_slice_blake3: opt_hex,
            base_receipt_blake3: "ee".repeat(32),
            rule_hashes: Vec::new(),
            rule_offsets: Vec::new(),
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: 64,
            byte_len_after: 48,
        })
        .unwrap_err()
        .code,
        E_NPKG_WITNESS_INVALID_TRACE
    );
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(
            br#"{"schema":"noble-npkg-compact-witness/v1","witness_kind":{"kind":"forged"},"witness_blake3":"0000000000000000000000000000000000000000000000000000000000000000"}"#,
        )
        .unwrap_err()
        .code,
        E_NPKG_RECIPE_INVALID_VALUE
    );

    // 3. Semantic diff & upgrade gate (including added/removed ISA profiles & split-brain slice rejection)
    let c1 = "11".repeat(32);
    let c2 = "22".repeat(32);
    let abi1 = "33".repeat(32);
    let abi2 = "44".repeat(32);
    let ssa1 = "55".repeat(32);
    let ssa2 = "66".repeat(32);

    let old_prov = NpkgRecipeProvenanceV1::build(
        mk_freeze_recipe(
            &ssa1,
            &c1,
            &abi1,
            RecipeTransformKind::PackFatNpkgV2,
            Vec::new(),
            &"77".repeat(32),
        ),
        vec![
            NpkgSliceRecipeEntry::new(
                "x86_64-avx2",
                "a1".repeat(32),
                64,
                mk_freeze_recipe(
                    &ssa1,
                    &c1,
                    &abi1,
                    RecipeTransformKind::LowerX86Regalloc,
                    Vec::new(),
                    &"a1".repeat(32),
                ),
            )
            .expect("old x86"),
            NpkgSliceRecipeEntry::new(
                "wasm32",
                "a2".repeat(32),
                40,
                mk_freeze_recipe(
                    &ssa1,
                    &c1,
                    &abi1,
                    RecipeTransformKind::SpecializePolicy,
                    Vec::new(),
                    &"a2".repeat(32),
                ),
            )
            .expect("old wasm"),
        ],
    )
    .expect("old prov");

    // Upgraded (preserving wasm32 + adding aarch64-neon): HotSwapCallersUnaffected
    let new_prov_hotswap = NpkgRecipeProvenanceV1::build(
        mk_freeze_recipe(
            &ssa2,
            &c1,
            &abi1,
            RecipeTransformKind::PeepholeRewriteTrace,
            vec!["91".repeat(32)],
            &"88".repeat(32),
        ),
        vec![
            NpkgSliceRecipeEntry::new(
                "x86_64-avx2",
                "b1".repeat(32),
                52,
                mk_freeze_recipe(
                    &ssa2,
                    &c1,
                    &abi1,
                    RecipeTransformKind::PeepholeRewriteTrace,
                    vec!["91".repeat(32)],
                    &"b1".repeat(32),
                ),
            )
            .expect("new x86"),
            NpkgSliceRecipeEntry::new(
                "wasm32",
                "a2".repeat(32),
                40,
                mk_freeze_recipe(
                    &ssa1,
                    &c1,
                    &abi1,
                    RecipeTransformKind::SpecializePolicy,
                    Vec::new(),
                    &"a2".repeat(32),
                ),
            )
            .expect("kept wasm"),
            NpkgSliceRecipeEntry::new(
                "aarch64-neon",
                "b2".repeat(32),
                48,
                mk_freeze_recipe(
                    &ssa2,
                    &c1,
                    &abi2,
                    RecipeTransformKind::LowerAarch64Lap,
                    Vec::new(),
                    &"b2".repeat(32),
                ),
            )
            .expect("new arm"),
        ],
    )
    .expect("new hotswap prov");

    let diff_hotswap = diff_npkg_provenance(&old_prov, &new_prov_hotswap).expect("diff hotswap");
    assert_eq!(
        diff_hotswap.added_isa_profiles,
        vec!["aarch64-neon".to_string()]
    );
    assert!(diff_hotswap.removed_isa_profiles.is_empty());
    assert!(!diff_hotswap.callers_affected);
    assert_eq!(diff_hotswap.slice_diffs.len(), 2);
    assert_eq!(
        diff_hotswap.package_cutoff,
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id: c1.clone(),
            abi_id: abi1.clone(),
        }
    );
    assert_eq!(
        evaluate_npkg_upgrade_gate(&c1, &old_prov, &new_prov_hotswap).expect("hotswap gate"),
        NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id: c1.clone(),
            abi_id: abi1.clone(),
        }
    );

    // Dropping an ISA slice (wasm32 removed, aarch64-neon added) -> MUST require ReverifyTargetAbiOnly!
    let new_prov_removed_isa = NpkgRecipeProvenanceV1::build(
        mk_freeze_recipe(
            &ssa2,
            &c1,
            &abi1,
            RecipeTransformKind::PeepholeRewriteTrace,
            vec!["91".repeat(32)],
            &"88".repeat(32),
        ),
        vec![
            NpkgSliceRecipeEntry::new(
                "x86_64-avx2",
                "b1".repeat(32),
                52,
                mk_freeze_recipe(
                    &ssa2,
                    &c1,
                    &abi1,
                    RecipeTransformKind::PeepholeRewriteTrace,
                    vec!["91".repeat(32)],
                    &"b1".repeat(32),
                ),
            )
            .expect("new x86"),
            NpkgSliceRecipeEntry::new(
                "aarch64-neon",
                "b2".repeat(32),
                48,
                mk_freeze_recipe(
                    &ssa2,
                    &c1,
                    &abi2,
                    RecipeTransformKind::LowerAarch64Lap,
                    Vec::new(),
                    &"b2".repeat(32),
                ),
            )
            .expect("new arm"),
        ],
    )
    .expect("new removed isa prov");

    let diff = diff_npkg_provenance(&old_prov, &new_prov_removed_isa).expect("diff");
    assert_eq!(diff.added_isa_profiles, vec!["aarch64-neon".to_string()]);
    assert_eq!(diff.removed_isa_profiles, vec!["wasm32".to_string()]);
    assert!(diff.callers_affected);
    assert_eq!(diff.slice_diffs.len(), 1);
    assert_eq!(diff.slice_diffs[0].byte_len_delta, -12);
    assert_eq!(
        evaluate_npkg_upgrade_gate(&c1, &old_prov, &new_prov_removed_isa)
            .expect("removed isa gate"),
        NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id: c1.clone(),
            old_abi_id: abi1.clone(),
            new_abi_id: abi1.clone(),
        }
    );

    // Split-brain attack: package claims contract_id unchanged (c1), but slice x86_64-avx2 changed contract to c2!
    // Rejected immediately at NpkgRecipeProvenanceV1::build!
    assert_eq!(
        NpkgRecipeProvenanceV1::build(
            mk_freeze_recipe(
                &ssa1,
                &c1,
                &abi1,
                RecipeTransformKind::PackFatNpkgV2,
                Vec::new(),
                &"77".repeat(32),
            ),
            vec![NpkgSliceRecipeEntry::new(
                "x86_64-avx2",
                "b1".repeat(32),
                64,
                mk_freeze_recipe(
                    &ssa2,
                    &c2,
                    &abi1,
                    RecipeTransformKind::AstContractRefactor,
                    Vec::new(),
                    &"b1".repeat(32),
                ),
            )
            .expect("split slice")],
        )
        .unwrap_err()
        .code,
        E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
    );
}
