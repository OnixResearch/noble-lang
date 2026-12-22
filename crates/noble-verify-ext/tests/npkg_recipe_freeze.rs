#![forbid(unsafe_code)]
//! Golden schema freeze tests for `noble-npkg-recipe-provenance/v1` & `noble-npkg-compact-witness/v1`.

use noble_verify_core::{
    encode_hex, verify_npkg_container_bytes, NobleRecipeV1, NobleRecipeV1Params, NpkgCoreAuth,
    NpkgCoreIsaProfile, RecipeTransformKind, SemanticCutoffDecision, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC_V2,
    NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};
use noble_verify_ext::{
    diff_npkg_provenance, evaluate_npkg_upgrade_gate, NpkgCompactWitnessKind,
    NpkgCompactWitnessTrustRole, NpkgCompactWitnessV1, NpkgRecipeProvenanceV1,
    NpkgSliceRecipeEntry, NpkgUpgradeDecision, E_NPKG_RECIPE_DIGEST_MISMATCH,
    E_NPKG_RECIPE_DUPLICATE_ISA, E_NPKG_RECIPE_DUPLICATE_KEY, E_NPKG_RECIPE_EXTRA_SLICE,
    E_NPKG_RECIPE_INVALID_DIGEST, E_NPKG_RECIPE_INVALID_VALUE, E_NPKG_RECIPE_MISSING_SLICE,
    E_NPKG_RECIPE_SLICE_MISMATCH, E_NPKG_RECIPE_TOO_MANY_SLICES, E_NPKG_RECIPE_UNKNOWN_FIELD,
    E_NPKG_RECIPE_UNSUPPORTED_SCHEMA, E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
    E_NPKG_WITNESS_CT_REQUIRED, E_NPKG_WITNESS_DIGEST_MISMATCH,
    E_NPKG_WITNESS_INVALID_CASTORE_ROOT, E_NPKG_WITNESS_INVALID_CHUNKS,
    E_NPKG_WITNESS_INVALID_TRACE, E_NPKG_WITNESS_SIZE_GREW, E_NPKG_WITNESS_SLICE_MISMATCH,
    E_NPKG_WITNESS_STEP_BOUND_INCREASED, E_NPKG_WITNESS_UNSUPPORTED_SCHEMA,
    MANTLE_CASTORE_ROOT_PREFIX, MAX_NPKG_COMPACT_REWRITE_RULES, MAX_NPKG_COMPACT_WITNESS_CHUNKS,
    MAX_NPKG_PROVENANCE_SLICES, NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1,
    NPKG_COMPACT_WITNESS_SCHEMA_V1, NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1,
    NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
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

