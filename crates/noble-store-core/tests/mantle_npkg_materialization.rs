#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::mantle_adapter::{MantleFsStore, MantleStoreConfig};
use noble_store_core::mantle_compat::{
    MantleCastoreNode, MantlePayloadKind, MantleStoreBackend, MANTLE_TRUST_FILE_NAME,
};
use noble_store_core::storage_port::StoreError;
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
    NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_VERSION_V2,
};
use noble_verify_core::npkg_recipe::{
    NpkgCompactWitnessKind, NpkgCompactWitnessV1, NpkgRecipeProvenanceV1, NpkgSliceRecipeEntry,
    MANTLE_CASTORE_ROOT_PREFIX,
};
use noble_verify_core::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, evaluate_semantic_early_cutoff,
    NobleRecipeV1, NobleRecipeV1Params, RecipeLayerIdentity, RecipeTransformKind,
    SemanticCutoffDecision,
};

static NPKG_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

const TRUSTED_ED25519_KEY_B64: &str = "ERERERERERERERERERERERERERERERERERERERERERE=";
const OTHER_ED25519_KEY_B64: &str = "IiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiIiI=";

fn h(label: &[u8]) -> String {
    blake3::hash(label).to_hex().to_string()
}

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = NPKG_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-mantle-npkg-mat-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn provision_casita_trust_file(state_dir: &Path, signer_name: &str, key_b64: &str) {
    fs::create_dir_all(state_dir).expect("create state dir");
    let content = format!(
        "# Trusted Mantle Casita transport/custody keys\n\
         {signer_name}:{key_b64}\n"
    );
    fs::write(state_dir.join(MANTLE_TRUST_FILE_NAME), content).expect("write trust policy");
}

fn open_store(label: &str, backend: MantleStoreBackend) -> (PathBuf, MantleFsStore) {
    let dir = fresh_temp_dir(label);
    if backend == MantleStoreBackend::Casita {
        provision_casita_trust_file(&dir, "noble-npkg-cache-1", TRUSTED_ED25519_KEY_B64);
    }
    let store = MantleFsStore::open(MantleStoreConfig {
        state_dir: dir.clone(),
        backend,
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "mantle-npkg-materialization-trust-v1".to_string(),
        owner_scope: "noble-npkg-materialization-test".to_string(),
    })
    .expect("open MantleFsStore");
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

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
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

struct NpkgFixtureArgs<'a> {
    magic: [u8; 8],
    version: u32,
    extra_flags: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    symtab: &'a [u8],
    symtab_count: u32,
    metadata: &'a [u8],
    exec_text: &'a [u8],
    payload: &'a [u8],
    witness: &'a [u8],
}

fn build_npkg_fixture(args: NpkgFixtureArgs<'_>) -> Vec<u8> {
    let NpkgFixtureArgs {
        magic,
        version,
        extra_flags,
        spec_id,
        contract_id,
        abi_id,
        symtab,
        symtab_count,
        metadata,
        exec_text,
        payload,
        witness,
    } = args;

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

    let (witness_off, witness_len) = if witness.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up(out.len(), 8);
        out.resize(off, 0);
        out.extend_from_slice(witness);
        (off as u64, witness.len() as u64)
    };

    let total_len = out.len() as u64;
    let mut flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | extra_flags;
    if !witness.is_empty() {
        flags |= NPKG_FLAG_HAS_WITNESS;
    }

    let payload_b3 = *blake3::hash(payload).as_bytes();
    let symtab_b3 = *blake3::hash(symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(exec_text).as_bytes();
    let wit_b3 = *blake3::hash(witness).as_bytes();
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
    out[208..216].copy_from_slice(&witness_off.to_le_bytes());
    out[216..224].copy_from_slice(&witness_len.to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&wit_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);
    out
}

fn mk_recipe(
    parent_b3: &str,
    canonical_ssa_b3: &str,
    contract_id: &str,
    abi_id: &str,
    transform: RecipeTransformKind,
    rules: Vec<String>,
    output_bytes: &[u8],
) -> NobleRecipeV1 {
    NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: parent_b3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_b3.to_string(),
        parent_contract_id: contract_id.to_string(),
        parent_abi_id: abi_id.to_string(),
        pinned_toolchain_blake3: h(b"noble-toolchain-v4.35.0"),
        transform,
        rule_hashes: rules,
        params_canonical_json: "{\"opt_level\":2}".to_string(),
        expected_output_blake3: blake3::hash(output_bytes).to_hex().to_string(),
        expected_canonical_ssa_blake3: canonical_ssa_b3.to_string(),
        expected_contract_id: contract_id.to_string(),
        expected_abi_id: abi_id.to_string(),
    })
    .expect("build NobleRecipeV1")
}

struct FatV2TestBundle {
    recipe: NobleRecipeV1,
    npkg_bytes: Vec<u8>,
    provenance: NpkgRecipeProvenanceV1,
    compact_witness: NpkgCompactWitnessV1,
    x86_slice: Vec<u8>,
    arm_slice: Vec<u8>,
}

fn build_fat_v2_bundle_for_ssa(
    canonical_ssa_b3: &str,
    use_rewrite_trace_witness: bool,
) -> FatV2TestBundle {
    let spec = [0x11u8; 32];
    let contract = [0x22u8; 32];
    let abi_x86 = [0x33u8; 32];
    let contract_hex = Blake3Hex32::from_bytes(contract).to_hex();
    let abi_x86_hex = Blake3Hex32::from_bytes(abi_x86).to_hex();
    let abi_arm_hex = h(b"abi-aarch64-neon");

    // Distinct multi-kilobyte slice payloads so each slice is strictly smaller than the full fat `.npkg`.
    let mut x86_slice = b"\x7fELF-x86_64-baseline-slice-header:".to_vec();
    x86_slice.resize(512, 0x90);
    x86_slice[511] = 0xC3;

    let mut arm_slice = b"\x7fELF-aarch64-neon-slice-header:".to_vec();
    arm_slice.resize(640, 0x1F);
    arm_slice[636..640].copy_from_slice(&[0xC0, 0x03, 0x5F, 0xD6]);

    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, &arm_slice),
    ]);

    let mut exec_v2 = vec![0u8; 4096 + 8];
    exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xC3]);
    exec_v2[4096..4104].copy_from_slice(&[0x1F, 0x20, 0x03, 0xD5, 0xC0, 0x03, 0x5F, 0xD6]);

    let mut symtab_v2 = Vec::new();
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 0, 4, 16, "x86_64-baseline"));
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 4096, 8, 16, "aarch64-neon"));

    let s_x86 = NpkgSliceRecipeEntry::new(
        "x86_64-baseline",
        blake3::hash(&x86_slice).to_hex().to_string(),
        x86_slice.len() as u64,
        mk_recipe(
            canonical_ssa_b3,
            canonical_ssa_b3,
            &contract_hex,
            &abi_x86_hex,
            RecipeTransformKind::LowerX86Regalloc,
            Vec::new(),
            &x86_slice,
        ),
    )
    .expect("x86 slice entry");

    let s_arm = NpkgSliceRecipeEntry::new(
        "aarch64-neon",
        blake3::hash(&arm_slice).to_hex().to_string(),
        arm_slice.len() as u64,
        mk_recipe(
            canonical_ssa_b3,
            canonical_ssa_b3,
            &contract_hex,
            &abi_arm_hex,
            RecipeTransformKind::LowerAarch64Lap,
            Vec::new(),
            &arm_slice,
        ),
    )
    .expect("arm slice entry");

    let pkg_payload_recipe = mk_recipe(
        canonical_ssa_b3,
        canonical_ssa_b3,
        &contract_hex,
        &abi_x86_hex,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &nfat,
    );

    let provenance = NpkgRecipeProvenanceV1::build(pkg_payload_recipe, vec![s_x86, s_arm])
        .expect("build provenance");

    let compact_witness = if use_rewrite_trace_witness {
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: h(b"base-x86-slice"),
            optimized_slice_blake3: blake3::hash(&x86_slice).to_hex().to_string(),
            base_receipt_blake3: h(b"base-option-b-receipt"),
            rule_hashes: vec![h(b"proved-peephole-rule-rol")],
            rule_offsets: vec![4],
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: 544,
            byte_len_after: 512,
        })
        .expect("build rewrite trace witness")
    } else {
        NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: h(b"full-option-b-export"),
            manifest_castore_root: format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", h(b"manifest-root")),
            chunk_count: 16,
            total_logical_bytes: 2_097_152,
            shared_base_chunks: 14,
        })
        .expect("build chunked manifest witness")
    };
    let cw_json = compact_witness.to_canonical_json();

    let meta_v2 = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        provenance.to_canonical_json()
    );
    let npkg_bytes = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: spec,
        contract_id: contract,
        abi_id: abi_x86,
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: meta_v2.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: cw_json.as_bytes(),
    });

    // Outer container recipe keyed by canonical SSA identity -> produces exact `npkg_bytes`.
    let recipe = mk_recipe(
        canonical_ssa_b3,
        canonical_ssa_b3,
        &contract_hex,
        &abi_x86_hex,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &npkg_bytes,
    );

    FatV2TestBundle {
        recipe,
        npkg_bytes,
        provenance,
        compact_witness,
        x86_slice,
        arm_slice,
    }
}

fn flip_first_bit_on_disk(path: &Path) {
    let mut bytes = fs::read(path).expect("read file to flip bit");
    assert!(!bytes.is_empty(), "cannot flip bit in empty file");
    bytes[0] ^= 0x01;
    fs::write(path, &bytes).expect("write bit-flipped file");
}

fn run_full_npkg_materialization_and_thin_fetch_suite(backend: MantleStoreBackend) {
    let (dir, mut store) = open_store(backend.as_str(), backend);

    let orig_nssa = "\
fn mix_words(%a: u64, %b: u64) -> u64 {
  %tmp = i64.xor %a, %b
  %res = i64.add %tmp, %a
  ret %res
}
";
    let orig_canon = compute_alpha_canonical_ssa_blake3(orig_nssa);
    let bundle = build_fat_v2_bundle_for_ssa(&orig_canon, true);
    let recipe_key = Blake3Hex32::parse_hex(&bundle.recipe.recipe_blake3).expect("recipe key");
    let expected_prov_b3 =
        Blake3Hex32::parse_hex(&bundle.provenance.provenance_blake3).expect("prov b3");

    // 1. Put v2 fat .npkg realization with embedded provenance + compact rewrite-trace witness.
    let summary = store
        .put_npkg_recipe_realization(&bundle.recipe, &bundle.npkg_bytes)
        .expect("put_npkg_recipe_realization succeeds");
    assert_eq!(summary.recipe_blake3, recipe_key);
    assert_eq!(summary.npkg_blake3, Blake3Hex32::of_bytes(&bundle.npkg_bytes));
    assert_eq!(summary.provenance_blake3, expected_prov_b3);
    assert_eq!(
        summary.slice_isa_profiles,
        vec!["x86_64-baseline".to_string(), "aarch64-neon".to_string()]
    );
    assert!(summary.has_compact_witness);
    assert_eq!(summary.total_npkg_bytes, bundle.npkg_bytes.len() as u64);
    assert_eq!(summary.backend, backend);

    // Idempotent second put succeeds identically.
    let summary2 = store
        .put_npkg_recipe_realization(&bundle.recipe, &bundle.npkg_bytes)
        .expect("idempotent second put succeeds");
    assert_eq!(summary2, summary);

    // Materialize full .npkg from recipe and confirm bit-for-bit equality.
    let materialized = store
        .materialize_npkg_from_recipe(&recipe_key)
        .expect("materialize_npkg_from_recipe succeeds");
    assert_eq!(materialized, bundle.npkg_bytes);

    // 2. AstAlphaIdenticalSkipAll cache reuse: alpha-renamed source yields identical canonical SSA
    //    and identical recipe_blake3 -> 0 rebuilds!
    let renamed_nssa =
        alpha_rename_nssa_ident(orig_nssa, "%tmp", "%folded_acc").expect("alpha rename");
    assert_ne!(orig_nssa, renamed_nssa);
    let renamed_canon = compute_alpha_canonical_ssa_blake3(&renamed_nssa);
    assert_eq!(orig_canon, renamed_canon);

    let old_id = RecipeLayerIdentity::new(
        &orig_canon,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
    )
    .expect("old id");
    let renamed_id = RecipeLayerIdentity::new(
        &renamed_canon,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
    )
    .expect("renamed id");
    assert_eq!(
        evaluate_semantic_early_cutoff(&old_id, &renamed_id).expect("cutoff"),
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3: orig_canon.clone(),
        }
    );

    let mut rebuild_count = 0usize;
    let renamed_bundle_recipe = mk_recipe(
        &renamed_canon,
        &renamed_canon,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &bundle.npkg_bytes,
    );
    assert_eq!(renamed_bundle_recipe.recipe_blake3, bundle.recipe.recipe_blake3);
    let renamed_key =
        Blake3Hex32::parse_hex(&renamed_bundle_recipe.recipe_blake3).expect("renamed key");
    let cached_hit = match store.materialize_npkg_from_recipe(&renamed_key) {
        Ok(bytes) => bytes,
        Err(_) => {
            rebuild_count += 1;
            bundle.npkg_bytes.clone()
        }
    };
    assert_eq!(rebuild_count, 0, "alpha-renamed source must reuse cache with 0 rebuilds");
    assert_eq!(cached_hit, bundle.npkg_bytes);

    // 3. Thin per-ISA slice fetch:
    //    - requesting `aarch64-neon` returns ONLY aarch64 bytes (strictly smaller than full .npkg)
    //    - requesting `x86_64-baseline` returns ONLY x86_64 bytes (strictly smaller than full .npkg)
    //    - requesting non-existent `riscv64-base` fails closed!
    let thin_arm = store
        .fetch_thin_npkg_isa_slice(&recipe_key, "aarch64-neon")
        .expect("fetch thin aarch64-neon");
    assert_eq!(thin_arm.recipe_blake3, recipe_key);
    assert_eq!(thin_arm.isa_profile, "aarch64-neon");
    assert_eq!(thin_arm.slice_bytes, bundle.arm_slice);
    assert_eq!(thin_arm.slice_blake3, Blake3Hex32::of_bytes(&bundle.arm_slice));
    assert!(
        thin_arm.slice_bytes.len() < bundle.npkg_bytes.len(),
        "thin slice ({} B) must be strictly smaller than full fat .npkg ({} B)",
        thin_arm.slice_bytes.len(),
        bundle.npkg_bytes.len()
    );
    assert_eq!(thin_arm.provenance_blake3, expected_prov_b3);
    let cw_arm = thin_arm
        .compact_witness_bytes
        .as_ref()
        .expect("compact witness present");
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(cw_arm).expect("valid cw"),
        bundle.compact_witness
    );

    let thin_x86 = store
        .fetch_thin_npkg_isa_slice(&recipe_key, "x86_64-baseline")
        .expect("fetch thin x86_64-baseline");
    assert_eq!(thin_x86.isa_profile, "x86_64-baseline");
    assert_eq!(thin_x86.slice_bytes, bundle.x86_slice);
    assert_eq!(thin_x86.slice_blake3, Blake3Hex32::of_bytes(&bundle.x86_slice));
    assert!(thin_x86.slice_bytes.len() < bundle.npkg_bytes.len());

    let missing_isa_err = store
        .fetch_thin_npkg_isa_slice(&recipe_key, "riscv64-base")
        .unwrap_err();
    assert!(
        missing_isa_err.to_string().contains("casita-root-missing:"),
        "missing ISA must fail closed with casita-root-missing, got: {missing_isa_err}"
    );

    // 4. Fail-closed tamper controls:
    // 4a. 1-bit flip in stored x86_64 castore slice blob:
    //     - fetching `x86_64-baseline` MUST fail closed with `casita-envelope-invalid:`!
    //     - fetching `aarch64-neon` STILL SUCCEEDS, proving thin fetch does NOT materialize x86_64!
    let x86_node = MantleCastoreNode {
        payload_blake3: Blake3Hex32::of_bytes(&bundle.x86_slice),
        size: bundle.x86_slice.len() as u64,
        executable: true,
        kind: MantlePayloadKind::ArtifactBytes,
    };
    let (_, x86_root_digest) = x86_node.castore_root_name();
    let x86_content_path = store
        .castore_dir()
        .join(x86_root_digest.to_hex())
        .join("content");
    let saved_x86 = fs::read(&x86_content_path).expect("backup x86 slice content");
    flip_first_bit_on_disk(&x86_content_path);

    let x86_tamper_err = store
        .fetch_thin_npkg_isa_slice(&recipe_key, "x86_64-baseline")
        .unwrap_err();
    assert!(
        x86_tamper_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "1-bit slice blob tamper must fail with casita-envelope-invalid, got: {x86_tamper_err}"
    );
    let arm_unaffected = store
        .fetch_thin_npkg_isa_slice(&recipe_key, "aarch64-neon")
        .expect("thin aarch64 fetch must not touch x86 slice blob");
    assert_eq!(arm_unaffected.slice_bytes, bundle.arm_slice);
    fs::write(&x86_content_path, saved_x86).expect("restore x86 slice content");

    // 4b. 1-bit flip in stored compact witness castore blob fails closed with `casita-envelope-invalid:`.
    let cw_raw = bundle.compact_witness.to_canonical_json().into_bytes();
    let cw_node = MantleCastoreNode {
        payload_blake3: Blake3Hex32::of_bytes(&cw_raw),
        size: cw_raw.len() as u64,
        executable: false,
        kind: MantlePayloadKind::ProofManifest,
    };
    let (_, cw_root_digest) = cw_node.castore_root_name();
    let cw_content_path = store
        .castore_dir()
        .join(cw_root_digest.to_hex())
        .join("content");
    let saved_cw = fs::read(&cw_content_path).expect("backup cw content");
    flip_first_bit_on_disk(&cw_content_path);
    let cw_tamper_err = store
        .fetch_thin_npkg_isa_slice(&recipe_key, "aarch64-neon")
        .unwrap_err();
    assert!(
        cw_tamper_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "1-bit compact witness tamper must fail with casita-envelope-invalid, got: {cw_tamper_err}"
    );
    fs::write(&cw_content_path, saved_cw).expect("restore cw content");

    // 4c. 1-bit flip in `mantle/npkg-slices/<recipe_blake3>.json` manifest fails closed with `casita-envelope-invalid:`.
    let manifest_path = store
        .npkg_slices_dir()
        .join(format!("{}.json", recipe_key.to_hex()));
    let saved_manifest = fs::read(&manifest_path).expect("backup slice manifest");
    flip_first_bit_on_disk(&manifest_path);
    let manifest_tamper_err = store
        .fetch_thin_npkg_isa_slice(&recipe_key, "aarch64-neon")
        .unwrap_err();
    assert!(
        manifest_tamper_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "1-bit manifest tamper must fail with casita-envelope-invalid, got: {manifest_tamper_err}"
    );
    fs::write(&manifest_path, saved_manifest).expect("restore slice manifest");

    // 4d. Mismatched `expected_output_blake3` fails closed on put (`BlobDigestMismatch`).
    let mut wrong_output_bytes = bundle.npkg_bytes.clone();
    wrong_output_bytes[0] ^= 0x01;
    let mismatch_err = store
        .put_npkg_recipe_realization(&bundle.recipe, &wrong_output_bytes)
        .unwrap_err();
    assert!(
        matches!(mismatch_err, StoreError::BlobDigestMismatch { .. }),
        "expected BlobDigestMismatch, got: {mismatch_err}"
    );

    // 4e. Missing embedded `recipe_provenance` fails closed on put!
    let legacy_meta = br#"{"schema":"npkg-metadata/v1","package_name":"legacy_no_prov"}"#;
    let exec_v1 = [0x48u8, 0x89, 0xF8, 0xC3];
    let payload_v1 = b"\x7fELF-legacy-no-prov-payload";
    let sym_v1 = make_symtab_entry("noble_fn", 0, 4, 8, "x86_64-baseline");
    let no_prov_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC,
        version: NPKG_VERSION,
        extra_flags: 0,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        symtab: &sym_v1,
        symtab_count: 1,
        metadata: legacy_meta,
        exec_text: &exec_v1,
        payload: payload_v1,
        witness: &[],
    });
    let no_prov_recipe = mk_recipe(
        &orig_canon,
        &orig_canon,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::LowerX86Regalloc,
        Vec::new(),
        &no_prov_npkg,
    );
    let no_prov_err = store
        .put_npkg_recipe_realization(&no_prov_recipe, &no_prov_npkg)
        .unwrap_err();
    assert!(
        no_prov_err
            .to_string()
            .contains("missing required embedded recipe_provenance"),
        "missing provenance must fail closed, got: {no_prov_err}"
    );

    // 4f. Tampered slice digest inside .npkg provenance (wrong slice_exec_blake3 vs actual NFAT slice) fails closed!
    let forged_x86_bytes = b"forged-x86-slice-digest";
    let bad_s_x86 = NpkgSliceRecipeEntry::new(
        "x86_64-baseline",
        h(forged_x86_bytes),
        bundle.x86_slice.len() as u64,
        mk_recipe(
            &orig_canon,
            &orig_canon,
            &bundle.recipe.expected_contract_id,
            &bundle.recipe.expected_abi_id,
            RecipeTransformKind::LowerX86Regalloc,
            Vec::new(),
            forged_x86_bytes,
        ),
    )
    .expect("bad x86 entry");
    let bad_prov = NpkgRecipeProvenanceV1::build(
        bundle.provenance.package_recipe.clone(),
        vec![bad_s_x86, bundle.provenance.slice_recipes[1].clone()],
    )
    .expect("bad prov");
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &bundle.x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, &bundle.arm_slice),
    ]);
    let mut exec_v2 = vec![0u8; 4096 + 8];
    exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xC3]);
    exec_v2[4096..4104].copy_from_slice(&[0x1F, 0x20, 0x03, 0xD5, 0xC0, 0x03, 0x5F, 0xD6]);
    let mut symtab_v2 = Vec::new();
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 0, 4, 16, "x86_64-baseline"));
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 4096, 8, 16, "aarch64-neon"));
    let bad_meta = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        bad_prov.to_canonical_json()
    );
    let bad_slice_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: bad_meta.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: &[],
    });
    let bad_slice_recipe = mk_recipe(
        &orig_canon,
        &orig_canon,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &bad_slice_npkg,
    );
    let bad_slice_err = store
        .put_npkg_recipe_realization(&bad_slice_recipe, &bad_slice_npkg)
        .unwrap_err();
    assert!(
        bad_slice_err.to_string().contains("E_NPKG_RECIPE_SLICE_MISMATCH"),
        "tampered slice digest must fail closed, got: {bad_slice_err}"
    );

    // 4g. Compact rewrite-trace witness whose optimized_slice_blake3 matches NO slice in .npkg fails closed!
    let mismatched_cw = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
        base_slice_blake3: h(b"base"),
        optimized_slice_blake3: h(b"nonexistent-optimized-slice"),
        base_receipt_blake3: h(b"base-receipt"),
        rule_hashes: vec![h(b"rule-1")],
        rule_offsets: vec![0],
        ct_checked_final_program: true,
        step_bound_non_increasing: true,
        byte_len_before: 64,
        byte_len_after: 48,
    })
    .expect("mismatched cw");
    let good_meta = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        bundle.provenance.to_canonical_json()
    );
    let bad_cw_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: good_meta.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: mismatched_cw.to_canonical_json().as_bytes(),
    });
    let bad_cw_recipe = mk_recipe(
        &orig_canon,
        &orig_canon,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &bad_cw_npkg,
    );
    let bad_cw_err = store
        .put_npkg_recipe_realization(&bad_cw_recipe, &bad_cw_npkg)
        .unwrap_err();
    assert!(
        bad_cw_err
            .to_string()
            .contains("does not match any verified .npkg slice"),
        "mismatched rewrite witness must fail closed, got: {bad_cw_err}"
    );

    // 4h. ChunkedCastoreManifestRef compact witness variant ALSO roundtrips cleanly.
    let chunked_bundle = build_fat_v2_bundle_for_ssa(&h(b"chunked-variant-ssa"), false);
    let chunked_key =
        Blake3Hex32::parse_hex(&chunked_bundle.recipe.recipe_blake3).expect("chunked key");
    let chunked_summary = store
        .put_npkg_recipe_realization(&chunked_bundle.recipe, &chunked_bundle.npkg_bytes)
        .expect("put chunked witness bundle");
    assert!(chunked_summary.has_compact_witness);
    let chunked_thin = store
        .fetch_thin_npkg_isa_slice(&chunked_key, "aarch64-neon")
        .expect("fetch thin chunked witness slice");
    assert_eq!(chunked_thin.slice_bytes, chunked_bundle.arm_slice);
    assert_eq!(
        NpkgCompactWitnessV1::from_json_bytes(
            chunked_thin.compact_witness_bytes.as_deref().expect("cw")
        )
        .expect("parse chunked cw"),
        chunked_bundle.compact_witness
    );

    // 4i. Under Casita, rotating out the signer or deleting `casita-trusted-public-keys`
    //     MUST immediately fail closed on thin slice fetch!
    if backend == MantleStoreBackend::Casita {
        provision_casita_trust_file(&dir, "unrecognized-signer-99", OTHER_ED25519_KEY_B64);
        let untrusted_err = store
            .fetch_thin_npkg_isa_slice(&recipe_key, "aarch64-neon")
            .unwrap_err();
        assert!(
            untrusted_err
                .to_string()
                .contains("casita-signer-untrusted:"),
            "revoked signer must fail closed with casita-signer-untrusted, got: {untrusted_err}"
        );

        fs::remove_file(dir.join(MANTLE_TRUST_FILE_NAME)).expect("remove trust policy");
        let missing_policy_err = store
            .fetch_thin_npkg_isa_slice(&recipe_key, "aarch64-neon")
            .unwrap_err();
        assert!(
            missing_policy_err
                .to_string()
                .contains("casita-trust-policy-missing:"),
            "missing trust policy must fail closed, got: {missing_policy_err}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mantle_npkg_materialization_and_thin_slice_fetch_snix() {
    run_full_npkg_materialization_and_thin_fetch_suite(MantleStoreBackend::Snix);
}

#[test]
fn mantle_npkg_materialization_and_thin_slice_fetch_casita() {
    run_full_npkg_materialization_and_thin_fetch_suite(MantleStoreBackend::Casita);
}

#[test]
fn mantle_npkg_single_isa_v1_roundtrip_and_thin_fetch() {
    let (dir, mut store) = open_store("v1-single-isa", MantleStoreBackend::Casita);

    let spec = [0x41u8; 32];
    let contract = [0x42u8; 32];
    let abi = [0x43u8; 32];
    let contract_hex = Blake3Hex32::from_bytes(contract).to_hex();
    let abi_hex = Blake3Hex32::from_bytes(abi).to_hex();
    let canon_ssa = h(b"single-isa-v1-ssa");

    let exec_v1 = [0x55u8, 0x48, 0x89, 0xE5, 0x48, 0x01, 0xF7, 0x5D, 0xC3];
    let payload_v1 = b"\x7fELF-single-isa-v1-complete-so-payload-bytes";
    let sym_v1 = make_symtab_entry("noble_v1_fn", 0, exec_v1.len() as u32, 16, "x86_64-baseline");

    let slice_entry = NpkgSliceRecipeEntry::new(
        "x86_64-baseline",
        blake3::hash(&exec_v1).to_hex().to_string(),
        exec_v1.len() as u64,
        mk_recipe(
            &canon_ssa,
            &canon_ssa,
            &contract_hex,
            &abi_hex,
            RecipeTransformKind::LowerX86Regalloc,
            Vec::new(),
            &exec_v1,
        ),
    )
    .expect("v1 slice entry");
    let pkg_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &contract_hex,
        &abi_hex,
        RecipeTransformKind::LowerX86Regalloc,
        Vec::new(),
        payload_v1,
    );
    let prov = NpkgRecipeProvenanceV1::build(pkg_recipe, vec![slice_entry]).expect("v1 prov");
    let meta = format!(
        "{{\"schema\":\"npkg-metadata/v1\",\"recipe_provenance\":{}}}",
        prov.to_canonical_json()
    );
    let npkg_v1 = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC,
        version: NPKG_VERSION,
        extra_flags: 0,
        spec_id: spec,
        contract_id: contract,
        abi_id: abi,
        symtab: &sym_v1,
        symtab_count: 1,
        metadata: meta.as_bytes(),
        exec_text: &exec_v1,
        payload: payload_v1,
        witness: &[],
    });
    let outer_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &contract_hex,
        &abi_hex,
        RecipeTransformKind::LowerX86Regalloc,
        Vec::new(),
        &npkg_v1,
    );
    let key = Blake3Hex32::parse_hex(&outer_recipe.recipe_blake3).expect("key");

    let summary = store
        .put_npkg_recipe_realization(&outer_recipe, &npkg_v1)
        .expect("put v1 npkg");
    assert_eq!(summary.slice_isa_profiles, vec!["x86_64-baseline".to_string()]);
    assert!(!summary.has_compact_witness);

    let mat = store
        .materialize_npkg_from_recipe(&key)
        .expect("materialize v1");
    assert_eq!(mat, npkg_v1);

    let thin = store
        .fetch_thin_npkg_isa_slice(&key, "x86_64-baseline")
        .expect("fetch thin v1");
    assert_eq!(thin.slice_bytes, exec_v1);
    assert!(thin.compact_witness_bytes.is_none());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mantle_npkg_gate_regressions_outer_recipe_binding_header_tamper_and_escaped_compact_witness() {
    let (dir, mut store) = open_store("gate-regressions", MantleStoreBackend::Casita);
    let canon_ssa = h(b"mantle-gate-reg/ssa");
    let bundle = build_fat_v2_bundle_for_ssa(&canon_ssa, true);

    // 1. Mismatched outer recipe expected_contract_id fails closed!
    let wrong_contract_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &h(b"wrong-outer-contract-id"),
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &bundle.npkg_bytes,
    );
    let err_contract = store
        .put_npkg_recipe_realization(&wrong_contract_recipe, &bundle.npkg_bytes)
        .expect_err("mismatched outer expected_contract_id must fail closed");
    assert!(
        err_contract.to_string().contains("expected_contract_id"),
        "expected outer contract mismatch error, got: {err_contract}"
    );

    // 2. Mismatched outer recipe expected_abi_id fails closed!
    let wrong_abi_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &bundle.recipe.expected_contract_id,
        &h(b"wrong-outer-abi-id"),
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &bundle.npkg_bytes,
    );
    let err_abi = store
        .put_npkg_recipe_realization(&wrong_abi_recipe, &bundle.npkg_bytes)
        .expect_err("mismatched outer expected_abi_id must fail closed");
    assert!(
        err_abi.to_string().contains("expected_abi_id"),
        "expected outer abi mismatch error, got: {err_abi}"
    );

    // 3. Mismatched outer recipe expected_canonical_ssa_blake3 fails closed!
    let wrong_ssa = h(b"wrong-outer-ssa");
    let wrong_ssa_recipe = mk_recipe(
        &wrong_ssa,
        &wrong_ssa,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &bundle.npkg_bytes,
    );
    let err_ssa = store
        .put_npkg_recipe_realization(&wrong_ssa_recipe, &bundle.npkg_bytes)
        .expect_err("mismatched outer expected_canonical_ssa_blake3 must fail closed");
    assert!(
        err_ssa
            .to_string()
            .contains("expected_canonical_ssa_blake3"),
        "expected outer ssa mismatch error, got: {err_ssa}"
    );

    // Helper to build a fat v2 .npkg with custom header abi_id or custom witness bytes.
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &bundle.x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, &bundle.arm_slice),
    ]);
    let mut exec_v2 = vec![0u8; 4096 + 8];
    exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xC3]);
    exec_v2[4096..4104].copy_from_slice(&[0x1F, 0x20, 0x03, 0xD5, 0xC0, 0x03, 0x5F, 0xD6]);
    let mut symtab_v2 = Vec::new();
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 0, 4, 16, "x86_64-baseline"));
    symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 4096, 8, 16, "aarch64-neon"));
    let meta_v2 = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        bundle.provenance.to_canonical_json()
    );

    // 4. Mutated container header abi_id with stale provenance fails closed!
    let mut_abi_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x99u8; 32],
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: meta_v2.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: &[],
    });
    let mut_abi_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &mut_abi_npkg,
    );
    let err_hdr_abi = store
        .put_npkg_recipe_realization(&mut_abi_recipe, &mut_abi_npkg)
        .expect_err("mutated header abi_id must fail closed");
    assert!(
        err_hdr_abi
            .to_string()
            .contains("E_NPKG_RECIPE_SLICE_MISMATCH"),
        "expected E_NPKG_RECIPE_SLICE_MISMATCH on mutated header abi_id, got: {err_hdr_abi}"
    );

    // 5. P1-2: JSON-escaped `\u006eoble-npkg-compact-witness/v1` with tampered digest MUST fail closed (never Ok(None))!
    let cw_json = bundle.compact_witness.to_canonical_json();
    let escaped_tampered_cw = cw_json
        .replacen(
            "\"schema\":\"noble-npkg-compact-witness/v1\"",
            "\"schema\":\"\\u006eoble-npkg-compact-witness/v1\"",
            1,
        )
        .replace(&bundle.compact_witness.witness_blake3, &"00".repeat(32));
    let escaped_cw_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: meta_v2.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: escaped_tampered_cw.as_bytes(),
    });
    let escaped_cw_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &escaped_cw_npkg,
    );
    let err_escaped = store
        .put_npkg_recipe_realization(&escaped_cw_recipe, &escaped_cw_npkg)
        .expect_err("JSON-escaped compact witness with tampered digest must fail closed");
    assert!(
        err_escaped
            .to_string()
            .contains("embedded compact witness failed strict verification"),
        "expected compact witness failure, got: {err_escaped}"
    );

    // 6. P1-2: Truncated/corrupted JSON witness starting with `{` MUST fail closed (never Ok(None))!
    let truncated_json = br#"{"schema":"noble-npkg-compact-witness/v1","witness_kind":"#;
    let truncated_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: meta_v2.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: truncated_json,
    });
    let truncated_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &truncated_npkg,
    );
    assert!(
        store
            .put_npkg_recipe_realization(&truncated_recipe, &truncated_npkg)
            .is_err(),
        "truncated JSON witness starting with `{{` must fail closed"
    );

    // 7. P1-2: Duplicate-key schema smuggling (`compact` then `other`) MUST fail closed!
    let dup_schema_witness = br#"{"schema":"noble-npkg-compact-witness/v1","schema":"noble-option-b-bundle/v1"}"#;
    let dup_schema_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: meta_v2.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: dup_schema_witness,
    });
    let dup_schema_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &dup_schema_npkg,
    );
    assert!(
        store
            .put_npkg_recipe_realization(&dup_schema_recipe, &dup_schema_npkg)
            .is_err(),
        "duplicate-key schema smuggling in witness must fail closed"
    );

    // 8. Positive control: legacy non-compact JSON witness with a different valid schema still succeeds with has_compact_witness=false!
    let legacy_optb_json = br#"{"schema":"noble-option-b-export-bundle/v1","format":"legacy"}"#;
    let legacy_wit_npkg = build_npkg_fixture(NpkgFixtureArgs {
        magic: NPKG_MAGIC_V2,
        version: NPKG_VERSION_V2,
        extra_flags: NPKG_FLAG_FAT_MULTI_ISA,
        spec_id: [0x11u8; 32],
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        symtab: &symtab_v2,
        symtab_count: 2,
        metadata: meta_v2.as_bytes(),
        exec_text: &exec_v2,
        payload: &nfat,
        witness: legacy_optb_json,
    });
    let legacy_wit_recipe = mk_recipe(
        &canon_ssa,
        &canon_ssa,
        &bundle.recipe.expected_contract_id,
        &bundle.recipe.expected_abi_id,
        RecipeTransformKind::PackFatNpkgV2,
        Vec::new(),
        &legacy_wit_npkg,
    );
    let legacy_summary = store
        .put_npkg_recipe_realization(&legacy_wit_recipe, &legacy_wit_npkg)
        .expect("legacy non-compact JSON witness with distinct schema succeeds");
    assert!(!legacy_summary.has_compact_witness);

    let _ = fs::remove_dir_all(&dir);
}
